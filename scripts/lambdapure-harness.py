#!/usr/bin/env python3
"""Printers for the C and Wasm programs compiled from a λpure program.

The value of a compiled program carries no types: a number and a nullary
constructor are both odd words in C. The printer is therefore directed by the
shape of the expected result of the file: at a position where the expected
result has a number it prints a number, at a position where it has a
constructor of the inductive I it reads the constructor of I that the value
holds (by its ordinal, as CertiRocq assigns them: nullary and non-nullary
constructors are numbered separately) and prints it in the format of
`expected`; a constructor other than the expected one is printed with `?` for
its fields, so it differs from the expected text. An expected number may
also be an enumeration constructor (the export prints Bool and the other
enumerations as their tags): an odd word is printed as its ordinal, which is
the tag for an enumeration (all its constructors are nullary); in C a
primitive integer is an odd word too, in Wasm it is a pointer (even).

usage: lambdapure-harness.py c    PROG.sexp MAIN.c    (a main for gcc)
       lambdapure-harness.py js   PROG.sexp RUN.js    (a node runner of PROG.wasm)
       lambdapure-harness.py expected PROG.sexp       (the expected result, canonical)
"""
import sys

# ---- S-expressions --------------------------------------------------------

def tokens(s):
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c.isspace():
            i += 1
        elif c in "()":
            yield c
            i += 1
        elif c == '"':
            j, out = i + 1, []
            while s[j] != '"':
                if s[j] == "\\":
                    j += 1
                    out.append({"n": "\n"}.get(s[j], s[j]))
                else:
                    out.append(s[j])
                j += 1
            yield ("str", "".join(out))
            i = j + 1
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in '()"':
                j += 1
            a = s[i:j]
            yield ("num", int(a)) if a.lstrip("-").isdigit() else ("atom", a)
            i = j

def parse(s):
    stack = [[]]
    for t in tokens(s):
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(t)
    return stack[0][0]

def atom(x):
    return x[1]

# ---- constructors, as ToANF.build_cenv numbers them -----------------------

BUILTIN = [
    ("Bool", [("Bool.false", (0, 0, 0, 0), []), ("Bool.true", (1, 0, 0, 0), [])]),
    ("List", [("List.nil", (0, 0, 0, 0), []),
              ("List.cons", (1, 2, 0, 0), [("object", 0), ("object", 1)])]),
    ("Array", [("Array.mk", (0, 1, 0, 0), [("object", 0)])]),
    ("Int", [("Int.ofNat", (0, 1, 0, 0), [("object", 0)]), ("Int.negSucc", (1, 1, 0, 0), [("object", 0)])]),
    # a String is the list of its code points (ToANF.str_ind)
    ("String.chars", [("String.chars.nil", (0, 0, 0, 0), []),
                      ("String.chars.cons", (1, 2, 0, 0), [("object", 0), ("object", 1)])]),
]

def ctor_table(prog):
    inds = []
    for ind in prog[4][1:]:
        name = atom(ind[1])
        cs = []
        for c in ind[4]:
            ci = c[5]
            info = tuple(atom(x) for x in ci[2:6])
            fields = []
            for f in c[6]:
                if isinstance(f, tuple):
                    continue  # erased, void
                k = atom(f[0])
                if k == "object":
                    fields.append(("object", atom(f[1])))
                elif k == "usize":
                    fields.append(("usize", atom(f[1])))
                elif k == "scalar":
                    fields.append(("scalar", atom(f[2])))
            cs.append((atom(c[1]), info, fields))
        inds.append((name, cs))
    names = {n for n, _ in inds}
    inds += [b for b in BUILTIN if b[0] not in names]
    table, by_ind = {}, {}
    for name, cs in inds:
        unb = box = 0
        for cname, info, fields in cs:
            cidx, size, usize, ssize = info
            # the λANF layout: object field i, or a scalar key
            lay = []
            for k, v in fields:
                lay.append(("obj", v) if k == "object" else ("key", v if k == "usize" else size + usize + v))
            boxed = len(lay) > 0
            ordinal = box if boxed else unb
            if boxed:
                box += 1
            else:
                unb += 1
            table[cname] = dict(ind=name, info=info, lay=lay, boxed=boxed, ord=ordinal, name=cname)
        by_ind[name] = [c for c, _, _ in cs]
    return table, by_ind

# ---- the expected result ---------------------------------------------------

def ci_text(name, info):
    esc = name.replace("\\", "\\\\").replace('"', '\\"')
    return '(ctor_info "%s" %d %d %d %d)' % ((esc,) + tuple(info))

def canon(r):
    if isinstance(r, tuple):
        return atom(r)
    h = atom(r[0])
    if h == "num":
        return "(num %d)" % atom(r[1])
    if h == "str":
        return '(str "%s")' % atom(r[1]).replace("\\", "\\\\").replace('"', '\\"')
    if h == "obj":
        ci = r[1]
        name = atom(ci[1])
        info = tuple(atom(x) for x in ci[2:6])
        objs = " ".join([canon(o) for o in r[2]])
        scs = " ".join("(%d %d)" % (atom(k), atom(v)) for k, v in r[3])
        return "(obj %s (%s) (%s))" % (ci_text(name, info), objs, scs)
    if h == "pap":
        return '(pap "%s" (%s))' % (atom(r[1]), " ".join([canon(o) for o in r[2]]))
    raise ValueError(h)

# ---- code generation -------------------------------------------------------

class Gen:
    def __init__(self, table, by_ind, lang):
        self.table, self.by_ind, self.lang, self.funs, self.n = table, by_ind, lang, [], 0

    def out(self, s):
        s = s.replace("\\", "\\\\").replace('"', '\\"')
        return 'printf("%s");' % s if self.lang == "c" else 'out.push("%s");' % s

    def fun(self, r):
        """A printer for a value of the shape of the expected result r; its name."""
        self.n += 1
        f = "p_%d" % self.n
        c = self.lang == "c"
        if not isinstance(r, tuple) and atom(r[0]) == "str":
            # the list of code points: cons cells (blocks), ended by the immediate nil
            if c:
                body = ('printf("(str \\"");'
                        ' while (Is_block(v)) { unsigned long long ch = ((unsigned long long) ((value *) v)[0]) >> 1;'
                        ' if (ch == 34 || ch == 92) printf("\\\\%c", (int) ch);'
                        ' else if (ch < 0x80) putchar((int) ch);'
                        ' else if (ch < 0x800) { putchar(0xC0 | (ch >> 6)); putchar(0x80 | (ch & 63)); }'
                        ' else if (ch < 0x10000) { putchar(0xE0 | (ch >> 12)); putchar(0x80 | ((ch >> 6) & 63)); putchar(0x80 | (ch & 63)); }'
                        ' else { putchar(0xF0 | (ch >> 18)); putchar(0x80 | ((ch >> 12) & 63)); putchar(0x80 | ((ch >> 6) & 63)); putchar(0x80 | (ch & 63)); }'
                        ' v = ((value *) v)[1]; }'
                        ' printf("\\")");')
            else:
                body = ('let s = "";'
                        ' while ((v & 1) == 0) { const w = dv.getInt32(v + 4, true);'
                        ' const ch = (w & 1) ? (w >> 1) : Number(dv.getBigUint64(w, true));'
                        ' s += (ch == 34 || ch == 92) ? "\\\\" + String.fromCodePoint(ch) : String.fromCodePoint(ch);'
                        ' v = dv.getInt32(v + 8, true); }'
                        ' out.push("(str \\"" + s + "\\")");')
        elif isinstance(r, tuple) or atom(r[0]) not in ("num", "obj"):
            body = self.out("?")
        elif atom(r[0]) == "num":
            body = ('printf("(num %llu)", (unsigned long long)(((unsigned long long) v) >> 1));' if c
                    else 'out.push("(num " + ((v & 1) ? (v >> 1).toString() : dv.getBigUint64(v, true).toString()) + ")");')
        else:
            cname = atom(r[1][1])
            ec = self.table.get(cname)
            if ec is None:
                body = self.out("?")
            else:
                cases = []
                for other in self.by_ind[ec["ind"]]:
                    oc = self.table[other]
                    if other == cname:
                        parts = [self.out("(obj %s (" % ci_text(cname, oc["info"]))]
                        for j, o in enumerate(r[2]):
                            if j:
                                parts.append(self.out(" "))
                            idx = oc["lay"].index(("obj", j)) if ("obj", j) in oc["lay"] else None
                            if idx is None:
                                parts.append(self.out("?"))
                            else:
                                g = self.fun(o)
                                parts.append("%s(%s);" % (g, ("((value *) v)[%d]" % idx) if c
                                                              else ("dv.getInt32(v + %d, true)" % (4 * (idx + 1)))))
                        parts.append(self.out(") ("))
                        for j, (k, _) in enumerate(r[3]):
                            key = atom(k)
                            if j:
                                parts.append(self.out(" "))
                            if ("key", key) in oc["lay"]:
                                idx = oc["lay"].index(("key", key))
                                parts.append(('printf("(%d %%llu)", (unsigned long long)(((unsigned long long) ((value *) v)[%d]) >> 1));' % (key, idx)) if c
                                             else ('{ const w = dv.getInt32(v + %d, true); out.push("(%d " + ((w & 1) ? (w >> 1).toString() : dv.getBigUint64(w, true).toString()) + ")"); }' % (4 * (idx + 1), key)))
                            else:
                                parts.append(self.out("?"))
                        parts.append(self.out("))"))
                        code = " ".join(parts)
                    else:
                        code = self.out("(obj %s ?)" % ci_text(other, oc["info"]))
                    cases.append((oc["boxed"], oc["ord"], code))
                if c:
                    unb = " ".join("case %d: { %s break; }" % (o, k) for b, o, k in cases if not b)
                    box = " ".join("case %d: { %s break; }" % (o, k) for b, o, k in cases if b)
                    body = ("if (Is_block(v)) { switch (Tag_val(v)) { %s default: printf(\"?\"); } } "
                            "else { switch (((unsigned long long) v) >> 1) { %s default: printf(\"?\"); } }" % (box, unb))
                else:
                    unb = " ".join("case %d: { %s break; }" % (o, k) for b, o, k in cases if not b)
                    box = " ".join("case %d: { %s break; }" % (o, k) for b, o, k in cases if b)
                    body = ("if ((v & 1) == 0) { switch (dv.getInt32(v, true)) { %s default: out.push(\"?\"); } } "
                            "else { switch (v >> 1) { %s default: out.push(\"?\"); } }" % (box, unb))
        if c:
            self.funs.append("static void %s(value v) { %s }" % (f, body))
        else:
            self.funs.append("function %s(v) { %s }" % (f, body))
        return f

def main():
    mode, path = sys.argv[1], sys.argv[2]
    prog = parse(open(path, encoding="utf-8").read())
    expected = prog[5][1]
    if mode == "expected":
        print(canon(expected))
        return
    table, by_ind = ctor_table(prog)
    g = Gen(table, by_ind, mode)
    top = g.fun(expected)
    with open(sys.argv[3], "w") as o:
        if mode == "c":
            o.write('#include <stdio.h>\n#include "gc_stack.h"\n\n')
            o.write("extern value body(struct thread_info *);\n\n")
            for f in g.funs:
                o.write(f + "\n")
            o.write("\nint main(void) {\n  struct thread_info *tinfo = make_tinfo();\n"
                    "  value v = body(tinfo);\n  %s(v);\n  printf(\"\\n\");\n  return 0;\n}\n" % top)
        else:
            o.write("const fs = require('fs');\nconst out = [];\nlet dv;\n")
            for f in g.funs:
                o.write(f + "\n")
            o.write("""
(async () => {
  const bytes = fs.readFileSync(process.argv[2]);
  const imports = { env: { write_char: () => {}, write_int: () => {} } };
  const obj = await WebAssembly.instantiate(new Uint8Array(bytes), imports);
  obj.instance.exports.main_function();
  const oom = obj.instance.exports.out_of_mem || obj.instance.exports.result_out_of_mem;
  if (oom && oom.value == 1) { console.log("out of memory"); process.exit(1); }
  dv = new DataView(obj.instance.exports.memory.buffer);
  %s(obj.instance.exports.result.value);
  console.log(out.join(""));
})().catch(e => { console.log("runtime error: " + e); process.exit(1); });
""" % top)

# deep expected results (long lists) need deep recursion
sys.setrecursionlimit(1000000)
import threading
threading.stack_size(512 * 1024 * 1024)
t = threading.Thread(target=main)
t.start()
t.join()
