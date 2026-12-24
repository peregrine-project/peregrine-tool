#!/usr/bin/env python3
"""Run the λpure programs of a directory through `peregrine lambdapure`: the
Rocq interpreter (eval), C (gcc) and Wasm (node), and compare each output with
the expected result of the file. Prints a Markdown table.

usage: lambdapure-test.py DIR [WORKDIR]
environment: PEREGRINE (default: peregrine), C_RUNTIME_PATH (CertiRocq's runtime
directory, with gc_stack.c and prim_int63.c), NODE (default: node).
"""
import os, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
harness = os.path.join(here, "lambdapure-harness.py")
peregrine = os.environ.get("PEREGRINE", "peregrine")
runtime = os.environ.get("C_RUNTIME_PATH", "")
node = os.environ.get("NODE", "node")

d = sys.argv[1]
work = sys.argv[2] if len(sys.argv) > 2 else "/tmp/lambdapure-test"
os.makedirs(work, exist_ok=True)

def run(cmd, timeout=120):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout.strip(), p.stderr.strip()
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"

def verdict(out, expected):
    return "agree" if out == expected else "differs: " + out[:80]

def short(s):
    s = " ".join(s.split())
    return s[:100]

rows = []
for f in sorted(x for x in os.listdir(d) if x.endswith(".sexp")):
    name = f[:-5]
    src = os.path.join(d, f)
    _, expected, _ = run(["python3", harness, "expected", src])
    # the Rocq interpreter (extracted)
    rc, out, err = run([peregrine, "lambdapure", "eval", "--fuel", "1000000", src])
    ev = verdict(out, expected) if rc in (0, 2) and (out.startswith("(") or out == "erased") else "error: " + short(out + " " + err)
    # C
    cfile = os.path.join(work, name + ".c")
    rc, out, err = run([peregrine, "lambdapure", "c", src, "-o", cfile, "-q"])
    if rc != 0:
        cv = "compile error: " + short(out + " " + err)
    else:
        main = os.path.join(work, name + "_main.c")
        exe = os.path.join(work, name + "_c")
        run(["python3", harness, "c", src, main])
        rc, out, err = run(["gcc", "-o", exe, "-w", "-O2", "-I" + runtime, "-I" + work,
                            os.path.join(runtime, "gc_stack.c"), os.path.join(runtime, "prim_int63.c"),
                            cfile, main])
        if rc != 0:
            cv = "gcc error: " + short(err)
        else:
            rc, out, err = run([exe])
            cv = verdict(out, expected) if rc == 0 else "runtime error: " + short(out + " " + err)
    # Wasm
    wfile = os.path.join(work, name + ".wasm")
    rc, out, err = run([peregrine, "lambdapure", "wasm", src, "-o", wfile, "-q"])
    if rc != 0:
        wv = "compile error: " + short(out + " " + err)
    else:
        js = os.path.join(work, name + "_run.js")
        run(["python3", harness, "js", src, js])
        rc, out, err = run([node, js, wfile])
        wv = verdict(out, expected) if rc == 0 else "runtime error: " + short(out + " " + err)
    rows.append((name, ev, cv, wv))
    print("%s: eval %s | C %s | Wasm %s" % (name, ev, cv, wv), file=sys.stderr)

print("| program | Rocq interpreter | C | Wasm |")
print("|---|---|---|---|")
for r in rows:
    print("| %s | %s | %s | %s |" % r)
