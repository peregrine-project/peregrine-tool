#!/usr/bin/env python3
"""Turn the #lcnf_check_impure test files of lean-to-lambdabox (proof/LcnfProof/Test/
Impure{Diff,Corpus,Extra,Bench}.lean) into files that #export_impure every checked
program to OUTDIR (the source of test/lambdapure/more/). Run in proof/ of a
lean-to-lambdabox checkout, then `lake build LcnfProof.Test.ExportImpureDiff ...`.

usage: lambdapure-export-files.py OUTDIR
"""
import re, sys

outdir = sys.argv[1]
for src, tag in [("ImpureDiff", "d"), ("ImpureCorpus", "c"), ("ImpureExtra", "e"), ("ImpureBench", "b")]:
    lines = open(f"LcnfProof/Test/{src}.lean").read().split("\n")
    out, incomment = ["import LcnfProof.Impure.Export"], False
    for l in lines:
        s = l.strip()
        if incomment:
            incomment = "-/" not in s
            continue
        if s.startswith("/-"):
            incomment = "-/" not in s[2:]
            continue
        if s.startswith("#guard_msgs"):
            continue
        m = re.match(r"#lcnf_check_impure\s+(\S+)", s)
        if m:
            n = m.group(1)
            fn = re.sub(r"[^A-Za-z0-9_]", "_", n)
            out.append(f'#export_impure {n} to "{outdir}/{tag}_{fn}.sexp"')
        else:
            out.append(l)
    open(f"LcnfProof/Test/Export{src}.lean", "w").write("\n".join(out))
