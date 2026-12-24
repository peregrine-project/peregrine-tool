(impure_program
 "LcnfProof.Corpus.Examples.R_polyExPid"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_polyExPid" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_polyExPid._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.applyPoly" ((0 tobj) (1 erased) (2 tobj) (3 tobj)) tobj (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.applyPoly._redArg" ((var 0) (var 2) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.Examples.Ex.pid" ((0 erased) (1 tobj)) tobj (ret 1))
  (decl "LcnfProof.Corpus.Examples.Ex.polyExPid" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.R_polyExPid._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Examples.R_polyExPid._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.R_polyExPid._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Examples.R_polyExPid._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Examples.R_polyExPid._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Examples.Ex.applyPoly._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tobj (ap 0 (erased (var 2))) (let 4 tobj (ap 1 ((var 3))) (let 5 tobj (ap 0 (erased (var 4))) (ret 5)))))
  (decl "LcnfProof.Corpus.Examples.Ex.pid._redArg" ((0 tobj)) tobj (ret 0))
  (decl "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg._closed_0" ()) (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.applyPoly._redArg" ((var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg._closed_0" () tobj (let 0 obj (pap "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.polyExPid._redArg._lam_0" ((0 erased) (1 tobj)) tobj (ret 1)))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 1)))
