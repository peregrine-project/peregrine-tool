(impure_program
 "LcnfProof.Corpus.Examples.R_fourAt"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_fourAt" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_fourAt._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.fourAt" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.fourAt._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.twiceAt" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.twiceAt._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.R_fourAt._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Examples.R_fourAt._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.R_fourAt._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Examples.R_fourAt._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.fourAt._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Examples.R_fourAt._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Examples.Ex.fourAt._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.twiceAt._redArg" ((var 0) (var 1))) (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.twiceAt._redArg" ((var 0) (var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.twiceAt._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (ret 3)))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 4)))
