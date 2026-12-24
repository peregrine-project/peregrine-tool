(impure_program
 "LcnfProof.Corpus.Examples.R_fourF"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_fourF" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_fourF._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.fourF" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.fourF._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.twiceF" ((0 erased) (1 tobj) (2 erased) (3 tobj)) tobj (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.twiceF._redArg" ((var 1) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.Examples.R_fourF._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Examples.R_fourF._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.R_fourF._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Examples.R_fourF._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.fourF._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Examples.R_fourF._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Examples.Ex.fourF._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.fourF._redArg._closed_0" ()) (let 3 obj (fap "LcnfProof.Corpus.Examples.Ex.twiceF._redArg" ((var 2) (var 0))) (let 4 tobj (ap 3 ((var 1))) (ret 4)))))
  (decl "LcnfProof.Corpus.Examples.Ex.twiceF._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 (erased (var 1))) (let 3 tobj (ap 0 (erased (var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.fourF._redArg._closed_0" () tobj (let 0 obj (pap "LcnfProof.Corpus.Examples.Ex.fourF._redArg._lam_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.fourF._redArg._lam_1" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (ap 1 ((var 2))) (let 4 tobj (ap 1 ((var 3))) (ret 4)))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 4)))
