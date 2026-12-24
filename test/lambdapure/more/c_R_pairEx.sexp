(impure_program
 "LcnfProof.Corpus.Examples.R_pairEx"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_pairEx" () tobj (let 0 tagged (lit_nat 1) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.firstOf" ((0 erased) (1 tobj) (2 tobj) (3 tobj)) tobj (let 4 tobj (ap 1 ((var 2) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.Examples.Ex.pairEx" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (ap 1 ((var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.firstOf._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tobj (ap 0 ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.pairEx._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (ret 2))))
 (externs)
 (inductives)
 (expected (num 1)))
