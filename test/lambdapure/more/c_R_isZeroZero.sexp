(impure_program
 "LcnfProof.Corpus.Examples.R_isZeroZero"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_isZeroZero" () u8 (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_isZeroZero._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.isZero" ((0 tobj) (1 erased) (2 tobj) (3 tobj)) tobj (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.isZero._redArg" ((var 0) (var 2) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.Examples.Ex.isZeroZero" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.zero" ((0 erased) (1 tobj) (2 tobj)) tobj (ret 2))
  (decl "LcnfProof.Corpus.Examples.R_isZeroZero._closed_0" () tobj (let 0 (enum "Bool" u8) (lit_u8 0) (let 1 (enum "Bool" u8) (lit_u8 1) (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Examples.Ex.isZero._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 obj (pap "LcnfProof.Corpus.Examples.Ex.isZero._redArg._lam_1" ((var 2))) (let 4 tobj (ap 0 (erased (var 3) (var 1))) (ret 4))))
  (decl "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg._closed_0" ()) (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.isZero._redArg" ((var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.zero._redArg" ((0 tobj)) tobj (ret 0))
  (decl "LcnfProof.Corpus.Examples.Ex.isZero._redArg._lam_1" ((0 tobj) (1 tobj)) tobj (ret 0))
  (decl "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg._closed_0" () tobj (let 0 obj (pap "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.isZeroZero._redArg._lam_0" ((0 erased) (1 tobj) (2 tobj)) tobj (ret 2)))
 (externs)
 (inductives)
 (expected (num 1)))
