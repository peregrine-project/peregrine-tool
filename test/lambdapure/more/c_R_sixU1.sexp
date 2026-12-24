(impure_program
 "LcnfProof.Corpus.Examples.R_sixU1"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_sixU1" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_sixU1._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.mulU" ((0 tobj) (1 tobj) (2 erased) (3 tobj) (4 tobj)) tobj (let 5 tobj (fap "LcnfProof.Corpus.Examples.Ex.mulU._redArg" ((var 0) (var 1) (var 3) (var 4))) (ret 5)))
  (decl "LcnfProof.Corpus.Examples.Ex.sixU" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.sixU._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.sixU1" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.sixU._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.threeU" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.threeU._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.twoU" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.twoU._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.R_sixU1._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Examples.R_sixU1._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.R_sixU1._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Examples.R_sixU1._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.sixU._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Examples.R_sixU1._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Examples.Ex.mulU._redArg" ((0 tobj) (1 tobj) (2 tobj) (3 tobj)) tobj (let 4 tobj (ap 1 (erased (var 2))) (let 5 tobj (ap 0 (erased (var 4) (var 3))) (ret 5))))
  (decl "LcnfProof.Corpus.Examples.Ex.sixU._redArg" ((0 tobj) (1 tobj)) tobj (let 2 obj (pap "LcnfProof.Corpus.Examples.Ex.twoU" ()) (let 3 obj (pap "LcnfProof.Corpus.Examples.Ex.threeU" ()) (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.mulU._redArg" ((var 2) (var 3) (var 0) (var 1))) (ret 4)))))
  (decl "LcnfProof.Corpus.Examples.Ex.sixU1._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.sixU._redArg" ((var 0) (var 1))) (ret 2)))
  (decl "LcnfProof.Corpus.Examples.Ex.threeU._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (let 4 tobj (ap 0 ((var 3))) (ret 4)))))
  (decl "LcnfProof.Corpus.Examples.Ex.twoU._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (ret 3)))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 6)))
