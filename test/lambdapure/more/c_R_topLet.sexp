(impure_program
 "LcnfProof.Corpus.Examples.R_topLet"
 (decls
  (decl "LcnfProof.Corpus.Examples.R_topLet" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Examples.R_topLet._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.mul" ((0 tobj) (1 tobj) (2 erased) (3 tobj) (4 tobj)) tobj (let 5 tobj (fap "LcnfProof.Corpus.Examples.Ex.mul._redArg" ((var 0) (var 1) (var 3) (var 4))) (ret 5)))
  (decl "LcnfProof.Corpus.Examples.Ex.one" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.one._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.succ" ((0 tobj) (1 erased) (2 tobj) (3 tobj)) tobj (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.succ._redArg" ((var 0) (var 2) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.Examples.Ex.two" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.two._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Examples.Ex.zero" ((0 erased) (1 tobj) (2 tobj)) tobj (ret 2))
  (decl "LcnfProof.Corpus.Examples.R_topLet._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Examples.R_topLet._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.R_topLet._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Examples.R_topLet._closed_0" ()) (let 2 obj (pap "LcnfProof.Corpus.Examples.Ex.two" ()) (let 3 obj (pap "LcnfProof.Corpus.Examples.Ex.two" ()) (let 4 tobj (fap "LcnfProof.Corpus.Examples.Ex.mul._redArg" ((var 3) (var 3) (var 1) (var 0))) (ret 4)))))))
  (decl "LcnfProof.Corpus.Examples.R_topLet._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Examples.Ex.mul._redArg" ((0 tobj) (1 tobj) (2 tobj) (3 tobj)) tobj (let 4 tobj (ap 1 (erased (var 2))) (let 5 tobj (ap 0 (erased (var 4) (var 3))) (ret 5))))
  (decl "LcnfProof.Corpus.Examples.Ex.one._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Examples.Ex.one._redArg._closed_0" ()) (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.succ._redArg" ((var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.succ._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tobj (ap 0 (erased (var 1) (var 2))) (let 4 tobj (ap 1 ((var 3))) (ret 4))))
  (decl "LcnfProof.Corpus.Examples.Ex.two._redArg" ((0 tobj) (1 tobj)) tobj (let 2 obj (pap "LcnfProof.Corpus.Examples.Ex.one" ()) (let 3 tobj (fap "LcnfProof.Corpus.Examples.Ex.succ._redArg" ((var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Corpus.Examples.Ex.zero._redArg" ((0 tobj)) tobj (ret 0))
  (decl "LcnfProof.Corpus.Examples.Ex.one._redArg._closed_0" () tobj (let 0 obj (pap "LcnfProof.Corpus.Examples.Ex.one._redArg._lam_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Examples.Ex.one._redArg._lam_1" ((0 erased) (1 tobj) (2 tobj)) tobj (ret 2)))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 4)))
