(impure_program
 "LcnfProof.Corpus.Names.N_R_dotBoth"
 (decls
  (decl "LcnfProof.Corpus.Names.N_R_dotBoth" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Names.N_R_dotBoth._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Names.dotBoth" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Names.dotBoth._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Names.N_R_dotBoth._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.Names.N_R_dotBoth._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Names.N_R_dotBoth._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.Names.N_R_dotBoth._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.Names.dotBoth._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.Names.N_R_dotBoth._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.Names.Nm.dbl₂" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.dbl₂._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Names.Nm.two'" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Names.«a.b».c" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.dbl₂._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Names.dotBoth._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Names.Nm.dbl₂._redArg" ((var 0) (var 1))) (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 0) (var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.Names.Nm.dbl₂._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 0) (var 1))) (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 0) (var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.Names.Nm.two'._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.Names.a.b.c" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.Names.«a.b».c._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Names.Nm.dbl₂._redArg" ((var 0) (var 1))) (ret 2)))
  (decl "LcnfProof.Corpus.Names.a.b.c._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.Names.Nm.two'._redArg" ((var 0) (var 1))) (ret 2))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 6)))
