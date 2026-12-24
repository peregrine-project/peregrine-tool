(impure_program
 "LcnfProof.Corpus.NearMiss.NM_R_church3"
 (decls
  (decl "LcnfProof.Corpus.NearMiss.NM_R_church3" () tobj (let 0 tobj (fap "LcnfProof.Corpus.NearMiss.NM_R_church3._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.NearMiss.NM.church" ((0 tobj) (1 erased) (2 tobj) (3 tobj)) tobj (let 4 tobj (fap "LcnfProof.Corpus.NearMiss.NM.church._redArg" ((var 0) (var 2) (var 3))) (ret 4)))
  (decl "LcnfProof.Corpus.NearMiss.NM.church3" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.NearMiss.NM.church3._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_church3._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.NearMiss.NM_R_church3._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_church3._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.NearMiss.NM_R_church3._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.NearMiss.NM.church3._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_church3._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.NearMiss.NM.church._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tagged (lit_nat 0) (let 4 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 3))) (cases 4 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 2)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 5 tagged (lit_nat 1) (let 6 tobj (fap "Nat.sub" ((var 0) (var 5))) (let 7 tobj (fap "LcnfProof.Corpus.NearMiss.NM.church._redArg" ((var 6) (var 1) (var 2))) (let 8 tobj (ap 1 ((var 7))) (ret 8)))))))))))
  (decl "LcnfProof.Corpus.NearMiss.NM.church3._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 3) (let 3 tobj (fap "LcnfProof.Corpus.NearMiss.NM.church._redArg" ((var 2) (var 0) (var 1))) (ret 3)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 3)))
