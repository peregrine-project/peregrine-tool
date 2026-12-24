(impure_program
 "LcnfProof.Corpus.NearMiss.NM_R_pairFst"
 (decls
  (decl "LcnfProof.Corpus.NearMiss.NM_R_pairFst" () tobj (let 0 tobj (fap "LcnfProof.Corpus.NearMiss.NM_R_pairFst._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Corpus.NearMiss.NM.pairFst" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.NearMiss.NM.two._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.NearMiss.NM.three" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.NearMiss.NM.three._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.NearMiss.NM.two" ((0 erased) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "LcnfProof.Corpus.NearMiss.NM.two._redArg" ((var 1) (var 2))) (ret 3)))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_pairFst._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.NearMiss.NM_R_pairFst._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_pairFst._closed_1" () tobj (let 0 tagged (lit_nat 0) (let 1 obj (fap "LcnfProof.Corpus.NearMiss.NM_R_pairFst._closed_0" ()) (let 2 tobj (fap "LcnfProof.Corpus.NearMiss.NM.two._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Corpus.NearMiss.NM_R_pairFst._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.NearMiss.NM.Pair.fst" ((0 erased) (1 erased) (2 obj)) tobj (cases 2 ((alt (ctor_info "LcnfProof.Corpus.NearMiss.NM.Pair.mk" 0 2 0 0) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (ret 3)))))))
  (decl "LcnfProof.Corpus.NearMiss.NM.pairFst._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "LcnfProof.Corpus.NearMiss.NM.two._redArg" ((var 0) (var 1))) (ret 2)))
  (decl "LcnfProof.Corpus.NearMiss.NM.three._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (let 4 tobj (ap 0 ((var 3))) (ret 4)))))
  (decl "LcnfProof.Corpus.NearMiss.NM.two._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (ret 3))))
  (decl "LcnfProof.Corpus.NearMiss.NM.Pair.fst._redArg" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.NearMiss.NM.Pair.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1))))))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "LcnfProof.Corpus.NearMiss.NM.Pair" 2 obj ((constructor "LcnfProof.Corpus.NearMiss.NM.Pair.mk" 0 2 2 (ctor_info "LcnfProof.Corpus.NearMiss.NM.Pair.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 2)))
