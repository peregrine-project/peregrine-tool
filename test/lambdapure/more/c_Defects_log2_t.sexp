(impure_program
 "LcnfProof.Corpus.Defects.Defects.log2_t"
 (decls
  (decl "LcnfProof.Corpus.Defects.Defects.log2" ((0 tobj)) tobj (let 1 tagged (lit_nat 2) (let 2 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 1) (let 4 tobj (fap "Nat.shiftRight" ((var 0) (var 3))) (let 5 tobj (fap "LcnfProof.Corpus.Defects.Defects.log2" ((var 4))) (let 6 tobj (fap "Nat.add" ((var 3) (var 5))) (ret 6)))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 7 tagged (lit_nat 0) (ret 7))))))))
  (decl "LcnfProof.Corpus.Defects.Defects.log2_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Defects.Defects.log2_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Defects.Defects.log2_t._closed_0" () tobj (let 0 tagged (lit_nat 8) (let 1 tobj (fap "LcnfProof.Corpus.Defects.Defects.log2" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.shiftRight" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 3)))
