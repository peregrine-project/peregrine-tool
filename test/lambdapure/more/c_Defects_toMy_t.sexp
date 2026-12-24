(impure_program
 "LcnfProof.Corpus.Defects.Defects.toMy_t"
 (decls
  (decl "LcnfProof.Corpus.Defects.Defects.toMy" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (let 3 tagged (ctor (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.z" 0 0 0 0) ()) (ret 3))) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 tobj (fap "LcnfProof.Corpus.Defects.Defects.toMy" ((var 5))) (let 7 obj (ctor (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((var 6))) (ret 7)))))))))))
  (decl "LcnfProof.Corpus.Defects.Defects.toMy_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.Defects.Defects.toMy_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.Defects.Defects.toMy_t._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "LcnfProof.Corpus.Defects.Defects.toMy" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "LcnfProof.Corpus.Defects.Defects.MyNat" 0 tobj ((constructor "LcnfProof.Corpus.Defects.Defects.MyNat.z" 0 0 0 (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.z" 0 0 0 0) ()) (constructor "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 0 1 (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((object 0 tobj))))))
 (expected (obj (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((obj (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((obj (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((obj (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.s" 1 1 0 0) ((obj (ctor_info "LcnfProof.Corpus.Defects.Defects.MyNat.z" 0 0 0 0) () ())) ())) ())) ())) ())))
