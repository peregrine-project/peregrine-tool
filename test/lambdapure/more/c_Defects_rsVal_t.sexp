(impure_program
 "LcnfProof.Corpus.Defects.Defects.rsVal_t"
 (decls
  (decl "LcnfProof.Corpus.Defects.Defects.rsVal" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.Defects.Defects.RS.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1)))))))
  (decl "LcnfProof.Corpus.Defects.Defects.rsVal_t" () tobj (let 0 tagged (lit_nat 3) (ret 0)))
  (decl "LcnfProof.Corpus.Defects.Defects.RS.val" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.Defects.Defects.RS.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1))))))))
 (externs)
 (inductives
  (inductive "LcnfProof.Corpus.Defects.Defects.RS" 0 obj ((constructor "LcnfProof.Corpus.Defects.Defects.RS.mk" 0 0 2 (ctor_info "LcnfProof.Corpus.Defects.Defects.RS.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 3)))
