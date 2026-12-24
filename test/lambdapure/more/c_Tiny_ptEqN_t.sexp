(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.ptEqN_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt" () obj (let 0 obj (fap "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.ptEq" ((0 tobj)) u8 (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 2 0 0) ((var 0) (var 1))) (let 3 obj (ctor (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 2 0 0) ((var 1) (var 0))) (let 4 (enum "Bool" u8) (fap "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt.beq" ((var 2) (var 3))) (ret 4))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.ptEqN" ((0 tobj)) tobj (let 1 (enum "Bool" u8) (fap "LcnfProof.Corpus.PortProbe.Tiny.ptEq" ((var 0))) (cases 1 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 2 tagged (lit_nat 0) (ret 2))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 3 tagged (lit_nat 1) (ret 3)))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.ptEqN_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.ptEqN_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt._closed_0" () obj (let 0 obj (pap "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt.beq" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.instBEqPt.beq" ((0 obj) (1 obj)) u8 (cases 0 ((alt (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (cases 1 ((alt (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 2 0 0) (let 4 tobj (oproj 0 1) (let 5 tobj (oproj 1 1) (let 6 (enum "Bool" u8) (fap "Nat.decEq" ((var 2) (var 4))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 6)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 7 (enum "Bool" u8) (fap "Nat.decEq" ((var 3) (var 5))) (ret 7)))))))))))))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.ptEqN_t._closed_0" () tobj (let 0 tagged (lit_nat 1) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.ptEqN" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "LcnfProof.Corpus.PortProbe.Tiny.Pt" 0 obj ((constructor "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 0 2 (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Pt.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 1)))
