(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.secondN_t"
 (decls
  (decl "List.range" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.range.loop" ((var 0) (var 1))) (ret 2))))
  (decl "List.range.loop" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 2))) (cases 3 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 1))) (let 7 tobj (fap "List.range.loop" ((var 5) (var 6))) (ret 7)))))))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.second" ((0 tobj)) tobj (cases 0 ((alt (ctor_info "List.cons" 1 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (cases 2 ((alt (ctor_info "List.cons" 1 2 0 0) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (ret 3)))) (default (let 5 tagged (lit_nat 0) (ret 5)))))))) (default (let 6 tagged (lit_nat 0) (ret 6))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.secondN" ((0 tobj)) tobj (let 1 tobj (fap "List.range" ((var 0))) (let 2 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.second" ((var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.secondN_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.secondN_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.secondN_t._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.secondN" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 1)))
