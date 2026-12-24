(impure_program
 "LcnfProof.Test.t26"
 (decls
  (decl "LcnfProof.Test.t26" () tobj (let 0 tobj (fap "LcnfProof.Test.t26._closed_4" ()) (ret 0)))
  (decl "LcnfProof.Test.t26._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t26._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t26._closed_0" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t26._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t26._closed_1" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t26._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t26._closed_2" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t26._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t26._closed_3" ()) (let 1 tobj (fap "List.find?._at_.LcnfProof.Test.t26.spec_0" ((var 0))) (ret 1))))
  (decl "List.find?._at_.LcnfProof.Test.t26.spec_0" ((0 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (let 1 tagged (ctor (ctor_info "Option.none" 0 0 0 0) ()) (ret 1))) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 tagged (lit_nat 2) (let 5 (enum "Bool" u8) (fap "Nat.decLt" ((var 4) (var 2))) (cases 5 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 6 tobj (fap "List.find?._at_.LcnfProof.Test.t26.spec_0" ((var 3))) (ret 6))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 7 obj (ctor (ctor_info "Option.some" 1 1 0 0) ((var 2))) (ret 7))))))))))))))
 (externs
  (extern "Nat.decLt" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "Option" 1 tobj ((constructor "Option.none" 0 1 0 (ctor_info "Option.none" 0 0 0 0) ()) (constructor "Option.some" 1 1 1 (ctor_info "Option.some" 1 1 0 0) ((object 0 tobj))))))
 (expected (obj (ctor_info "Option.some" 1 1 0 0) ((num 3)) ())))
