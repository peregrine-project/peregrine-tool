(impure_program
 "LcnfProof.Test.t20"
 (decls
  (decl "LcnfProof.Test.t20" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_5" ()) (ret 0)))
  (decl "LcnfProof.Test.t20._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 5) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t20._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_0" ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t20._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_1" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t20._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_2" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t20._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_3" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t20._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.t20._closed_4" ()) (let 1 tagged (lit_nat 0) (let 2 tobj (fap "List.foldl._at_.LcnfProof.Test.t20.spec_0" ((var 1) (var 0))) (ret 2)))))
  (decl "List.foldl._at_.LcnfProof.Test.t20.spec_0" ((0 tobj) (1 tobj)) tobj (cases 1 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 0)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 1) (let 3 tobj (oproj 1 1) (let 4 tobj (fap "Nat.add" ((var 0) (var 2))) (let 5 tobj (fap "List.foldl._at_.LcnfProof.Test.t20.spec_0" ((var 4) (var 3))) (ret 5))))))))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 15)))
