(impure_program
 "LcnfProof.Test.t38"
 (decls
  (decl "LcnfProof.Test.myMap" ((0 obj) (1 tobj)) tobj (cases 1 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 1) (let 3 tobj (oproj 1 1) (let 4 tobj (ap 0 ((var 2))) (let 5 tobj (fap "LcnfProof.Test.myMap" ((var 0) (var 3))) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 4) (var 5))) (ret 6))))))))))
  (decl "LcnfProof.Test.t38" () tobj (let 0 tobj (fap "LcnfProof.Test.t38._closed_3" ()) (ret 0)))
  (decl "LcnfProof.Test.t38._closed_0" () obj (let 0 tagged (lit_nat 7) (let 1 obj (pap "Nat.add" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.t38._closed_1" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t38._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t38._closed_1" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t38._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t38._closed_2" ()) (let 1 obj (fap "LcnfProof.Test.t38._closed_0" ()) (let 2 tobj (fap "LcnfProof.Test.myMap" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.cons" 1 2 0 0) ((num 9) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())))
