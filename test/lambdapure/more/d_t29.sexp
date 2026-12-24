(impure_program
 "LcnfProof.Test.t29"
 (decls
  (decl "LcnfProof.Test.t29" () obj (let 0 obj (fap "LcnfProof.Test.t29._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.Point.add" ((0 obj) (1 obj)) obj (cases 0 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (cases 1 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 4 tobj (oproj 0 1) (let 5 tobj (oproj 1 1) (let 6 tobj (fap "Nat.add" ((var 2) (var 4))) (let 7 tobj (fap "Nat.add" ((var 3) (var 5))) (let 8 obj (ctor (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((var 6) (var 7))) (ret 8)))))))))))))))
  (decl "LcnfProof.Test.Point.x" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1)))))))
  (decl "LcnfProof.Test.Point.y" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 2)))))))
  (decl "LcnfProof.Test.t29._closed_0" () obj (let 0 tagged (lit_nat 2) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t29._closed_1" () obj (let 0 tagged (lit_nat 20) (let 1 tagged (lit_nat 10) (let 2 obj (ctor (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t29._closed_2" () obj (let 0 obj (fap "LcnfProof.Test.t29._closed_1" ()) (let 1 obj (fap "LcnfProof.Test.t29._closed_0" ()) (let 2 obj (fap "LcnfProof.Test.Point.add" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "LcnfProof.Test.Point" 0 obj ((constructor "LcnfProof.Test.Point.mk" 0 0 2 (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((num 11) (num 22)) ())))
