(impure_program
 "LcnfProof.Test.t28"
 (decls
  (decl "LcnfProof.Test.safeDiv" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 1) (var 2))) (cases 3 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tobj (fap "Nat.div" ((var 0) (var 1))) (let 5 obj (ctor (ctor_info "Option.some" 1 1 0 0) ((var 4))) (ret 5)))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 6 tagged (ctor (ctor_info "Option.none" 0 0 0 0) ()) (ret 6))))))))
  (decl "LcnfProof.Test.t28" () tobj (let 0 tobj (fap "LcnfProof.Test.t28._closed_0" ()) (cases 0 ((alt (ctor_info "Option.none" 0 0 0 0) (ret 0)) (alt (ctor_info "Option.some" 1 1 0 0) (let 1 tobj (oproj 0 0) (let 2 tagged (lit_nat 2) (let 3 tobj (fap "LcnfProof.Test.safeDiv" ((var 1) (var 2))) (ret 3)))))))))
  (decl "LcnfProof.Test.t28._closed_0" () tobj (let 0 tagged (lit_nat 5) (let 1 tagged (lit_nat 100) (let 2 tobj (fap "LcnfProof.Test.safeDiv" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.div" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "Option" 1 tobj ((constructor "Option.none" 0 1 0 (ctor_info "Option.none" 0 0 0 0) ()) (constructor "Option.some" 1 1 1 (ctor_info "Option.some" 1 1 0 0) ((object 0 tobj))))))
 (expected (obj (ctor_info "Option.some" 1 1 0 0) ((num 10)) ())))
