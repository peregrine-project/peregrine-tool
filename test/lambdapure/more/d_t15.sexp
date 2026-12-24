(impure_program
 "LcnfProof.Test.t15"
 (decls
  (decl "LcnfProof.Test.t15" () tobj (let 0 tobj (fap "LcnfProof.Test.t15._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.withLocal" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 tobj (fap "LcnfProof.Test.withLocal.go" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.t15._closed_0" () tobj (let 0 tagged (lit_nat 30) (let 1 tobj (fap "LcnfProof.Test.withLocal" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.withLocal.go" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 2))) (cases 3 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 tobj (fap "Nat.mul" ((var 5) (var 5))) (let 7 tobj (fap "Nat.add" ((var 1) (var 6))) (let 8 tobj (fap "LcnfProof.Test.withLocal.go" ((var 5) (var 7))) (ret 8)))))))))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.mul" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 8555)))
