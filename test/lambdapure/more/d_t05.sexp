(impure_program
 "LcnfProof.Test.t05"
 (decls
  (decl "LcnfProof.Test.sumTo" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 1) (let 4 tobj (fap "Nat.sub" ((var 0) (var 3))) (let 5 tobj (fap "Nat.add" ((var 4) (var 3))) (let 6 tobj (fap "LcnfProof.Test.sumTo" ((var 4))) (let 7 tobj (fap "Nat.add" ((var 5) (var 6))) (ret 7))))))))))))
  (decl "LcnfProof.Test.t05" () tobj (let 0 tobj (fap "LcnfProof.Test.t05._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t05._closed_0" () tobj (let 0 tagged (lit_nat 200) (let 1 tobj (fap "LcnfProof.Test.sumTo" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 20100)))
