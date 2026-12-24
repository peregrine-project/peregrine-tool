(impure_program
 "LcnfProof.Test.t08"
 (decls
  (decl "LcnfProof.Test.gcd'" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 1) (var 2))) (cases 3 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tobj (fap "Nat.mod" ((var 0) (var 1))) (let 5 tobj (fap "LcnfProof.Test.gcd'" ((var 1) (var 4))) (ret 5)))) (alt (ctor_info "Bool.true" 1 0 0 0) (ret 0)))))))
  (decl "LcnfProof.Test.t08" () tobj (let 0 tobj (fap "LcnfProof.Test.t08._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t08._closed_0" () tobj (let 0 tagged (lit_nat 462) (let 1 tagged (lit_nat 1071) (let 2 tobj (fap "LcnfProof.Test.gcd'" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.mod" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 21)))
