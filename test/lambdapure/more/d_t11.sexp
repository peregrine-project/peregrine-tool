(impure_program
 "LcnfProof.Test.t11"
 (decls
  (decl "LcnfProof.Test.isEven" ((0 tobj)) u8 (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 2)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 1) (let 4 tobj (fap "Nat.sub" ((var 0) (var 3))) (let 5 (enum "Bool" u8) (fap "LcnfProof.Test.isOdd" ((var 4))) (ret 5))))))))))
  (decl "LcnfProof.Test.isOdd" ((0 tobj)) u8 (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (let 3 (enum "Bool" u8) (lit_u8 0) (ret 3))) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 (enum "Bool" u8) (fap "LcnfProof.Test.isEven" ((var 5))) (ret 6))))))))))
  (decl "LcnfProof.Test.t11" () u8 (let 0 (enum "Bool" u8) (fap "LcnfProof.Test.t11._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t11._closed_0" () u8 (let 0 tagged (lit_nat 101) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.isEven" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 0)))
