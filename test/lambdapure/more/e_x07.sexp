(impure_program
 "LcnfProof.Test.Impure.x07"
 (decls
  (decl "LcnfProof.Test.Impure.pick" ((0 (enum "Bool" u8)) (1 tobj) (2 tobj)) tobj (cases 0 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tobj (fap "Nat.mul" ((var 1) (var 2))) (ret 3))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 4 tobj (fap "Nat.add" ((var 1) (var 2))) (ret 4))))))
  (decl "LcnfProof.Test.Impure.x07" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x07._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x07._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 3) (let 2 (enum "Bool" u8) (lit_u8 1) (let 3 tobj (fap "LcnfProof.Test.Impure.pick" ((var 2) (var 1) (var 0))) (ret 3))))))
  (decl "LcnfProof.Test.Impure.x07._closed_1" () tobj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 3) (let 2 (enum "Bool" u8) (lit_u8 0) (let 3 tobj (fap "LcnfProof.Test.Impure.pick" ((var 2) (var 1) (var 0))) (ret 3))))))
  (decl "LcnfProof.Test.Impure.x07._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x07._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.x07._closed_0" ()) (let 2 tobj (fap "Nat.add" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 19)))
