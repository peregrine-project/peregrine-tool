(impure_program
 "LcnfProof.Test.t14"
 (decls
  (decl "LcnfProof.Test.jp" ((0 tobj) (1 tobj)) tobj (jp 2 ((3 tobj)) (let 4 tagged (lit_nat 2) (let 5 tobj (fap "Nat.mod" ((var 3) (var 4))) (let 6 tagged (lit_nat 0) (let 7 (enum "Bool" u8) (fap "Nat.decEq" ((var 5) (var 6))) (cases 7 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 8 tobj (fap "Nat.add" ((var 3) (var 3))) (ret 8))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 9 tagged (lit_nat 1) (let 10 tobj (fap "Nat.shiftRight" ((var 3) (var 9))) (let 11 tobj (fap "Nat.add" ((var 3) (var 10))) (ret 11))))))))))) (let 12 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (cases 12 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 13 tagged (lit_nat 7) (let 14 tobj (fap "Nat.add" ((var 1) (var 13))) (jmp 2 ((var 14)))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 15 tagged (lit_nat 2) (let 16 tobj (fap "Nat.mul" ((var 0) (var 15))) (jmp 2 ((var 16)))))))))))
  (decl "LcnfProof.Test.t14" () tobj (let 0 tobj (fap "LcnfProof.Test.t14._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.t14._closed_0" () tobj (let 0 tagged (lit_nat 9) (let 1 tagged (lit_nat 3) (let 2 tobj (fap "LcnfProof.Test.jp" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t14._closed_1" () tobj (let 0 tagged (lit_nat 3) (let 1 tagged (lit_nat 9) (let 2 tobj (fap "LcnfProof.Test.jp" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t14._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t14._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.t14._closed_0" ()) (let 2 tobj (fap "Nat.add" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.mod" 2)
  (extern "Nat.mul" 2)
  (extern "Nat.shiftRight" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 24)))
