(impure_program
 "LcnfProof.Test.t04"
 (decls
  (decl "LcnfProof.Test.fib" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 1) (let 4 tobj (fap "Nat.sub" ((var 0) (var 3))) (let 5 (enum "Bool" u8) (fap "Nat.decEq" ((var 4) (var 1))) (cases 5 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 3)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 6 tobj (fap "Nat.sub" ((var 4) (var 3))) (let 7 tobj (fap "LcnfProof.Test.fib" ((var 6))) (let 8 tobj (fap "Nat.add" ((var 6) (var 3))) (let 9 tobj (fap "LcnfProof.Test.fib" ((var 8))) (let 10 tobj (fap "Nat.add" ((var 7) (var 9))) (ret 10))))))))))))))))))
  (decl "LcnfProof.Test.t04" () tobj (let 0 tobj (fap "LcnfProof.Test.t04._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t04._closed_0" () tobj (let 0 tagged (lit_nat 15) (let 1 tobj (fap "LcnfProof.Test.fib" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 610)))
