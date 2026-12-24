(impure_program "main"
 (decls
  (decl "both" ((0 tobj) (1 tobj)) tobj
   (let 2 tobj (fap "Nat.gcd" ((var 0) (var 1)))
   (let 3 tobj (fap "Nat.log2" ((var 0)))
   (let 4 tobj (lit_nat 100)
   (let 5 tobj (fap "Nat.mul" ((var 3) (var 4)))
   (let 6 tobj (fap "Nat.add" ((var 2) (var 5)))
   (ret 6)))))))
  (decl "main" () tobj
   (let 0 tobj (lit_nat 1071) (let 1 tobj (lit_nat 462)
   (let 2 tobj (lit_nat 0) (let 3 tobj (lit_nat 1) (let 4 tobj (lit_nat 4611686018427387904)
   (let 5 tobj (fap "both" ((var 0) (var 1)))
   (let 6 tobj (fap "both" ((var 2) (var 1)))
   (let 7 tobj (fap "both" ((var 3) (var 2)))
   (let 8 tobj (fap "both" ((var 4) (var 1)))
   (let 9 tobj (fap "Nat.add" ((var 5) (var 6)))
   (let 10 tobj (fap "Nat.add" ((var 7) (var 8)))
   (let 11 tobj (fap "Nat.add" ((var 9) (var 10)))
   (ret 11)))))))))))))))
 (externs (extern "Nat.gcd" 2) (extern "Nat.log2" 1) (extern "Nat.mul" 2) (extern "Nat.add" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 7686)))
