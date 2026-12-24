(impure_program
 "LcnfProof.Bench.triangle_acc_t"
 (decls
  (decl "LcnfProof.Bench.triangle_acc_t" () tobj (let 0 tobj (fap "LcnfProof.Bench.triangle_acc_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Bench.Top.triangle_acc" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 tobj (fap "LcnfProof.Bench.Top.triangle_acc_loop" ((var 1) (var 0))) (ret 2))))
  (decl "LcnfProof.Bench.Top.triangle_acc_loop" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 1) (var 2))) (cases 3 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 0)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 1) (var 4))) (let 6 tobj (fap "Nat.add" ((var 5) (var 0))) (let 7 tobj (fap "LcnfProof.Bench.Top.triangle_acc_loop" ((var 6) (var 5))) (ret 7)))))))))))
  (decl "LcnfProof.Bench.triangle_acc_t._closed_0" () tobj (let 0 tagged (lit_nat 10) (let 1 tobj (fap "LcnfProof.Bench.Top.triangle_acc" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 45)))
