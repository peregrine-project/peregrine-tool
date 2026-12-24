(impure_program
 "LcnfProof.Bench.triangle_foldl_t"
 (decls
  (decl "List.range" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.range.loop" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Bench.triangle_foldl_t" () tobj (let 0 tobj (fap "LcnfProof.Bench.triangle_foldl_t._closed_0" ()) (ret 0)))
  (decl "List.range.loop" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 2))) (cases 3 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 1))) (let 7 tobj (fap "List.range.loop" ((var 5) (var 6))) (ret 7)))))))))))
  (decl "LcnfProof.Bench.Top.triangle_foldl" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 tobj (fap "List.range" ((var 0))) (let 3 tobj (fap "List.foldl._at_.LcnfProof.Bench.Top.list_sum_foldl.spec_0" ((var 1) (var 2))) (ret 3)))))
  (decl "LcnfProof.Bench.triangle_foldl_t._closed_0" () tobj (let 0 tagged (lit_nat 10) (let 1 tobj (fap "LcnfProof.Bench.Top.triangle_foldl" ((var 0))) (ret 1))))
  (decl "List.foldl._at_.LcnfProof.Bench.Top.list_sum_foldl.spec_0" ((0 tobj) (1 tobj)) tobj (cases 1 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 0)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 1) (let 3 tobj (oproj 1 1) (let 4 tobj (fap "Nat.add" ((var 0) (var 2))) (let 5 tobj (fap "List.foldl._at_.LcnfProof.Bench.Top.list_sum_foldl.spec_0" ((var 4) (var 3))) (ret 5))))))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 45)))
