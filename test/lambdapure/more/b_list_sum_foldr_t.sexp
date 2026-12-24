(impure_program
 "LcnfProof.Bench.list_sum_foldr_t"
 (decls
  (decl "LcnfProof.Bench.list_sum_foldr_t" () tobj (let 0 tobj (fap "LcnfProof.Bench.list_sum_foldr_t._closed_0" ()) (ret 0)))
  (decl "List.replicateTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 3 tobj (fap "List.replicateTR.loop._redArg" ((var 1) (var 0) (var 2))) (ret 3))))
  (decl "LcnfProof.Bench.Top.list_sum_foldr" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 tagged (lit_nat 1) (let 3 tobj (fap "List.replicateTR._redArg" ((var 0) (var 2))) (let 4 tobj (fap "List.foldrTR._at_.LcnfProof.Bench.Top.list_sum_foldr.spec_0" ((var 1) (var 3))) (ret 4))))))
  (decl "LcnfProof.Bench.list_sum_foldr_t._closed_0" () tobj (let 0 tagged (lit_nat 10) (let 1 tobj (fap "LcnfProof.Bench.Top.list_sum_foldr" ((var 0))) (ret 1))))
  (decl "List.replicateTR.loop._redArg" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tagged (lit_nat 0) (let 4 (enum "Bool" u8) (fap "Nat.decEq" ((var 1) (var 3))) (cases 4 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 2)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 5 tagged (lit_nat 1) (let 6 tobj (fap "Nat.sub" ((var 1) (var 5))) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 0) (var 2))) (let 8 tobj (fap "List.replicateTR.loop._redArg" ((var 0) (var 6) (var 7))) (ret 8)))))))))))
  (decl "List.foldrTR._at_.LcnfProof.Bench.Top.list_sum_foldr.spec_0" ((0 tobj) (1 tobj)) tobj (let 2 obj (fap "Array.mk" (erased (var 1))) (let 3 tobj (fap "Array.size" (erased (var 2))) (let 4 tagged (lit_nat 0) (let 5 (enum "Bool" u8) (fap "Nat.decLt" ((var 4) (var 3))) (cases 5 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 0)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 6 usize (fap "USize.ofNat" ((var 3))) (let 7 usize (lit_usize 0) (let 8 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Bench.Top.list_sum_foldr.spec_0.spec_0" ((var 2) (var 6) (var 7) (var 0))) (ret 8))))))))))))
  (decl "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Bench.Top.list_sum_foldr.spec_0.spec_0" ((0 obj) (1 usize) (2 usize) (3 tobj)) tobj (let 4 (enum "Bool" u8) (fap "USize.decEq" ((var 1) (var 2))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 5 usize (lit_usize 1) (let 6 usize (fap "USize.sub" ((var 1) (var 5))) (let 7 tobj (fap "Array.uget" (erased (var 0) (var 6) erased)) (let 8 tobj (fap "Nat.add" ((var 7) (var 3))) (let 9 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Bench.Top.list_sum_foldr.spec_0.spec_0" ((var 0) (var 6) (var 2) (var 8))) (ret 9))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (ret 3)))))))
 (externs
  (extern "Array.mk" 2)
  (extern "Array.size" 2)
  (extern "Array.uget" 4)
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.sub" 2)
  (extern "USize.decEq" 2)
  (extern "USize.ofNat" 1)
  (extern "USize.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 10)))
