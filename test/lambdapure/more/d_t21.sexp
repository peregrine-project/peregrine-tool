(impure_program
 "LcnfProof.Test.t21"
 (decls
  (decl "LcnfProof.Test.t21" () tobj (let 0 tobj (fap "LcnfProof.Test.t21._closed_4" ()) (ret 0)))
  (decl "LcnfProof.Test.t21._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t21._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t21._closed_0" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t21._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t21._closed_1" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t21._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t21._closed_2" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t21._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t21._closed_3" ()) (let 1 tagged (lit_nat 0) (let 2 tobj (fap "List.foldrTR._at_.LcnfProof.Test.t21.spec_0" ((var 1) (var 0))) (ret 2)))))
  (decl "List.foldrTR._at_.LcnfProof.Test.t21.spec_0" ((0 tobj) (1 tobj)) tobj (let 2 obj (fap "Array.mk" (erased (var 1))) (let 3 tobj (fap "Array.size" (erased (var 2))) (let 4 tagged (lit_nat 0) (let 5 (enum "Bool" u8) (fap "Nat.decLt" ((var 4) (var 3))) (cases 5 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 0)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 6 usize (fap "USize.ofNat" ((var 3))) (let 7 usize (lit_usize 0) (let 8 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Test.t21.spec_0.spec_0" ((var 2) (var 6) (var 7) (var 0))) (ret 8))))))))))))
  (decl "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Test.t21.spec_0.spec_0" ((0 obj) (1 usize) (2 usize) (3 tobj)) tobj (let 4 (enum "Bool" u8) (fap "USize.decEq" ((var 1) (var 2))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 5 usize (lit_usize 1) (let 6 usize (fap "USize.sub" ((var 1) (var 5))) (let 7 tobj (fap "Array.uget" (erased (var 0) (var 6) erased)) (let 8 tagged (lit_nat 2) (let 9 tobj (fap "Nat.mul" ((var 8) (var 3))) (let 10 tobj (fap "Nat.add" ((var 7) (var 9))) (let 11 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.List.foldrTR._at_.LcnfProof.Test.t21.spec_0.spec_0" ((var 0) (var 6) (var 2) (var 10))) (ret 11))))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (ret 3)))))))
 (externs
  (extern "Array.mk" 2)
  (extern "Array.size" 2)
  (extern "Array.uget" 4)
  (extern "Nat.add" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.mul" 2)
  (extern "USize.decEq" 2)
  (extern "USize.ofNat" 1)
  (extern "USize.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 49)))
