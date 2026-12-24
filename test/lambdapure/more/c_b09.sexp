(impure_program
 "LcnfProof.Test.Builtins.b09"
 (decls
  (decl "LcnfProof.Test.Builtins.b09" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b09._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.mk" ((0 tobj)) obj (let 1 obj (fap "Array.emptyWithCapacity" (erased (var 0))) (let 2 tagged (lit_nat 0) (let 3 tagged (lit_nat 1) (let 4 obj (ctor (ctor_info "Std.Legacy.Range.mk" 0 3 0 0) ((var 2) (var 0) (var 3))) (let 5 obj (fap "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.LcnfProof.Test.Builtins.mk.spec_0._redArg" ((var 4) (var 1) (var 2))) (ret 5)))))))
  (decl "LcnfProof.Test.Builtins.swaps" ((0 obj) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "Array.size" (erased (var 0))) (let 4 (enum "Bool" u8) (fap "Nat.decLt" ((var 1) (var 3))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 5 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (ret 5))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 6 (enum "Bool" u8) (fap "Nat.decLt" ((var 2) (var 3))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 7 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (ret 7))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 8 obj (fap "Array.swap" (erased (var 0) (var 1) (var 2) erased erased)) (let 9 tobj (fap "Array.toList" (erased (var 8))) (ret 9)))))))))))))
  (decl "LcnfProof.Test.Builtins.b09._closed_0" () obj (let 0 tagged (lit_nat 5) (let 1 obj (fap "LcnfProof.Test.Builtins.mk" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b09._closed_1" () tobj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 0) (let 2 obj (fap "LcnfProof.Test.Builtins.b09._closed_0" ()) (let 3 tobj (fap "LcnfProof.Test.Builtins.swaps" ((var 2) (var 1) (var 0))) (ret 3))))))
  (decl "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.LcnfProof.Test.Builtins.mk.spec_0" ((0 obj) (1 obj) (2 tobj) (3 erased) (4 erased)) obj (let 5 obj (fap "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.LcnfProof.Test.Builtins.mk.spec_0._redArg" ((var 0) (var 1) (var 2))) (ret 5)))
  (decl "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.LcnfProof.Test.Builtins.mk.spec_0._redArg" ((0 obj) (1 obj) (2 tobj)) obj (cases 0 ((alt (ctor_info "Std.Legacy.Range.mk" 0 3 0 0) (let 3 tobj (oproj 0 0) (let 4 tobj (oproj 1 0) (let 5 tobj (oproj 2 0) (let 6 (enum "Bool" u8) (fap "Nat.decLt" ((var 2) (var 4))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 1)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 7 tobj (fap "Nat.mul" ((var 2) (var 2))) (let 8 obj (fap "Array.push" (erased (var 1) (var 7))) (let 9 tobj (fap "Nat.add" ((var 2) (var 5))) (let 10 obj (fap "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.LcnfProof.Test.Builtins.mk.spec_0._redArg" ((var 0) (var 8) (var 9))) (ret 10)))))))))))))))))
 (externs
  (extern "Array.emptyWithCapacity" 2)
  (extern "Array.push" 3)
  (extern "Array.size" 2)
  (extern "Array.swap" 6)
  (extern "Array.toList" 2)
  (extern "Nat.add" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.mul" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "Std.Legacy.Range" 0 obj ((constructor "Std.Legacy.Range.mk" 0 0 4 (ctor_info "Std.Legacy.Range.mk" 0 3 0 0) ((object 0 tobj) (object 1 tobj) (object 2 tobj) erased)))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 16) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 4) (obj (ctor_info "List.cons" 1 2 0 0) ((num 9) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())))
