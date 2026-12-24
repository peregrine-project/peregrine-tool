(impure_program
 "LcnfProof.Test.Mono.tv5"
 (decls
  (decl "LcnfProof.Test.Mono.sumArr" ((0 obj)) tobj (let 1 tagged (lit_nat 0) (let 2 tobj (fap "Array.size" (erased (var 0))) (let 3 (enum "Bool" u8) (fap "Nat.decLt" ((var 1) (var 2))) (cases 3 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 1)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 4 (enum "Bool" u8) (fap "Nat.decLe" ((var 2) (var 2))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (cases 3 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 1)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 5 usize (lit_usize 0) (let 6 usize (fap "USize.ofNat" ((var 2))) (let 7 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Linter.EnvLinter.formatLinterResults.spec_2" ((var 0) (var 5) (var 6) (var 1))) (ret 7)))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 8 usize (lit_usize 0) (let 9 usize (fap "USize.ofNat" ((var 2))) (let 10 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Linter.EnvLinter.formatLinterResults.spec_2" ((var 0) (var 8) (var 9) (var 1))) (ret 10)))))))))))))))
  (decl "LcnfProof.Test.Mono.tv5" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv5._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tv5._closed_0" () obj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 3) (let 2 tagged (lit_nat 2) (let 3 tagged (lit_nat 1) (let 4 tagged (lit_nat 4) (let 5 obj (fap "Array.mkEmpty" (erased (var 4))) (let 6 obj (fap "Array.push" (erased (var 5) (var 3))) (let 7 obj (fap "Array.push" (erased (var 6) (var 2))) (let 8 obj (fap "Array.push" (erased (var 7) (var 1))) (let 9 obj (fap "Array.push" (erased (var 8) (var 4))) (ret 9))))))))))))
  (decl "LcnfProof.Test.Mono.tv5._closed_1" () tobj (let 0 obj (fap "LcnfProof.Test.Mono.tv5._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Mono.sumArr" ((var 0))) (ret 1))))
  (decl "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Linter.EnvLinter.formatLinterResults.spec_2" ((0 obj) (1 usize) (2 usize) (3 tobj)) tobj (let 4 (enum "Bool" u8) (fap "USize.decEq" ((var 1) (var 2))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 5 tobj (fap "Array.uget" (erased (var 0) (var 1) erased)) (let 6 tobj (fap "Nat.add" ((var 3) (var 5))) (let 7 usize (lit_usize 1) (let 8 usize (fap "USize.add" ((var 1) (var 7))) (let 9 tobj (fap "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Linter.EnvLinter.formatLinterResults.spec_2" ((var 0) (var 8) (var 2) (var 6))) (ret 9))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (ret 3)))))))
 (externs
  (extern "Array.mkEmpty" 2)
  (extern "Array.push" 3)
  (extern "Array.size" 2)
  (extern "Array.uget" 4)
  (extern "Nat.add" 2)
  (extern "Nat.decLe" 2)
  (extern "Nat.decLt" 2)
  (extern "USize.add" 2)
  (extern "USize.decEq" 2)
  (extern "USize.ofNat" 1))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 10)))
