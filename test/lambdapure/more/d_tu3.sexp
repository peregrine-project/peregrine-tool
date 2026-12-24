(impure_program
 "LcnfProof.Test.Mono.tu3"
 (decls
  (decl "LcnfProof.Test.Mono.mix" ((0 u32) (1 tobj)) tobj (let 2 u32 (fap "UInt32.ofNat" ((var 1))) (let 3 u32 (fap "UInt32.add" ((var 0) (var 2))) (let 4 tobj (fap "UInt32.toNat" ((var 3))) (let 5 u32 (lit_u32 5) (let 6 (enum "Bool" u8) (fap "UInt32.decLt" ((var 0) (var 5))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 4)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 7 tagged (lit_nat 1) (let 8 tobj (fap "Nat.add" ((var 4) (var 7))) (ret 8))))))))))))
  (decl "LcnfProof.Test.Mono.tu3" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tu3._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tu3._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 u32 (lit_u32 4294967295) (let 2 tobj (fap "LcnfProof.Test.Mono.mix" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "UInt32.add" 2)
  (extern "UInt32.decLt" 2)
  (extern "UInt32.ofNat" 1)
  (extern "UInt32.toNat" 1))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 2)))
