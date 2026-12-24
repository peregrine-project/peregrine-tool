(impure_program
 "LcnfProof.Test.Mono.tu8"
 (decls
  (decl "Char.ofNat" ((0 tobj)) u32 (jp 1 () (let 2 tagged (lit_nat 0) (let 3 u32 (fap "UInt32.ofBitVec" ((var 2))) (ret 3))) (let 4 tagged (lit_nat 55296) (let 5 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 4))) (cases 5 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 6 tagged (lit_nat 57343) (let 7 (enum "Bool" u8) (fap "Nat.decLt" ((var 6) (var 0))) (cases 7 ((alt (ctor_info "Bool.false" 0 0 0 0) (jmp 1 ())) (alt (ctor_info "Bool.true" 1 0 0 0) (let 8 tagged (lit_nat 1114112) (let 9 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 8))) (cases 9 ((alt (ctor_info "Bool.false" 0 0 0 0) (jmp 1 ())) (alt (ctor_info "Bool.true" 1 0 0 0) (let 10 u32 (fap "Char.ofNatAux" ((var 0) erased)) (ret 10))))))))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 11 u32 (fap "Char.ofNatAux" ((var 0) erased)) (ret 11)))))))))
  (decl "LcnfProof.Test.Mono.nextC" ((0 u32)) u32 (let 1 tobj (fap "UInt32.toNat" ((var 0))) (let 2 tagged (lit_nat 1) (let 3 tobj (fap "Nat.add" ((var 1) (var 2))) (let 4 u32 (fap "Char.ofNat" ((var 3))) (ret 4))))))
  (decl "LcnfProof.Test.Mono.tu8" () u32 (let 0 u32 (fap "LcnfProof.Test.Mono.tu8._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tu8._closed_0" () u32 (let 0 u32 (lit_u32 121) (let 1 u32 (fap "LcnfProof.Test.Mono.nextC" ((var 0))) (ret 1)))))
 (externs
  (extern "Char.ofNatAux" 2)
  (extern "Nat.add" 2)
  (extern "Nat.decLt" 2)
  (extern "UInt32.ofBitVec" 1)
  (extern "UInt32.toNat" 1))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 122)))
