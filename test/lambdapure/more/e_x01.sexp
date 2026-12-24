(impure_program
 "LcnfProof.Test.Impure.x01"
 (decls
  (decl "LcnfProof.Test.Impure.mkSP" ((0 tobj)) obj (let 1 u8 (fap "UInt8.ofNat" ((var 0))) (let 2 u8 (lit_u8 1) (let 3 u8 (fap "UInt8.add" ((var 1) (var 2))) (let 4 tagged (lit_nat 2) (let 5 tobj (fap "Nat.mul" ((var 0) (var 4))) (let 6 u64 (fap "UInt64.ofNat" ((var 0))) (let 7 u64 (lit_u64 1000) (let 8 u64 (fap "UInt64.mul" ((var 6) (var 7))) (let 9 u16 (fap "UInt16.ofNat" ((var 0))) (let 10 u16 (lit_u16 7) (let 11 u16 (fap "UInt16.add" ((var 9) (var 10))) (let 12 obj (ctor (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) ((var 5))) (sset 12 1 10 3 u8 (sset 12 1 0 8 u64 (sset 12 1 8 11 u16 (ret 12)))))))))))))))))
  (decl "LcnfProof.Test.Impure.sumSP" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) (let 1 u8 (sproj 1 10 0) (let 2 tobj (oproj 0 0) (let 3 u64 (sproj 1 0 0) (let 4 u16 (sproj 1 8 0) (let 5 tobj (fap "UInt8.toNat" ((var 1))) (let 6 tobj (fap "Nat.add" ((var 5) (var 2))) (let 7 tobj (fap "UInt64.toNat" ((var 3))) (let 8 tobj (fap "Nat.add" ((var 6) (var 7))) (let 9 tobj (fap "UInt16.toNat" ((var 4))) (let 10 tobj (fap "Nat.add" ((var 8) (var 9))) (ret 10)))))))))))))))
  (decl "LcnfProof.Test.Impure.x01" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x01._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.SP.a" ((0 obj)) u8 (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) (let 1 u8 (sproj 1 10 0) (let 2 tobj (oproj 0 0) (let 3 u64 (sproj 1 0 0) (let 4 u16 (sproj 1 8 0) (ret 1)))))))))
  (decl "LcnfProof.Test.Impure.SP.b" ((0 obj)) u64 (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) (let 1 u8 (sproj 1 10 0) (let 2 tobj (oproj 0 0) (let 3 u64 (sproj 1 0 0) (let 4 u16 (sproj 1 8 0) (ret 3)))))))))
  (decl "LcnfProof.Test.Impure.SP.c" ((0 obj)) u16 (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) (let 1 u8 (sproj 1 10 0) (let 2 tobj (oproj 0 0) (let 3 u64 (sproj 1 0 0) (let 4 u16 (sproj 1 8 0) (ret 4)))))))))
  (decl "LcnfProof.Test.Impure.SP.n" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) (let 1 u8 (sproj 1 10 0) (let 2 tobj (oproj 0 0) (let 3 u64 (sproj 1 0 0) (let 4 u16 (sproj 1 8 0) (ret 2)))))))))
  (decl "LcnfProof.Test.Impure.x01._closed_0" () obj (let 0 tagged (lit_nat 5) (let 1 obj (fap "LcnfProof.Test.Impure.mkSP" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x01._closed_1" () tobj (let 0 obj (fap "LcnfProof.Test.Impure.x01._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.sumSP" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2)
  (extern "UInt16.add" 2)
  (extern "UInt16.ofNat" 1)
  (extern "UInt16.toNat" 1)
  (extern "UInt64.mul" 2)
  (extern "UInt64.ofNat" 1)
  (extern "UInt64.toNat" 1)
  (extern "UInt8.add" 2)
  (extern "UInt8.ofNat" 1)
  (extern "UInt8.toNat" 1))
 (inductives
  (inductive "LcnfProof.Test.Impure.SP" 0 obj ((constructor "LcnfProof.Test.Impure.SP.mk" 0 0 4 (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) ((scalar 1 10 u8) (object 0 tobj) (scalar 8 0 u64) (scalar 2 8 u16))))))
 (expected (num 5028)))
