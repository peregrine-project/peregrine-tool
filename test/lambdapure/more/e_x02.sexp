(impure_program
 "LcnfProof.Test.Impure.x02"
 (decls
  (decl "LcnfProof.Test.Impure.mkSP" ((0 tobj)) obj (let 1 u8 (fap "UInt8.ofNat" ((var 0))) (let 2 u8 (lit_u8 1) (let 3 u8 (fap "UInt8.add" ((var 1) (var 2))) (let 4 tagged (lit_nat 2) (let 5 tobj (fap "Nat.mul" ((var 0) (var 4))) (let 6 u64 (fap "UInt64.ofNat" ((var 0))) (let 7 u64 (lit_u64 1000) (let 8 u64 (fap "UInt64.mul" ((var 6) (var 7))) (let 9 u16 (fap "UInt16.ofNat" ((var 0))) (let 10 u16 (lit_u16 7) (let 11 u16 (fap "UInt16.add" ((var 9) (var 10))) (let 12 obj (ctor (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) ((var 5))) (sset 12 1 10 3 u8 (sset 12 1 0 8 u64 (sset 12 1 8 11 u16 (ret 12)))))))))))))))))
  (decl "LcnfProof.Test.Impure.x02" () obj (let 0 obj (fap "LcnfProof.Test.Impure.x02._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x02._closed_0" () obj (let 0 tagged (lit_nat 9) (let 1 obj (fap "LcnfProof.Test.Impure.mkSP" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.mul" 2)
  (extern "UInt16.add" 2)
  (extern "UInt16.ofNat" 1)
  (extern "UInt64.mul" 2)
  (extern "UInt64.ofNat" 1)
  (extern "UInt8.add" 2)
  (extern "UInt8.ofNat" 1))
 (inductives
  (inductive "LcnfProof.Test.Impure.SP" 0 obj ((constructor "LcnfProof.Test.Impure.SP.mk" 0 0 4 (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) ((scalar 1 10 u8) (object 0 tobj) (scalar 8 0 u64) (scalar 2 8 u16))))))
 (expected (obj (ctor_info "LcnfProof.Test.Impure.SP.mk" 0 1 0 11) ((num 18)) ((11 10) (1 9000) (9 16)))))
