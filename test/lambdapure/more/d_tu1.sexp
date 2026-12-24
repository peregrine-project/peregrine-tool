(impure_program
 "LcnfProof.Test.Mono.tu1"
 (decls
  (decl "LcnfProof.Test.Mono.tu1" () u8 (let 0 u8 (fap "LcnfProof.Test.Mono.tu1._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.u8" ((0 u8) (1 u8)) u8 (let 2 u8 (fap "UInt8.mul" ((var 0) (var 1))) (let 3 u8 (lit_u8 7) (let 4 u8 (fap "UInt8.add" ((var 2) (var 3))) (let 5 u8 (lit_u8 3) (let 6 u8 (fap "UInt8.div" ((var 0) (var 5))) (let 7 u8 (fap "UInt8.sub" ((var 4) (var 6))) (let 8 u8 (fap "UInt8.xor" ((var 7) (var 1))) (ret 8)))))))))
  (decl "LcnfProof.Test.Mono.tu1._closed_0" () u8 (let 0 u8 (lit_u8 77) (let 1 u8 (lit_u8 200) (let 2 u8 (fap "LcnfProof.Test.Mono.u8" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "UInt8.add" 2)
  (extern "UInt8.div" 2)
  (extern "UInt8.mul" 2)
  (extern "UInt8.sub" 2)
  (extern "UInt8.xor" 2))
 (inductives)
 (expected (num 160)))
