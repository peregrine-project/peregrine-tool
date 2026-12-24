(impure_program
 "LcnfProof.Test.Mono.tu2"
 (decls
  (decl "LcnfProof.Test.Mono.tu2" () u64 (let 0 u64 (fap "LcnfProof.Test.Mono.tu2._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.u64" ((0 u64) (1 u64)) u64 (let 2 u64 (lit_u64 3) (let 3 u64 (fap "UInt64.shiftLeft" ((var 0) (var 2))) (let 4 u64 (lit_u64 1) (let 5 u64 (fap "UInt64.add" ((var 1) (var 4))) (let 6 u64 (fap "UInt64.mod" ((var 3) (var 5))) (let 7 u64 (lit_u64 1000000007) (let 8 u64 (fap "UInt64.mul" ((var 0) (var 7))) (let 9 u64 (fap "UInt64.add" ((var 6) (var 8))) (ret 9))))))))))
  (decl "LcnfProof.Test.Mono.tu2._closed_0" () u64 (let 0 u64 (lit_u64 99) (let 1 u64 (lit_u64 123456789) (let 2 u64 (fap "LcnfProof.Test.Mono.u64" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "UInt64.add" 2)
  (extern "UInt64.mod" 2)
  (extern "UInt64.mul" 2)
  (extern "UInt64.shiftLeft" 2))
 (inductives)
 (expected (num 123456789864197535)))
