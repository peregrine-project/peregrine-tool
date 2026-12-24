(impure_program
 "LcnfProof.Test.Mono.tv2"
 (decls
  (decl "LcnfProof.Test.Mono.pos" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Mono.tv2" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv2._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tv2._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "LcnfProof.Test.Mono.pos" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tv2._closed_1" () tobj (let 0 tagged (lit_nat 2) (let 1 tobj (fap "LcnfProof.Test.Mono.tv2._closed_0" ()) (let 2 tobj (fap "Nat.mul" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2))
 (inductives)
 (expected (num 10)))
