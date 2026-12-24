(impure_program
 "LcnfProof.Test.Mono.tv1"
 (decls
  (decl "Fin.add" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "Nat.add" ((var 1) (var 2))) (let 4 tobj (fap "Nat.mod" ((var 3) (var 0))) (ret 4))))
  (decl "LcnfProof.Test.Mono.finAdd" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 10) (let 3 tobj (fap "Fin.add" ((var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Test.Mono.tv1" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv1._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tv1._closed_0" () tobj (let 0 tagged (lit_nat 10) (let 1 tagged (lit_nat 7) (let 2 tobj (fap "Nat.mod" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Mono.tv1._closed_1" () tobj (let 0 tagged (lit_nat 10) (let 1 tagged (lit_nat 8) (let 2 tobj (fap "Nat.mod" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Mono.tv1._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv1._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.Mono.tv1._closed_0" ()) (let 2 tobj (fap "LcnfProof.Test.Mono.finAdd" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mod" 2))
 (inductives)
 (expected (num 5)))
