(impure_program
 "LcnfProof.Test.t02"
 (decls
  (decl "LcnfProof.Test.arith2" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "Nat.div" ((var 0) (var 1))) (let 3 tobj (fap "Nat.mod" ((var 0) (var 1))) (let 4 tobj (fap "Nat.add" ((var 2) (var 3))) (let 5 tagged (lit_nat 2) (let 6 tobj (fap "Nat.pow" ((var 5) (var 1))) (let 7 tobj (fap "Nat.add" ((var 4) (var 6))) (ret 7))))))))
  (decl "LcnfProof.Test.t02" () tobj (let 0 tobj (fap "LcnfProof.Test.t02._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t02._closed_0" () tobj (let 0 tagged (lit_nat 7) (let 1 tagged (lit_nat 100) (let 2 tobj (fap "LcnfProof.Test.arith2" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.div" 2)
  (extern "Nat.mod" 2)
  (extern "Nat.pow" 2))
 (inductives)
 (expected (num 144)))
