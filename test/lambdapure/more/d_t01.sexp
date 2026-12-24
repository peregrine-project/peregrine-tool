(impure_program
 "LcnfProof.Test.t01"
 (decls
  (decl "LcnfProof.Test.arith" ((0 tobj) (1 tobj) (2 tobj)) tobj (let 3 tobj (fap "Nat.mul" ((var 1) (var 2))) (let 4 tobj (fap "Nat.add" ((var 0) (var 3))) (let 5 tagged (lit_nat 1) (let 6 tobj (fap "Nat.sub" ((var 4) (var 5))) (ret 6))))))
  (decl "LcnfProof.Test.t01" () tobj (let 0 tobj (fap "LcnfProof.Test.t01._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t01._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 3) (let 2 tagged (lit_nat 2) (let 3 tobj (fap "LcnfProof.Test.arith" ((var 2) (var 1) (var 0))) (ret 3)))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2)
  (extern "Nat.sub" 2))
 (inductives)
 (expected (num 13)))
