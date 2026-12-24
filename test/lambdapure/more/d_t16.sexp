(impure_program
 "LcnfProof.Test.t16"
 (decls
  (decl "LcnfProof.Test.t16" () tobj (let 0 tobj (fap "LcnfProof.Test.t16._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.t16._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "LcnfProof.Test.t16._lam_1" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.t16._closed_1" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "LcnfProof.Test.t16._lam_1" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.t16._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t16._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.t16._closed_0" ()) (let 2 tobj (fap "Nat.add" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t16._lam_1" ((0 tobj)) tobj (let 1 tobj (fap "Nat.mul" ((var 0) (var 0))) (let 2 tagged (lit_nat 1) (let 3 tobj (fap "Nat.add" ((var 1) (var 2))) (ret 3))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2))
 (inductives)
 (expected (num 27)))
