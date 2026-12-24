(impure_program
 "LcnfProof.Test.Impure.x09"
 (decls
  (decl "LcnfProof.Test.Impure.compose" ((0 obj) (1 obj) (2 tobj)) tobj (let 3 tobj (ap 1 ((var 2))) (let 4 tobj (ap 0 ((var 3))) (ret 4))))
  (decl "LcnfProof.Test.Impure.x09" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x09._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x09._closed_0" () obj (let 0 obj (pap "LcnfProof.Test.Impure.x09._lam_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x09._closed_1" () obj (let 0 obj (pap "LcnfProof.Test.Impure.x09._lam_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x09._closed_2" () tobj (let 0 tagged (lit_nat 20) (let 1 obj (fap "LcnfProof.Test.Impure.x09._closed_1" ()) (let 2 obj (fap "LcnfProof.Test.Impure.x09._closed_0" ()) (let 3 tobj (fap "LcnfProof.Test.Impure.compose" ((var 2) (var 1) (var 0))) (ret 3))))))
  (decl "LcnfProof.Test.Impure.x09._lam_0" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Impure.x09._lam_1" ((0 tobj)) tobj (let 1 tagged (lit_nat 2) (let 2 tobj (fap "Nat.mul" ((var 0) (var 1))) (ret 2)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2))
 (inductives)
 (expected (num 41)))
