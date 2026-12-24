(impure_program
 "LcnfProof.Test.t22"
 (decls
  (decl "LcnfProof.Test.t22" () tobj (let 0 tobj (fap "LcnfProof.Test.t22._closed_2" ()) (ret 0)))
  (decl "LcnfProof.Test.twice" ((0 obj) (1 tobj)) tobj (let 2 tobj (ap 0 ((var 1))) (let 3 tobj (ap 0 ((var 2))) (ret 3))))
  (decl "LcnfProof.Test.t22._closed_0" () obj (let 0 obj (pap "LcnfProof.Test.t22._lam_1" ()) (ret 0)))
  (decl "LcnfProof.Test.t22._closed_1" () obj (let 0 obj (fap "LcnfProof.Test.t22._closed_0" ()) (let 1 obj (pap "LcnfProof.Test.twice" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.t22._closed_2" () tobj (let 0 tagged (lit_nat 1) (let 1 obj (fap "LcnfProof.Test.t22._closed_1" ()) (let 2 tobj (fap "LcnfProof.Test.twice" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t22._lam_1" ((0 tobj)) tobj (let 1 tagged (lit_nat 3) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2)))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 13)))
