(impure_program
 "LcnfProof.Test.Defects.d2"
 (decls
  (decl "LcnfProof.Test.Defects.addK" ((0 tobj)) tobj (let 1 tobj (fap "LcnfProof.Test.Defects.k" ()) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Defects.d2" () tobj (let 0 tobj (fap "LcnfProof.Test.Defects.d2._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Defects.k" () tobj (let 0 tagged (lit_nat 5) (ret 0)))
  (decl "LcnfProof.Test.Defects.d2._closed_0" () tobj (let 0 tagged (lit_nat 1) (let 1 tobj (fap "LcnfProof.Test.Defects.addK" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 6)))
