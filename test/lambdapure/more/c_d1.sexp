(impure_program
 "LcnfProof.Test.Defects.d1"
 (decls
  (decl "LcnfProof.Test.Defects.d1" () tobj (let 0 tobj (fap "LcnfProof.Test.Defects.k" ()) (ret 0)))
  (decl "LcnfProof.Test.Defects.k" () tobj (let 0 tagged (lit_nat 5) (ret 0))))
 (externs)
 (inductives)
 (expected (num 5)))
