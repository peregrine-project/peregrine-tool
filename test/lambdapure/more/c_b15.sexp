(impure_program
 "LcnfProof.Test.Builtins.b15"
 (decls
  (decl "LcnfProof.Test.Builtins.b15" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b15._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.liftQ" ((0 tobj)) tobj (let 1 tagged (lit_nat 3) (let 2 tobj (fap "Nat.mod" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Builtins.mkQ" ((0 tobj)) tobj (ret 0))
  (decl "LcnfProof.Test.Builtins.b15._closed_0" () tobj (let 0 tagged (lit_nat 11) (let 1 tobj (fap "LcnfProof.Test.Builtins.mkQ" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b15._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b15._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.liftQ" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.mod" 2))
 (inductives)
 (expected (num 2)))
