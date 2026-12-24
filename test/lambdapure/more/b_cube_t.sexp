(impure_program
 "LcnfProof.Bench.cube_t"
 (decls
  (decl "LcnfProof.Bench.cube_t" () tobj (let 0 tagged (lit_nat 27000000) (ret 0)))
  (decl "LcnfProof.Bench.Top.cube" ((0 tagged)) tobj (let 1 tagged (lit_nat 27000000) (ret 1)))
  (decl "LcnfProof.Bench.Top.cube._redArg" ((0 void)) tobj (let 1 tagged (lit_nat 27000000) (ret 1))))
 (externs)
 (inductives)
 (expected (num 27000000)))
