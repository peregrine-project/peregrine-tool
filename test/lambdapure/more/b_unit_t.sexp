(impure_program
 "LcnfProof.Bench.unit_t"
 (decls
  (decl "LcnfProof.Bench.unit_t" () tagged (let 0 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (ret 0)))
  (decl "LcnfProof.Bench.Top.unit" ((0 tagged)) tagged (let 1 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (ret 1)))
  (decl "LcnfProof.Bench.Top.unit._redArg" ((0 void)) tagged (let 1 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (ret 1))))
 (externs)
 (inductives
  (inductive "PUnit" 0 tagged ((constructor "PUnit.unit" 0 0 0 (ctor_info "PUnit.unit" 0 0 0 0) ()))))
 (expected (obj (ctor_info "PUnit.unit" 0 0 0 0) () ())))
