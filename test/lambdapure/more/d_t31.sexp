(impure_program
 "LcnfProof.Test.t31"
 (decls
  (decl "LcnfProof.Test.t31" () obj (let 0 obj (fap "LcnfProof.Test.t31._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.t31._closed_0" () obj (let 0 (enum "Bool" u8) (lit_u8 0) (let 1 tagged (lit_nat 6) (let 2 obj (ctor (ctor_info "Prod.mk" 0 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs)
 (inductives
  (inductive "Prod" 2 obj ((constructor "Prod.mk" 0 2 2 (ctor_info "Prod.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "Prod.mk" 0 2 0 0) ((num 6) (num 0)) ())))
