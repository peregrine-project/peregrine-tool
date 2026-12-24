(impure_program
 "LcnfProof.Test.t30"
 (decls
  (decl "LcnfProof.Test.t30" () tobj (let 0 tagged (lit_nat 25) (ret 0)))
  (decl "LcnfProof.Test.Point.x" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1)))))))
  (decl "LcnfProof.Test.Point.y" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 2))))))))
 (externs)
 (inductives
  (inductive "LcnfProof.Test.Point" 0 obj ((constructor "LcnfProof.Test.Point.mk" 0 0 2 (ctor_info "LcnfProof.Test.Point.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 25)))
