(impure_program "main"
 (decls
  (decl "main" () u8 (let 1 u8 (lit_u8 1) (let 2 u8 (lit_u8 2) (let 0 obj (ctor (ctor_info "Two.mk" 0 0 0 1) ()) (sset 0 0 0 1 u8 (sset 0 0 0 2 u8 (let 3 u8 (sproj 0 0 0) (ret 3)))))))))
 (externs)
 (inductives
  (inductive "Two" 0 obj ((constructor "Two.mk" 0 0 1 (ctor_info "Two.mk" 0 0 0 1) ((scalar 1 0 u8))))))
 (expected (num 2)))
