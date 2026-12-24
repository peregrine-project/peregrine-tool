(impure_program
 "LcnfProof.Test.Impure.x05"
 (decls
  (decl "LcnfProof.Test.Impure.isRed" ((0 (enum "LcnfProof.Test.Impure.Color" u8))) u8 (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.Color.red" 0 0 0 0) (let 1 (enum "Bool" u8) (lit_u8 1) (ret 1))) (default (let 2 (enum "Bool" u8) (lit_u8 0) (ret 2))))))
  (decl "LcnfProof.Test.Impure.x05" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x05._closed_3" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x05._closed_0" () u8 (let 0 (enum "LcnfProof.Test.Impure.Color" u8) (lit_u8 0) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Impure.isRed" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x05._closed_1" () u8 (let 0 (enum "LcnfProof.Test.Impure.Color" u8) (lit_u8 2) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Impure.isRed" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x05._closed_2" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Impure.x05._closed_1" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x05._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x05._closed_2" ()) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Impure.x05._closed_0" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs)
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "LcnfProof.Test.Impure.Color" 0 u8 ((constructor "LcnfProof.Test.Impure.Color.red" 0 0 0 (ctor_info "LcnfProof.Test.Impure.Color.red" 0 0 0 0) ()) (constructor "LcnfProof.Test.Impure.Color.green" 1 0 0 (ctor_info "LcnfProof.Test.Impure.Color.green" 1 0 0 0) ()) (constructor "LcnfProof.Test.Impure.Color.blue" 2 0 0 (ctor_info "LcnfProof.Test.Impure.Color.blue" 2 0 0 0) ()) (constructor "LcnfProof.Test.Impure.Color.black" 3 0 0 (ctor_info "LcnfProof.Test.Impure.Color.black" 3 0 0 0) ()))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())))
