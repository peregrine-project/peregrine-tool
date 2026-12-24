(impure_program
 "LcnfProof.Test.Builtins.b14"
 (decls
  (decl "List.appendTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "List.reverse._redArg" ((var 0))) (let 3 tobj (fap "List.reverseAux._redArg" ((var 2) (var 1))) (ret 3))))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.Builtins.b14" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b14._closed_4" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.strEqs" ((0 obj) (1 obj)) tobj (let 2 (enum "Bool" u8) (fap "String.decEq" ((var 0) (var 1))) (let 3 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 3))) (let 5 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 4))) (ret 5))))))
  (decl "LcnfProof.Test.Builtins.b14._closed_0" () obj (let 0 obj (lit_str "ab") (ret 0)))
  (decl "LcnfProof.Test.Builtins.b14._closed_1" () tobj (let 0 obj (fap "LcnfProof.Test.Builtins.b14._closed_0" ()) (let 1 obj (fap "LcnfProof.Test.Builtins.b14._closed_0" ()) (let 2 tobj (fap "LcnfProof.Test.Builtins.strEqs" ((var 1) (var 1))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b14._closed_2" () obj (let 0 obj (lit_str "abc") (ret 0)))
  (decl "LcnfProof.Test.Builtins.b14._closed_3" () tobj (let 0 obj (fap "LcnfProof.Test.Builtins.b14._closed_2" ()) (let 1 obj (fap "LcnfProof.Test.Builtins.b14._closed_0" ()) (let 2 tobj (fap "LcnfProof.Test.Builtins.strEqs" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b14._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b14._closed_3" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b14._closed_1" ()) (let 2 tobj (fap "List.appendTR._redArg" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "String.decEq" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())))
