(impure_program
 "LcnfProof.Test.Builtins.b12"
 (decls
  (decl "List.appendTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "List.reverse._redArg" ((var 0))) (let 3 tobj (fap "List.reverseAux._redArg" ((var 2) (var 1))) (ret 3))))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.Builtins.b12" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b12._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.emptyArr" ((0 tobj)) tobj (let 1 obj (fap "Array.mkEmpty" (erased (var 0))) (let 2 tobj (fap "Array.toList" (erased (var 1))) (let 3 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 0) (var 3))) (let 5 tobj (fap "List.appendTR._redArg" ((var 2) (var 4))) (ret 5)))))))
  (decl "LcnfProof.Test.Builtins.b12._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "LcnfProof.Test.Builtins.emptyArr" ((var 0))) (ret 1)))))
 (externs
  (extern "Array.mkEmpty" 2)
  (extern "Array.toList" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 4) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())))
