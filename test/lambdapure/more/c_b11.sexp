(impure_program
 "LcnfProof.Test.Builtins.b11"
 (decls
  (decl "LcnfProof.Test.Builtins.b11" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b11._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.repl" ((0 tobj) (1 tobj)) tobj (let 2 obj (fap "Array.replicate" (erased (var 0) (var 1))) (let 3 tobj (fap "Array.toList" (erased (var 2))) (ret 3))))
  (decl "LcnfProof.Test.Builtins.b11._closed_0" () tobj (let 0 tagged (lit_nat 8) (let 1 tagged (lit_nat 3) (let 2 tobj (fap "LcnfProof.Test.Builtins.repl" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Array.replicate" 3)
  (extern "Array.toList" 2))
 (inductives)
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())))
