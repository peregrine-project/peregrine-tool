(impure_program
 "LcnfProof.Test.Mono.tv7"
 (decls
  (decl "LcnfProof.Test.Mono.tv7" () obj (let 0 obj (fap "LcnfProof.Test.Mono.tv7._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tv7._closed_0" () obj (let 0 tagged (lit_nat 2) (let 1 tagged (lit_nat 1) (let 2 tagged (lit_nat 2) (let 3 obj (fap "Array.mkEmpty" (erased (var 2))) (let 4 obj (fap "Array.push" (erased (var 3) (var 1))) (let 5 obj (fap "Array.push" (erased (var 4) (var 2))) (ret 5))))))))
  (decl "LcnfProof.Test.Mono.tv7._closed_1" () obj (let 0 tagged (lit_nat 3) (let 1 obj (fap "LcnfProof.Test.Mono.tv7._closed_0" ()) (let 2 obj (fap "Array.push" (erased (var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Array.mkEmpty" 2)
  (extern "Array.push" 3))
 (inductives)
 (expected (obj (ctor_info "Array.mk" 0 1 0 0) ((obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 2) (obj (ctor_info "List.cons" 1 2 0 0) ((num 3) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())))
