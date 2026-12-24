(impure_program
 "LcnfProof.Bench.demo0_t"
 (decls
  (decl "LcnfProof.Bench.demo0_t" () tobj (let 0 tobj (fap "LcnfProof.Bench.Top.demo0._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Bench.Top.demo0" ((0 tagged)) tobj (let 1 tobj (fap "LcnfProof.Bench.Top.demo0._closed_0" ()) (ret 1)))
  (decl "LcnfProof.Bench.Top.demo0._closed_0" () tobj (let 0 tobj (fap "LcnfProof.Bench.Top.demo0._redArg" (erased)) (ret 0)))
  (decl "LcnfProof.Bench.Top.demo0._redArg" ((0 void)) tobj (let 1 tobj (fap "LcnfProof.Bench.Top.demo0._redArg._closed_2" ()) (ret 1)))
  (decl "LcnfProof.Bench.Top.demo0._redArg._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Bench.Top.demo0._redArg._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Bench.Top.demo0._redArg._closed_0" ()) (let 1 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Bench.Top.demo0._redArg._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Bench.Top.demo0._redArg._closed_1" ()) (let 1 tagged (ctor (ctor_info "PUnit.unit" 0 0 0 0) ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs)
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "PUnit" 0 tagged ((constructor "PUnit.unit" 0 0 0 (ctor_info "PUnit.unit" 0 0 0 0) ()))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((obj (ctor_info "PUnit.unit" 0 0 0 0) () ()) (obj (ctor_info "List.cons" 1 2 0 0) ((obj (ctor_info "PUnit.unit" 0 0 0 0) () ()) (obj (ctor_info "List.cons" 1 2 0 0) ((obj (ctor_info "PUnit.unit" 0 0 0 0) () ()) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())))
