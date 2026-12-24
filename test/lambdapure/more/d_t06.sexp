(impure_program
 "LcnfProof.Test.t06"
 (decls
  (decl "LcnfProof.Test.rev" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "LcnfProof.Test.rev" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.t06" () tobj (let 0 tobj (fap "LcnfProof.Test.t06._closed_5" ()) (ret 0)))
  (decl "LcnfProof.Test.t06._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 5) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t06._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t06._closed_0" ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t06._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t06._closed_1" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t06._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t06._closed_2" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t06._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t06._closed_3" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t06._closed_5" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.t06._closed_4" ()) (let 2 tobj (fap "LcnfProof.Test.rev" ((var 1) (var 0))) (ret 2))))))
 (externs)
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 5) (obj (ctor_info "List.cons" 1 2 0 0) ((num 4) (obj (ctor_info "List.cons" 1 2 0 0) ((num 3) (obj (ctor_info "List.cons" 1 2 0 0) ((num 2) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())))
