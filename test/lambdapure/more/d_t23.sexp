(impure_program
 "LcnfProof.Test.t23"
 (decls
  (decl "LcnfProof.Test.t23" () tobj (let 0 tobj (fap "LcnfProof.Test.t23._closed_5" ()) (ret 0)))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.t23._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t23._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t23._closed_0" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t23._closed_2" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t23._closed_3" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.t23._closed_2" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t23._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t23._closed_3" ()) (let 1 tobj (fap "LcnfProof.Test.t23._closed_1" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t23._closed_5" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.t23._closed_4" ()) (let 2 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_1" ((var 1) (var 0))) (ret 2)))))
  (decl "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_0" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (let 2 tobj (fap "List.reverse._redArg" ((var 1))) (ret 2))) (alt (ctor_info "List.cons" 1 2 0 0) (let 3 tobj (oproj 0 0) (let 4 tobj (oproj 1 0) (let 5 tagged (lit_nat 1) (let 6 tobj (fap "Nat.add" ((var 3) (var 5))) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 6) (var 1))) (let 8 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_0" ((var 4) (var 7))) (ret 8)))))))))))
  (decl "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_1" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (let 2 tobj (fap "List.reverse._redArg" ((var 1))) (ret 2))) (alt (ctor_info "List.cons" 1 2 0 0) (let 3 tobj (oproj 0 0) (let 4 tobj (oproj 1 0) (let 5 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 6 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_0" ((var 3) (var 5))) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 6) (var 1))) (let 8 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t23.spec_1" ((var 4) (var 7))) (ret 8))))))))))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((obj (ctor_info "List.cons" 1 2 0 0) ((num 2) (obj (ctor_info "List.cons" 1 2 0 0) ((num 3) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ()) (obj (ctor_info "List.cons" 1 2 0 0) ((obj (ctor_info "List.cons" 1 2 0 0) ((num 4) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ()) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())))
