(impure_program
 "LcnfProof.Test.t07"
 (decls
  (decl "LcnfProof.Test.t07" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_8" ()) (ret 0)))
  (decl "List.lengthTR._redArg" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 tobj (fap "List.lengthTRAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.lengthTRAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 1) (var 4))) (let 6 tobj (fap "List.lengthTRAux._redArg" ((var 3) (var 5))) (ret 6))))))))))
  (decl "LcnfProof.Test.t07._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 6) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_0" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_1" ()) (let 1 tagged (lit_nat 9) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_2" ()) (let 1 tagged (lit_nat 5) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_3" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_4" ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_6" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_5" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_7" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_6" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t07._closed_8" () tobj (let 0 tobj (fap "LcnfProof.Test.t07._closed_7" ()) (let 1 tobj (fap "List.lengthTR._redArg" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (num 8)))
