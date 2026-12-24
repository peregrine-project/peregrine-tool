(impure_program
 "LcnfProof.Test.t10"
 (decls
  (decl "LcnfProof.Test.digits" ((0 tobj)) tobj (let 1 tagged (lit_nat 10) (let 2 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tobj (fap "Nat.div" ((var 0) (var 1))) (let 4 tobj (fap "LcnfProof.Test.digits" ((var 3))) (let 5 tobj (fap "Nat.mod" ((var 0) (var 1))) (let 6 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 6))) (let 8 tobj (fap "List.appendTR._redArg" ((var 4) (var 7))) (ret 8)))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 9 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 10 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 0) (var 9))) (ret 10)))))))))
  (decl "LcnfProof.Test.t10" () tobj (let 0 tobj (fap "LcnfProof.Test.t10._closed_0" ()) (ret 0)))
  (decl "List.appendTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "List.reverse._redArg" ((var 0))) (let 3 tobj (fap "List.reverseAux._redArg" ((var 2) (var 1))) (ret 3))))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.t10._closed_0" () tobj (let 0 tagged (lit_nat 9876543) (let 1 tobj (fap "LcnfProof.Test.digits" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decLt" 2)
  (extern "Nat.div" 2)
  (extern "Nat.mod" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 9) (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.cons" 1 2 0 0) ((num 7) (obj (ctor_info "List.cons" 1 2 0 0) ((num 6) (obj (ctor_info "List.cons" 1 2 0 0) ((num 5) (obj (ctor_info "List.cons" 1 2 0 0) ((num 4) (obj (ctor_info "List.cons" 1 2 0 0) ((num 3) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())) ())) ())))
