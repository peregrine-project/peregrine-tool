(impure_program
 "LcnfProof.Test.Builtins.b02"
 (decls
  (decl "List.appendTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "List.reverse._redArg" ((var 0))) (let 3 tobj (fap "List.reverseAux._redArg" ((var 2) (var 1))) (ret 3))))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.Builtins.b02" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_10" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.intCmps" ((0 tobj) (1 tobj)) tobj (let 2 (enum "Bool" u8) (fap "Int.decEq" ((var 0) (var 1))) (let 3 (enum "Bool" u8) (fap "Int.decLt" ((var 0) (var 1))) (let 4 (enum "Bool" u8) (fap "Int.decLe" ((var 0) (var 1))) (let 5 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 4) (var 5))) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 3) (var 6))) (let 8 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 7))) (ret 8)))))))))
  (decl "LcnfProof.Test.Builtins.b02._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_0" ()) (let 1 tobj (fap "Int.neg" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_10" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_9" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b02._closed_5" ()) (let 2 tobj (fap "List.appendTR._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b02._closed_2" () tobj (let 0 tagged (lit_nat 2) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_2" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b02._closed_1" ()) (let 2 tobj (fap "LcnfProof.Test.Builtins.intCmps" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b02._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_2" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b02._closed_2" ()) (let 2 tobj (fap "LcnfProof.Test.Builtins.intCmps" ((var 1) (var 1))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b02._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_4" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b02._closed_3" ()) (let 2 tobj (fap "List.appendTR._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b02._closed_6" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_7" () tobj (let 0 tagged (lit_nat 1) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_8" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_7" ()) (let 1 tobj (fap "Int.neg" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b02._closed_9" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b02._closed_8" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b02._closed_6" ()) (let 2 tobj (fap "LcnfProof.Test.Builtins.intCmps" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Int.decEq" 2)
  (extern "Int.decLe" 2)
  (extern "Int.decLt" 2)
  (extern "Int.neg" 1)
  (extern "Int.ofNat" 1))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())) ())) ())) ())) ())))
