(impure_program
 "LcnfProof.Test.t36"
 (decls
  (decl "LcnfProof.Test.cmps" ((0 tobj) (1 tobj)) tobj (let 2 (enum "Bool" u8) (fap "Nat.ble" ((var 0) (var 1))) (let 3 (enum "Bool" u8) (fap "Nat.blt" ((var 0) (var 1))) (let 4 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (let 5 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (let 6 (enum "Bool" u8) (fap "Nat.decLe" ((var 0) (var 1))) (let 7 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 8 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 6) (var 7))) (let 9 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 8))) (let 10 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 4) (var 9))) (let 11 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 4) (var 10))) (let 12 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 3) (var 11))) (let 13 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 12))) (ret 13))))))))))))))
  (decl "LcnfProof.Test.t36" () tobj (let 0 tobj (fap "LcnfProof.Test.t36._closed_4" ()) (ret 0)))
  (decl "List.appendTR._redArg" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "List.reverse._redArg" ((var 0))) (let 3 tobj (fap "List.reverseAux._redArg" ((var 2) (var 1))) (ret 3))))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.t36._closed_0" () tobj (let 0 tagged (lit_nat 5) (let 1 tagged (lit_nat 3) (let 2 tobj (fap "LcnfProof.Test.cmps" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t36._closed_1" () tobj (let 0 tagged (lit_nat 5) (let 1 tagged (lit_nat 5) (let 2 tobj (fap "LcnfProof.Test.cmps" ((var 1) (var 1))) (ret 2)))))
  (decl "LcnfProof.Test.t36._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t36._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.t36._closed_0" ()) (let 2 tobj (fap "List.appendTR._redArg" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t36._closed_3" () tobj (let 0 tagged (lit_nat 2) (let 1 tagged (lit_nat 7) (let 2 tobj (fap "LcnfProof.Test.cmps" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t36._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t36._closed_3" ()) (let 1 tobj (fap "LcnfProof.Test.t36._closed_2" ()) (let 2 tobj (fap "List.appendTR._redArg" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.ble" 2)
  (extern "Nat.blt" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.decLe" 2)
  (extern "Nat.decLt" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())) ())))
