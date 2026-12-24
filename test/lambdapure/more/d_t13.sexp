(impure_program
 "LcnfProof.Test.t13"
 (decls
  (decl "LcnfProof.Test.classify" ((0 tobj)) tobj (let 1 tagged (lit_nat 3) (let 2 tobj (fap "Nat.mod" ((var 0) (var 1))) (let 3 tagged (lit_nat 0) (let 4 (enum "Bool" u8) (fap "Nat.decEq" ((var 2) (var 3))) (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 5 tagged (lit_nat 1) (let 6 (enum "Bool" u8) (fap "Nat.decEq" ((var 2) (var 5))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 7 tagged (lit_nat 30) (let 8 tobj (fap "Nat.add" ((var 7) (var 0))) (ret 8)))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 9 tagged (lit_nat 20) (let 10 tobj (fap "Nat.add" ((var 9) (var 0))) (ret 10))))))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 11 tagged (lit_nat 10) (let 12 tobj (fap "Nat.add" ((var 11) (var 0))) (ret 12)))))))))))
  (decl "LcnfProof.Test.t13" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_6" ()) (ret 0)))
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.t13._closed_0" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tagged (lit_nat 5) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_0" ()) (let 1 tagged (lit_nat 4) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_1" ()) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_2" ()) (let 1 tagged (lit_nat 2) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_4" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_3" ()) (let 1 tagged (lit_nat 1) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.t13._closed_4" ()) (let 1 tagged (lit_nat 0) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t13._closed_6" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.t13._closed_5" ()) (let 2 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t13.spec_0" ((var 1) (var 0))) (ret 2)))))
  (decl "List.mapTR.loop._at_.LcnfProof.Test.t13.spec_0" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (let 2 tobj (fap "List.reverse._redArg" ((var 1))) (ret 2))) (alt (ctor_info "List.cons" 1 2 0 0) (let 3 tobj (oproj 0 0) (let 4 tobj (oproj 1 0) (let 5 tobj (fap "LcnfProof.Test.classify" ((var 3))) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 1))) (let 7 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.t13.spec_0" ((var 4) (var 6))) (ret 7)))))))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.mod" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 10) (obj (ctor_info "List.cons" 1 2 0 0) ((num 21) (obj (ctor_info "List.cons" 1 2 0 0) ((num 32) (obj (ctor_info "List.cons" 1 2 0 0) ((num 13) (obj (ctor_info "List.cons" 1 2 0 0) ((num 24) (obj (ctor_info "List.cons" 1 2 0 0) ((num 35) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())) ())) ())))
