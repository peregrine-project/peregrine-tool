(impure_program
 "LcnfProof.Test.Impure.x08"
 (decls
  (decl "List.reverse._redArg" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.reverseAux._redArg" ((var 0) (var 1))) (ret 2))))
  (decl "List.reverseAux._redArg" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 1)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 2) (var 1))) (let 5 tobj (fap "List.reverseAux._redArg" ((var 3) (var 4))) (ret 5)))))))))
  (decl "LcnfProof.Test.Impure.applyAll" ((0 tobj) (1 tobj)) tobj (let 2 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 3 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.Impure.applyAll.spec_0" ((var 1) (var 0) (var 2))) (ret 3))))
  (decl "LcnfProof.Test.Impure.x08" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x08._closed_8" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x08._closed_0" () obj (let 0 obj (pap "LcnfProof.Test.Impure.x08._lam_2" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x08._closed_1" () obj (let 0 obj (pap "LcnfProof.Test.Impure.x08._lam_3" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x08._closed_2" () obj (let 0 tagged (lit_nat 1) (let 1 obj (pap "Nat.add" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x08._closed_3" () obj (let 0 tagged (lit_nat 3) (let 1 obj (pap "Nat.mul" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x08._closed_4" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 obj (fap "LcnfProof.Test.Impure.x08._closed_1" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x08._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x08._closed_4" ()) (let 1 obj (fap "LcnfProof.Test.Impure.x08._closed_0" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x08._closed_6" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x08._closed_5" ()) (let 1 obj (fap "LcnfProof.Test.Impure.x08._closed_3" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x08._closed_7" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x08._closed_6" ()) (let 1 obj (fap "LcnfProof.Test.Impure.x08._closed_2" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x08._closed_8" () tobj (let 0 tagged (lit_nat 10) (let 1 tobj (fap "LcnfProof.Test.Impure.x08._closed_7" ()) (let 2 tobj (fap "LcnfProof.Test.Impure.applyAll" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x08._lam_2" ((0 tobj)) tobj (let 1 tagged (lit_nat 2) (let 2 tobj (fap "Nat.sub" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Impure.x08._lam_3" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (ret 2))))
  (decl "List.mapTR.loop._at_.LcnfProof.Test.Impure.applyAll.spec_0" ((0 tobj) (1 tobj) (2 tobj)) tobj (cases 1 ((alt (ctor_info "List.nil" 0 0 0 0) (let 3 tobj (fap "List.reverse._redArg" ((var 2))) (ret 3))) (alt (ctor_info "List.cons" 1 2 0 0) (let 4 tobj (oproj 0 1) (let 5 tobj (oproj 1 1) (let 6 tobj (ap 4 ((var 0))) (let 7 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 6) (var 2))) (let 8 tobj (fap "List.mapTR.loop._at_.LcnfProof.Test.Impure.applyAll.spec_0" ((var 0) (var 5) (var 7))) (ret 8)))))))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.mul" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 11) (obj (ctor_info "List.cons" 1 2 0 0) ((num 30) (obj (ctor_info "List.cons" 1 2 0 0) ((num 8) (obj (ctor_info "List.cons" 1 2 0 0) ((num 11) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())))
