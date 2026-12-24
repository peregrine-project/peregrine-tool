(impure_program
 "LcnfProof.Test.Impure.x06"
 (decls
  (decl "LcnfProof.Test.Impure.area" ((0 tobj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.Shape.rect" 1 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (let 3 tobj (fap "Nat.mul" ((var 1) (var 2))) (ret 3))))) (alt (ctor_info "LcnfProof.Test.Impure.Shape.circle" 0 1 0 0) (let 4 tobj (oproj 0 0) (let 5 tagged (lit_nat 3) (let 6 tobj (fap "Nat.mul" ((var 5) (var 4))) (let 7 tobj (fap "Nat.mul" ((var 6) (var 4))) (ret 7)))))) (default (let 8 tagged (lit_nat 0) (ret 8))))))
  (decl "LcnfProof.Test.Impure.x06" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_10" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.x06._closed_0" () tobj (let 0 tagged (lit_nat 2) (let 1 obj (ctor (ctor_info "LcnfProof.Test.Impure.Shape.circle" 0 1 0 0) ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x06._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.area" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x06._closed_10" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_9" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.x06._closed_1" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x06._closed_2" () tobj (let 0 tagged (lit_nat 4) (let 1 tagged (lit_nat 3) (let 2 obj (ctor (ctor_info "LcnfProof.Test.Impure.Shape.rect" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x06._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_2" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.area" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x06._closed_4" () tobj (let 0 tagged (lit_nat 3) (let 1 tagged (lit_nat 2) (let 2 tagged (lit_nat 1) (let 3 obj (ctor (ctor_info "LcnfProof.Test.Impure.Shape.tri" 2 3 0 0) ((var 2) (var 1) (var 0))) (ret 3))))))
  (decl "LcnfProof.Test.Impure.x06._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_4" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.area" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x06._closed_6" () tobj (let 0 tagged (ctor (ctor_info "LcnfProof.Test.Impure.Shape.dot" 3 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.Impure.area" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x06._closed_7" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.Impure.x06._closed_6" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x06._closed_8" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_7" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.x06._closed_5" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Impure.x06._closed_9" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x06._closed_8" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.x06._closed_3" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Nat.mul" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "LcnfProof.Test.Impure.Shape" 0 tobj ((constructor "LcnfProof.Test.Impure.Shape.circle" 0 0 1 (ctor_info "LcnfProof.Test.Impure.Shape.circle" 0 1 0 0) ((object 0 tobj))) (constructor "LcnfProof.Test.Impure.Shape.rect" 1 0 2 (ctor_info "LcnfProof.Test.Impure.Shape.rect" 1 2 0 0) ((object 0 tobj) (object 1 tobj))) (constructor "LcnfProof.Test.Impure.Shape.tri" 2 0 3 (ctor_info "LcnfProof.Test.Impure.Shape.tri" 2 3 0 0) ((object 0 tobj) (object 1 tobj) (object 2 tobj))) (constructor "LcnfProof.Test.Impure.Shape.dot" 3 0 0 (ctor_info "LcnfProof.Test.Impure.Shape.dot" 3 0 0 0) ()))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 12) (obj (ctor_info "List.cons" 1 2 0 0) ((num 12) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())) ())))
