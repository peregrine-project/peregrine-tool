(impure_program
 "LcnfProof.Test.t34"
 (decls
  (decl "List.range" ((0 tobj)) tobj (let 1 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 2 tobj (fap "List.range.loop" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.t34" () tobj (let 0 tobj (fap "LcnfProof.Test.t34._closed_2" ()) (ret 0)))
  (decl "List.range.loop" ((0 tobj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 2))) (cases 3 ((alt (ctor_info "Bool.true" 1 0 0 0) (ret 1)) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 5) (var 1))) (let 7 tobj (fap "List.range.loop" ((var 5) (var 6))) (ret 7)))))))))))
  (decl "LcnfProof.Test.Tree.insert" ((0 tobj) (1 tobj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Tree.leaf" 0 0 0 0) (let 2 obj (ctor (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) ((var 0) (var 1) (var 0))) (ret 2))) (alt (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) (let 3 tobj (oproj 0 0) (let 4 tobj (oproj 1 0) (let 5 tobj (oproj 2 0) (let 6 (enum "Bool" u8) (fap "Nat.decLt" ((var 1) (var 4))) (cases 6 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 7 tobj (fap "LcnfProof.Test.Tree.insert" ((var 5) (var 1))) (let 8 obj (ctor (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) ((var 3) (var 4) (var 7))) (ret 8)))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 9 tobj (fap "LcnfProof.Test.Tree.insert" ((var 3) (var 1))) (let 10 obj (ctor (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) ((var 9) (var 4) (var 5))) (ret 10))))))))))))))
  (decl "LcnfProof.Test.Tree.size" ((0 tobj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Tree.leaf" 0 0 0 0) (let 1 tagged (lit_nat 0) (ret 1))) (alt (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) (let 2 tobj (oproj 0 0) (let 3 tobj (oproj 1 0) (let 4 tobj (oproj 2 0) (let 5 tobj (fap "LcnfProof.Test.Tree.size" ((var 2))) (let 6 tagged (lit_nat 1) (let 7 tobj (fap "Nat.add" ((var 5) (var 6))) (let 8 tobj (fap "LcnfProof.Test.Tree.size" ((var 4))) (let 9 tobj (fap "Nat.add" ((var 7) (var 8))) (ret 9)))))))))))))
  (decl "LcnfProof.Test.t34._closed_0" () tobj (let 0 tagged (lit_nat 20) (let 1 tobj (fap "List.range" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.t34._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.t34._closed_0" ()) (let 1 tagged (ctor (ctor_info "LcnfProof.Test.Tree.leaf" 0 0 0 0) ()) (let 2 tobj (fap "List.foldl._at_.LcnfProof.Test.t32.spec_0" ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.t34._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.t34._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.Tree.size" ((var 0))) (ret 1))))
  (decl "List.foldl._at_.LcnfProof.Test.t32.spec_0" ((0 tobj) (1 tobj)) tobj (cases 1 ((alt (ctor_info "List.nil" 0 0 0 0) (ret 0)) (alt (ctor_info "List.cons" 1 2 0 0) (let 2 tobj (oproj 0 1) (let 3 tobj (oproj 1 1) (let 4 tobj (fap "LcnfProof.Test.Tree.insert" ((var 0) (var 2))) (let 5 tobj (fap "List.foldl._at_.LcnfProof.Test.t32.spec_0" ((var 4) (var 3))) (ret 5))))))))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.decLt" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ())))
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj)))))
  (inductive "LcnfProof.Test.Tree" 0 tobj ((constructor "LcnfProof.Test.Tree.leaf" 0 0 0 (ctor_info "LcnfProof.Test.Tree.leaf" 0 0 0 0) ()) (constructor "LcnfProof.Test.Tree.node" 1 0 3 (ctor_info "LcnfProof.Test.Tree.node" 1 3 0 0) ((object 0 tobj) (object 1 tobj) (object 2 tobj))))))
 (expected (num 20)))
