(impure_program
 "LcnfProof.Test.Builtins.b03"
 (decls
  (decl "LcnfProof.Test.Builtins.b03" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_8" ()) (ret 0)))
  (decl "LcnfProof.Test.Builtins.intAbs" ((0 tobj)) tobj (let 1 tobj (fap "Int.natAbs" ((var 0))) (ret 1)))
  (decl "LcnfProof.Test.Builtins.b03._closed_0" () tobj (let 0 tagged (lit_nat 7) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_0" ()) (let 1 tobj (fap "Int.neg" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_2" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_1" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.intAbs" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.intAbs" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_4" () tobj (let 0 tagged (lit_nat 0) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_5" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_4" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.intAbs" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Builtins.b03._closed_6" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b03._closed_5" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b03._closed_7" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_6" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b03._closed_3" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Builtins.b03._closed_8" () tobj (let 0 tobj (fap "LcnfProof.Test.Builtins.b03._closed_7" ()) (let 1 tobj (fap "LcnfProof.Test.Builtins.b03._closed_2" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Int.natAbs" 1)
  (extern "Int.neg" 1)
  (extern "Int.ofNat" 1))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 7) (obj (ctor_info "List.cons" 1 2 0 0) ((num 7) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())) ())))
