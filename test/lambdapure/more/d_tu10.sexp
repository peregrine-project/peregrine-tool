(impure_program
 "LcnfProof.Test.Mono.tu10"
 (decls
  (decl "LcnfProof.Test.Mono.isEvenU" ((0 u64)) u8 (let 1 u64 (lit_u64 2) (let 2 u64 (fap "UInt64.mod" ((var 0) (var 1))) (let 3 u64 (lit_u64 0) (let 4 (enum "Bool" u8) (fap "UInt64.decEq" ((var 2) (var 3))) (ret 4))))))
  (decl "LcnfProof.Test.Mono.tu10" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tu10._closed_3" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tu10._closed_0" () u8 (let 0 u64 (lit_u64 4) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.isEvenU" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu10._closed_1" () u8 (let 0 u64 (lit_u64 7) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.isEvenU" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu10._closed_2" () tobj (let 0 tagged (ctor (ctor_info "List.nil" 0 0 0 0) ()) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.tu10._closed_1" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2)))))
  (decl "LcnfProof.Test.Mono.tu10._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tu10._closed_2" ()) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.tu10._closed_0" ()) (let 2 obj (ctor (ctor_info "List.cons" 1 2 0 0) ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "UInt64.decEq" 2)
  (extern "UInt64.mod" 2))
 (inductives
  (inductive "List" 1 tobj ((constructor "List.nil" 0 1 0 (ctor_info "List.nil" 0 0 0 0) ()) (constructor "List.cons" 1 1 2 (ctor_info "List.cons" 1 2 0 0) ((object 0 tobj) (object 1 tobj))))))
 (expected (obj (ctor_info "List.cons" 1 2 0 0) ((num 1) (obj (ctor_info "List.cons" 1 2 0 0) ((num 0) (obj (ctor_info "List.nil" 0 0 0 0) () ())) ())) ())))
