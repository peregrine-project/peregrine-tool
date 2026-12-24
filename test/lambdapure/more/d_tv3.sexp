(impure_program
 "LcnfProof.Test.Mono.tv3"
 (decls
  (decl "LcnfProof.Test.Mono.mkW" ((0 tobj)) tobj (let 1 tagged (lit_nat 100) (let 2 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 0) (ret 3))) (alt (ctor_info "Bool.true" 1 0 0 0) (ret 0)))))))
  (decl "LcnfProof.Test.Mono.tv3" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv3._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.W.n" ((0 tobj)) tobj (ret 0))
  (decl "LcnfProof.Test.Mono.tv3._closed_0" () tobj (let 0 tagged (lit_nat 42) (let 1 tobj (fap "LcnfProof.Test.Mono.mkW" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decLt" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 42)))
