(impure_program
 "LcnfProof.Test.Mono.tu7"
 (decls
  (decl "LcnfProof.Test.Mono.dec" ((0 tobj)) u8 (let 1 tagged (lit_nat 5) (let 2 (enum "Bool" u8) (fap "Nat.decLt" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Test.Mono.tu7" () u8 (let 0 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.tu7._closed_0" ()) (cases 0 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 1 (enum "Bool" u8) (lit_u8 1) (ret 1))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 2 (enum "Bool" u8) (lit_u8 0) (ret 2)))))))
  (decl "LcnfProof.Test.Mono.tu7._closed_0" () u8 (let 0 tagged (lit_nat 7) (let 1 (enum "Bool" u8) (fap "LcnfProof.Test.Mono.dec" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decLt" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 1)))
