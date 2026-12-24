(impure_program
 "LcnfProof.Bench.iflazy_t"
 (decls
  (decl "LcnfProof.Bench.iflazy_t" () tobj (let 0 tobj (fap "LcnfProof.Bench.iflazy_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Bench.Top.iflazy" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 3 tagged (lit_nat 1) (let 4 tobj (fap "Nat.sub" ((var 0) (var 3))) (let 5 tobj (fap "LcnfProof.Bench.Top.iflazy" ((var 4))) (ret 5))))) (alt (ctor_info "Bool.true" 1 0 0 0) (let 6 tagged (lit_nat 42) (ret 6))))))))
  (decl "LcnfProof.Bench.iflazy_t._closed_0" () tobj (let 0 tagged (lit_nat 20) (let 1 tobj (fap "LcnfProof.Bench.Top.iflazy" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 42)))
