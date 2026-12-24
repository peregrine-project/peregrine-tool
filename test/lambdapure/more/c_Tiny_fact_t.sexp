(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.fact_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.fact" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (cases 2 ((alt (ctor_info "Bool.true" 1 0 0 0) (let 3 tagged (lit_nat 1) (ret 3))) (alt (ctor_info "Bool.false" 0 0 0 0) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.sub" ((var 0) (var 4))) (let 6 tobj (fap "Nat.add" ((var 5) (var 4))) (let 7 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.fact" ((var 5))) (let 8 tobj (fap "Nat.mul" ((var 6) (var 7))) (ret 8))))))))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.fact_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.fact_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.fact_t._closed_0" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.fact" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.decEq" 2)
  (extern "Nat.mul" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 24)))
