(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.usePred_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.predOfPos" ((0 tobj) (1 erased)) tobj (let 2 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.predOfPos._redArg" ((var 0))) (ret 2)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.usePred" ((0 tobj)) tobj (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decLt" ((var 1) (var 0))) (cases 2 ((alt (ctor_info "Bool.false" 0 0 0 0) (ret 1)) (alt (ctor_info "Bool.true" 1 0 0 0) (let 3 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.predOfPos._redArg" ((var 0))) (ret 3))))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.usePred_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.usePred_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.predOfPos._redArg" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.sub" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.usePred_t._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.usePred" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decLt" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "Bool" 0 u8 ((constructor "Bool.false" 0 0 0 (ctor_info "Bool.false" 0 0 0 0) ()) (constructor "Bool.true" 1 0 0 (ctor_info "Bool.true" 1 0 0 0) ()))))
 (expected (num 2)))
