(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.double_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.double" ((0 tobj)) tobj (let 1 tobj (fap "Nat.add" ((var 0) (var 0))) (ret 1)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.double_t" () tobj (let 0 tagged (lit_nat 6) (ret 0))))
 (externs
  (extern "Nat.add" 2))
 (inductives)
 (expected (num 6)))
