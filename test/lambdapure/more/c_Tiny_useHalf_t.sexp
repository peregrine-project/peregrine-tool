(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.useHalf_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.halfEven" ((0 tobj)) tobj (let 1 tagged (lit_nat 1) (let 2 tobj (fap "Nat.shiftRight" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.useHalf" ((0 tobj)) tobj (let 1 tagged (lit_nat 2) (let 2 tobj (fap "Nat.mul" ((var 1) (var 0))) (let 3 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.halfEven" ((var 2))) (ret 3)))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.useHalf_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.useHalf_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.useHalf_t._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.useHalf" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.mul" 2)
  (extern "Nat.shiftRight" 2))
 (inductives)
 (expected (num 3)))
