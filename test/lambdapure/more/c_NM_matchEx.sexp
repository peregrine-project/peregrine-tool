(impure_program
 "LcnfProof.Corpus.NearMiss.NM.matchEx"
 (decls
  (decl "LcnfProof.Corpus.NearMiss.NM.isZeroNat" ((0 tobj)) u8 (let 1 tagged (lit_nat 0) (let 2 (enum "Bool" u8) (fap "Nat.decEq" ((var 0) (var 1))) (ret 2))))
  (decl "LcnfProof.Corpus.NearMiss.NM.matchEx" () u8 (let 0 (enum "Bool" u8) (fap "LcnfProof.Corpus.NearMiss.NM.matchEx._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.NearMiss.NM.matchEx._closed_0" () u8 (let 0 tagged (lit_nat 1) (let 1 (enum "Bool" u8) (fap "LcnfProof.Corpus.NearMiss.NM.isZeroNat" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.decEq" 2))
 (inductives)
 (expected (num 0)))
