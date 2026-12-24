(impure_program
 "LcnfProof.Corpus.PortProbe.Tiny.width_t"
 (decls
  (decl "LcnfProof.Corpus.PortProbe.Tiny.width" ((0 tobj)) tobj (let 1 tagged (lit_nat 3) (let 2 tobj (fap "Nat.add" ((var 0) (var 1))) (let 3 obj (ctor (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 2 0 0) ((var 0) (var 2))) (let 4 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.Interval.width" ((var 3))) (ret 4))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.width_t" () tobj (let 0 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.width_t._closed_0" ()) (ret 0)))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.Interval.hi" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 2)))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.Interval.lo" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (ret 1)))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.Interval.width" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 2 0 0) (let 1 tobj (oproj 0 0) (let 2 tobj (oproj 1 0) (let 3 tobj (fap "Nat.sub" ((var 2) (var 1))) (ret 3))))))))
  (decl "LcnfProof.Corpus.PortProbe.Tiny.width_t._closed_0" () tobj (let 0 tagged (lit_nat 2) (let 1 tobj (fap "LcnfProof.Corpus.PortProbe.Tiny.width" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "Nat.sub" 2))
 (inductives
  (inductive "LcnfProof.Corpus.PortProbe.Tiny.Interval" 0 obj ((constructor "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 0 3 (ctor_info "LcnfProof.Corpus.PortProbe.Tiny.Interval.mk" 0 2 0 0) ((object 0 tobj) (object 1 tobj) erased)))))
 (expected (num 3)))
