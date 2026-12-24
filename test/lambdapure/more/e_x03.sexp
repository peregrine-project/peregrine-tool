(impure_program
 "LcnfProof.Test.Impure.x03"
 (decls
  (decl "LcnfProof.Test.Impure.mkSU" ((0 tobj)) obj (let 1 usize (fap "USize.ofNat" ((var 0))) (let 2 usize (lit_usize 3) (let 3 usize (fap "USize.mul" ((var 1) (var 2))) (let 4 tagged (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 0) (var 4))) (let 6 obj (ctor (ctor_info "LcnfProof.Test.Impure.SU.mk" 0 1 1 0) ((var 5))) (uset 6 1 3 (ret 6)))))))))
  (decl "LcnfProof.Test.Impure.useSU" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SU.mk" 0 1 1 0) (let 1 usize (uproj 1 0) (let 2 tobj (oproj 0 0) (let 3 tobj (fap "USize.toNat" ((var 1))) (let 4 tobj (fap "Nat.add" ((var 3) (var 2))) (ret 4)))))))))
  (decl "LcnfProof.Test.Impure.x03" () tobj (let 0 tobj (fap "LcnfProof.Test.Impure.x03._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Impure.SU.n" ((0 obj)) tobj (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SU.mk" 0 1 1 0) (let 1 usize (uproj 1 0) (let 2 tobj (oproj 0 0) (ret 2)))))))
  (decl "LcnfProof.Test.Impure.SU.u" ((0 obj)) usize (cases 0 ((alt (ctor_info "LcnfProof.Test.Impure.SU.mk" 0 1 1 0) (let 1 usize (uproj 1 0) (let 2 tobj (oproj 0 0) (ret 1)))))))
  (decl "LcnfProof.Test.Impure.x03._closed_0" () obj (let 0 tagged (lit_nat 14) (let 1 obj (fap "LcnfProof.Test.Impure.mkSU" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Impure.x03._closed_1" () tobj (let 0 obj (fap "LcnfProof.Test.Impure.x03._closed_0" ()) (let 1 tobj (fap "LcnfProof.Test.Impure.useSU" ((var 0))) (ret 1)))))
 (externs
  (extern "Nat.add" 2)
  (extern "USize.mul" 2)
  (extern "USize.ofNat" 1)
  (extern "USize.toNat" 1))
 (inductives
  (inductive "LcnfProof.Test.Impure.SU" 0 obj ((constructor "LcnfProof.Test.Impure.SU.mk" 0 0 2 (ctor_info "LcnfProof.Test.Impure.SU.mk" 0 1 1 0) ((usize 1) (object 0 tobj))))))
 (expected (num 57)))
