(impure_program
 "LcnfProof.Test.Mono.tu5"
 (decls
  (decl "LcnfProof.Test.Mono.tu5" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tu5._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.us" ((0 usize)) usize (let 1 usize (lit_usize 3) (let 2 usize (fap "USize.mul" ((var 0) (var 1))) (let 3 usize (lit_usize 1) (let 4 usize (fap "USize.sub" ((var 2) (var 3))) (ret 4))))))
  (decl "LcnfProof.Test.Mono.tu5._closed_0" () usize (let 0 usize (lit_usize 10) (let 1 usize (fap "LcnfProof.Test.Mono.us" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu5._closed_1" () tobj (let 0 usize (fap "LcnfProof.Test.Mono.tu5._closed_0" ()) (let 1 tobj (fap "USize.toNat" ((var 0))) (ret 1)))))
 (externs
  (extern "USize.mul" 2)
  (extern "USize.sub" 2)
  (extern "USize.toNat" 1))
 (inductives)
 (expected (num 29)))
