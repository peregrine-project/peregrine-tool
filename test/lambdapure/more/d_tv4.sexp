(impure_program
 "LcnfProof.Test.Mono.tv4"
 (decls
  (decl "LcnfProof.Test.Mono.iarith" ((0 tobj) (1 tobj)) tobj (let 2 tobj (fap "Int.mul" ((var 0) (var 1))) (let 3 tobj (fap "LcnfProof.Test.Mono.iarith._closed_0" ()) (let 4 tobj (fap "Int.sub" ((var 2) (var 3))) (ret 4)))))
  (decl "LcnfProof.Test.Mono.tv4" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv4._closed_3" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.iarith._closed_0" () tobj (let 0 tagged (lit_nat 7) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tv4._closed_0" () tobj (let 0 tagged (lit_nat 3) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tv4._closed_1" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv4._closed_0" ()) (let 1 tobj (fap "Int.neg" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tv4._closed_2" () tobj (let 0 tagged (lit_nat 4) (let 1 tobj (fap "Int.ofNat" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tv4._closed_3" () tobj (let 0 tobj (fap "LcnfProof.Test.Mono.tv4._closed_2" ()) (let 1 tobj (fap "LcnfProof.Test.Mono.tv4._closed_1" ()) (let 2 tobj (fap "LcnfProof.Test.Mono.iarith" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Int.mul" 2)
  (extern "Int.neg" 1)
  (extern "Int.ofNat" 1)
  (extern "Int.sub" 2))
 (inductives)
 (expected (obj (ctor_info "Int.negSucc" 1 1 0 0) ((num 18)) ())))
