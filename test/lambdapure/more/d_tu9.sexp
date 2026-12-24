(impure_program
 "LcnfProof.Test.Mono.tu9"
 (decls
  (decl "LcnfProof.Test.Mono.optU" ((0 tobj)) u8 (jp 1 ((2 u8)) (let 3 u8 (lit_u8 1) (let 4 u8 (fap "UInt8.add" ((var 2) (var 3))) (ret 4))) (cases 0 ((alt (ctor_info "Option.none" 0 0 0 0) (let 5 u8 (lit_u8 3) (jmp 1 ((var 5))))) (alt (ctor_info "Option.some" 1 1 0 0) (let 6 tobj (oproj 0 0) (jmp 1 ((var 6)))))))))
  (decl "LcnfProof.Test.Mono.tu9" () u8 (let 0 u8 (fap "LcnfProof.Test.Mono.tu9._closed_3" ()) (ret 0)))
  (decl "LcnfProof.Test.Mono.tu9._closed_0" () tobj (let 0 u8 (lit_u8 255) (let 1 obj (ctor (ctor_info "Option.some" 1 1 0 0) ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu9._closed_1" () u8 (let 0 tobj (fap "LcnfProof.Test.Mono.tu9._closed_0" ()) (let 1 u8 (fap "LcnfProof.Test.Mono.optU" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu9._closed_2" () u8 (let 0 tagged (ctor (ctor_info "Option.none" 0 0 0 0) ()) (let 1 u8 (fap "LcnfProof.Test.Mono.optU" ((var 0))) (ret 1))))
  (decl "LcnfProof.Test.Mono.tu9._closed_3" () u8 (let 0 u8 (fap "LcnfProof.Test.Mono.tu9._closed_2" ()) (let 1 u8 (fap "LcnfProof.Test.Mono.tu9._closed_1" ()) (let 2 u8 (fap "UInt8.add" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "UInt8.add" 2))
 (inductives
  (inductive "Option" 1 tobj ((constructor "Option.none" 0 1 0 (ctor_info "Option.none" 0 0 0 0) ()) (constructor "Option.some" 1 1 1 (ctor_info "Option.some" 1 1 0 0) ((object 0 tobj))))))
 (expected (num 4)))
