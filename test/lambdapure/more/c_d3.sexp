(impure_program
 "LcnfProof.Test.Defects.d3"
 (decls
  (decl "LcnfProof.Test.Defects.d3" () tobj (let 0 tobj (fap "LcnfProof.Test.Defects.d3._closed_1" ()) (ret 0)))
  (decl "LcnfProof.Test.Defects.getBang" ((0 obj) (1 tobj)) tobj (let 2 tagged (lit_nat 0) (let 3 tobj (fap "Array.get!Internal" (erased (var 2) (var 0) (var 1))) (ret 3))))
  (decl "LcnfProof.Test.Defects.d3._closed_0" () obj (let 0 tagged (lit_nat 3) (let 1 tagged (lit_nat 2) (let 2 tagged (lit_nat 1) (let 3 tagged (lit_nat 3) (let 4 obj (fap "Array.mkEmpty" (erased (var 3))) (let 5 obj (fap "Array.push" (erased (var 4) (var 2))) (let 6 obj (fap "Array.push" (erased (var 5) (var 1))) (let 7 obj (fap "Array.push" (erased (var 6) (var 3))) (ret 7))))))))))
  (decl "LcnfProof.Test.Defects.d3._closed_1" () tobj (let 0 tagged (lit_nat 7) (let 1 obj (fap "LcnfProof.Test.Defects.d3._closed_0" ()) (let 2 tobj (fap "LcnfProof.Test.Defects.getBang" ((var 1) (var 0))) (ret 2))))))
 (externs
  (extern "Array.get!Internal" 4)
  (extern "Array.mkEmpty" 2)
  (extern "Array.push" 3))
 (inductives)
 (expected (num 0)))
