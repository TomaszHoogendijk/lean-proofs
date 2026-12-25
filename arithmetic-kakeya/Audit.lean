import ArithmeticKakeya

/-! Audit: the statements, the theorems and the axioms they use. -/

-- The statements, word for word as in `Statement.lean`:
#print AK.RealStatement
#print AK.IntegerStatement

-- The theorems:
#check (AK.real_theorem : AK.RealStatement)
#check (AK.integer_theorem : AK.IntegerStatement)

-- The same bounds with the slopes and directions named, and the entropy form:
#print AK.slopes
#print AK.directions
#check @AK.real_bound
#check @AK.integer_bound
#check @AK.entropy_bound
#check @AK.kakeya_cert_exact

#print axioms AK.real_theorem
#print axioms AK.integer_theorem
#print axioms AK.entropy_bound
#print axioms AK.kakeya_cert_exact
