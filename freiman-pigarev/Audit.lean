import FreimanPigarev

/-! Audit: the final statements and the axioms they use. -/

-- The statement, word for word as in `Statement.lean`:
#print FP.MainStatement
#print FP.IsAdmissible3e
#print FP.C_3e

-- The theorem and the bounds on constant 3e:
#check (FP.main_theorem : FP.MainStatement)
#check (FP.C_3e_bounds : 1 ≤ FP.C_3e ∧ FP.C_3e ≤ 4 / 3 - 1 / 912 ∧ FP.C_3e < 4 / 3)

#print axioms FP.main_theorem
#print axioms FP.C_3e_bounds
