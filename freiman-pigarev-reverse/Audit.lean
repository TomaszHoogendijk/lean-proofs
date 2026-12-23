import FreimanPigarevReverse

/-! Audit: the final statements and the axioms they use. -/

-- The statements, word for word as in `RStatement.lean`:
#print FP.ReverseStatement
#print FP.Reverse2Statement
#print FP.IsAdmissible3eRev
#print FP.C_3e_rev

-- The theorems and the bounds on the companion constant of 3e:
#check (FP.reverse_theorem : FP.ReverseStatement)
#check (FP.C_3e_rev_bounds :
  1 ≤ FP.C_3e_rev ∧ FP.C_3e_rev ≤ 4 / 3 - 106 / 66495 ∧ FP.C_3e_rev < 4 / 3)
#check (FP.rev2_theorem : FP.Reverse2Statement)
#check (FP.C_3e_rev_bounds2 :
  1 ≤ FP.C_3e_rev ∧ FP.C_3e_rev ≤ 4 / 3 - 2 / 1377 ∧ FP.C_3e_rev < 4 / 3)

#print axioms FP.reverse_theorem
#print axioms FP.C_3e_rev_bounds
#print axioms FP.rev2_theorem
#print axioms FP.C_3e_rev_bounds2
