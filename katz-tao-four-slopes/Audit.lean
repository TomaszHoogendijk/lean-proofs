import KatzTaoFourSlopes

/-! Audit: the final statements and the axioms they use. -/

-- The three images of a graph `E`, and constant 3c:
#print KT.graphDiff
#print KT.graphSum
#print KT.graphSum2
#print KT.IsAdmissible3c
#print KT.C_3c

-- The main results:
#check @KT.main_statement
#check @KT.entropy_391

#print axioms KT.main_statement
#print axioms KT.entropy_391
#print axioms KT.card_bound_391
#print axioms KT.max_bound_391
#print axioms KT.one_le_C_3c
#print axioms KT.C_3c_le_391
#print axioms KT.C_3c_lt_seven_fourths
