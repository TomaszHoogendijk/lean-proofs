module

public import Fixed

@[expose] public section

namespace Litt
open Filter Topology Finset
noncomputable section

/-- One distribution, chosen before the requested reversal count. -/
theorem fixed_three :
    ∃ p : Fin 3 → ℝ, IsLaw p ∧ ∀ r : ℕ, ∃ (l : ℕ) (A B : List (Fin 3)),
      3 ≤ l ∧ A.Perm B ∧ Wins p A B l r := by
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen open_good dense_good).nonempty
  refine ⟨tri x,tri_law x,?_⟩
  intro r
  obtain ⟨A,B,T,h,s,c,lo,f,ng⟩ := (Set.mem_iInter.mp hx r : x ∈ Good r)
  rw [← c]
  exact close_pair h s ng T (fun t ht => ⟨(lo t ht).1,(lo t ht).2.le,f t ht⟩)

/-- A rational law gives the logarithmic lower bound for each length at least three. -/
theorem rational_all (l : ℕ) (hl : 3 ≤ l) :
    ∃ (q : Letters (Nat.log 2 (l+1)-1) → ℚ) (A B : List (Letters (Nat.log 2 (l+1)-1))),
      Wins (fun a => (q a : ℝ)) A B l (Nat.log 2 (l+1)-2) := by
  let m := Nat.log 2 (l+1)-1
  have lo : 2 ≤ Nat.log 2 (l+1) := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have e : m+1 = Nat.log 2 (l+1) := by unfold m; omega
  have h : 2^(m+1) ≤ l+1 := e.symm ▸ Nat.pow_log_le_self 2 (by omega : l+1 ≠ 0)
  have p := rational_padded m (by omega) (l-(2^(m+1)-1))
  rw [show 2^(m+1)-1+(l-(2^(m+1)-1)) = l by omega,
      show m-1 = Nat.log 2 (l+1)-2 by omega] at p
  exact p

/-- A rational instance with at least r reversals at length 2^(r+2) minus one. -/
theorem rational_unbounded (r : ℕ) :
    ∃ (q : Letters (r+1) → ℚ) (A B : List (Letters (r+1))),
      Wins (fun a => (q a : ℝ)) A B (2^(r+2)-1) r := by
  simpa using rational_padded (r+1) (by omega) 0

end
end Litt
