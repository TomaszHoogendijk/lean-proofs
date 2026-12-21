module

public import Score
public import Rational
public import ExpLaw

@[expose] public section

namespace Litt

/-- A final zero-difference extension yields two anagrams. Their longest
proper border recovers the old nonzero gap as a self-overlap mismatch. -/
theorem close_pair {x : ℝ} {A B : List (Fin 3)} (h : PairOK A B)
    (s : ∀ k, borderAt A k ↔ borderAt B k) (ng : gap (tri x) A B ≠ 0)
    (T : Finset ℕ) (cond : ∀ t ∈ T, 0<t ∧ t≤A.length ∧
      full (tri x) A B t * full (tri x) A B (t+1) < 0) :
    ∃ (l : ℕ) (X Y : List (Fin 3)), 3 ≤ l ∧ X.Perm Y ∧ Wins (tri x) X Y l T.card := by
  obtain ⟨X,Y,H,long,wx,wy,px,py,bx,by',u,v⟩ := extend h 0 0
  have min := h.min
  have perm := tri_perm H.len u v
  have mass : wordProb (tri x) X = wordProb (tri x) Y := by
    have d := (gap_sign H.len u v x).2.2.mpr (by simp)
    simpa only [sub_eq_zero, one_div, inv_inj] using d
  have same (k : ℕ) : borderAt X k ↔ borderAt Y k := by
    rw [bx, by', h.len, s]
  let j := X.length - A.length
  have ja : 1 ≤ j := by unfold j; omega
  have jb : j < X.length := by unfold j; omega
  have cut : X.length - j = A.length := by unfold j; omega
  have ix : j ∈ shifts X := by
    rw [shift_border X jb.le, cut, bx]
    exact Or.inl rfl
  have iy : j ∈ shifts Y := (same_shifts H.len same) ▸ ix
  have ov : selfOverlap (tri x) X j ≠ selfOverlap (tri x) Y j := by
    intro he
    rw [overlap_prob (tri_law x) X ix, overlap_prob (tri_law x) Y iy,
        ← H.len, cut, ← List.prefix_iff_eq_take.mp px, h.len, ← List.prefix_iff_eq_take.mp py,
        mass, div_eq_mul_inv, div_eq_mul_inv] at he
    have inv := mul_left_cancel₀ (prob_pos (tri_law x) Y).ne' he
    exact ng (by rw [gap, one_div, one_div, inv, sub_self])
  have ne : X ≠ Y := fun he => ov (by rw [he])
  refine ⟨X.length, X, Y, by omega, perm, tri_law x, rfl, H.len.symm, ne, mass,
    ⟨j, ja, jb, ov⟩, score_count (tri_law x) H wx wy same mass T ?_⟩
  intro t ht
  obtain ⟨pos, le, fl⟩ := cond t ht
  rw [score_extend _ h long px py bx, score_extend _ h long px py bx]
  exact ⟨pos, by omega, fl⟩

end Litt
