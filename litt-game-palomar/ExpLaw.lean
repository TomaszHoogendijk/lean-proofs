module

public import LittPilot
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Litt

noncomputable section

def partition (x : ℝ) := Real.exp x + Real.exp 1 + 1

private theorem partition_pos (x : ℝ) : 0 < partition x :=
  add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) one_pos

/-- A one-parameter family of positive three-letter laws. -/
def tri (x : ℝ) (a : Fin 3) : ℝ :=
  (if a = 0 then Real.exp x else if a = 1 then Real.exp 1 else 1) / partition x

theorem tri_law (x : ℝ) : IsLaw (tri x) := by
  constructor
  · intro a
    apply div_pos _ (partition_pos x)
    split
    · exact Real.exp_pos _
    · split
      · exact Real.exp_pos _
      · exact one_pos
  · rw [Fin.sum_univ_three]
    change Real.exp x / partition x + Real.exp 1 / partition x + 1 / partition x = (1 : ℝ)
    rw [← add_div, ← add_div]
    exact div_self (partition_pos x).ne'

theorem tri_cont (a : Fin 3) : Continuous (fun x => tri x a) := by
  have hc : Continuous partition := (Real.continuous_exp.add continuous_const).add continuous_const
  apply Continuous.div _ hc (fun x => (partition_pos x).ne')
  by_cases h : a = 0
  · subst a
    exact Real.continuous_exp
  · simp only [h, ite_false]
    exact continuous_const

def total (x : ℝ) (w : List (Fin 3)) := (w.count 0 : ℝ) * x + (w.count 1 : ℝ)

private theorem word_mass (x : ℝ) (w : List (Fin 3)) :
    wordProb (tri x) w = Real.exp (total x w) / (partition x)^w.length := by
  induction w with
  | nil => simp [wordProb, total]
  | cons a w ih =>
    change tri x a * wordProb (tri x) w = _
    have add : total x (a :: w) =
        (if a = 0 then x else if a = 1 then 1 else 0) + total x w := by
      fin_cases a <;> simp [total] <;> ring
    rw [tri, ih, add, Real.exp_add, List.length_cons, pow_succ', ← mul_div_mul_comm]
    fin_cases a <;> simp

/-- At equal lengths the partition factors cancel. The sign of the reciprocal
mass difference is opposite to the sign of the affine log mass ratio. -/
theorem gap_sign {A B : List (Fin 3)} {u v : ℤ} (len : A.length = B.length)
    (h0 : (A.count 0 : ℤ) - B.count 0 = u) (h1 : (A.count 1 : ℤ) - B.count 1 = v)
    (x : ℝ) :
    let d := 1 / wordProb (tri x) A - 1 / wordProb (tri x) B
    (d < 0 ↔ 0 < (u : ℝ)*x + (v : ℝ)) ∧ (0 < d ↔ (u : ℝ)*x + (v : ℝ) < 0) ∧
    (d = 0 ↔ (u : ℝ)*x + (v : ℝ) = 0) := by
  have delta : (u : ℝ)*x + (v : ℝ) = total x A - total x B := by
    rw [← h0, ← h1, total, total]
    push_cast
    ring
  have pa := prob_pos (tri_law x) A
  have pb := prob_pos (tri_law x) B
  have pk := pow_pos (partition_pos x) B.length
  dsimp only
  rw [delta]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_neg, one_div_lt_one_div pa pb, word_mass, word_mass, len,
        div_lt_div_iff_of_pos_right pk, Real.exp_lt_exp, sub_pos]
  · rw [sub_pos, one_div_lt_one_div pb pa, word_mass, word_mass, len,
        div_lt_div_iff_of_pos_right pk, Real.exp_lt_exp, sub_neg]
  · rw [sub_eq_zero, one_div, one_div, inv_inj, word_mass, word_mass, len,
        div_left_inj' pk.ne', Real.exp_eq_exp, sub_eq_zero]

theorem tri_perm {A B : List (Fin 3)} (len : A.length = B.length)
    (h0 : (A.count 0 : ℤ) - B.count 0 = 0) (h1 : (A.count 1 : ℤ) - B.count 1 = 0) :
    A.Perm B := by
  have counts (w : List (Fin 3)) : w.count 0 + w.count 1 + w.count 2 = w.length := by
    induction w with
    | nil => rfl
    | cons a w ih => fin_cases a <;> simp <;> omega
  have cA := counts A
  have cB := counts B
  apply List.perm_iff_count.mpr
  intro i
  fin_cases i
  · change A.count 0 = B.count 0
    omega
  · change A.count 1 = B.count 1
    omega
  · change A.count 2 = B.count 2
    omega

end
end Litt
