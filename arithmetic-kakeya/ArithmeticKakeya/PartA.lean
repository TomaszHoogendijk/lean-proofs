import ArithmeticKakeya.Check
import ArithmeticKakeya.Base
import ArithmeticKakeya.OutStep
import ArithmeticKakeya.ObsStep
import ArithmeticKakeya.Row0Step
import ArithmeticKakeya.Row1Step
import ArithmeticKakeya.Row2Step

/-!
# Masumoto Part A: the 53-round induction (16)

All five claims hold at every stage `n ≤ 53` with the rounded coefficients of `AK.Num.state n`.
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

/-- The five claims at stage `n` with the coefficients `s`. -/
def Claims (n : ℕ) (s : St) : Prop :=
  Out n s.a s.d ∧ Obs n s.a s.d ∧ Row0 n s.V0.f s.V0.g ∧ Row1 n s.V1.f s.V1.g ∧
    Row2 n s.V2.f s.V2.g s.V2.r

theorem claims_zero : Claims 0 init := by
  have ha : ((init.a : ℚ) : ℝ) = 5 := by norm_num [init]
  have hd : ((init.d : ℚ) : ℝ) = 1 := by norm_num [init]
  have hf : ∀ V ∈ [init.V0, init.V1, init.V2], ((V.f : ℚ) : ℝ) = 4 ∧ ((V.g : ℚ) : ℝ) = 1 ∧
      ((V.r : ℚ) : ℝ) = 0 := by
    intro V hV; simp only [init, List.mem_cons, List.mem_nil_iff, or_false] at hV
    rcases hV with h | h | h <;> subst h <;> norm_num
  obtain ⟨f0, g0, -⟩ := hf init.V0 (by simp)
  obtain ⟨f1, g1, -⟩ := hf init.V1 (by simp)
  obtain ⟨f2, g2, r2⟩ := hf init.V2 (by simp)
  unfold Claims
  rw [ha, hd, f0, g0, f1, g1, f2, g2, r2]
  exact ⟨out_zero, obs_zero, row0_zero, row1_zero, row2_zero⟩

theorem claims_step (n : ℕ) (s : St) (hc : chk s = true) (h : Claims n s) :
    Claims (n + 1) (step s) := by
  obtain ⟨-, hO, h0, h1, h2⟩ := h
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hC⟩, hE⟩, hD⟩, hB⟩, hf2⟩, hBD⟩, hd⟩, ha⟩,
    hf0⟩, hg0⟩, hf1⟩, hg1⟩, hfB⟩, hgB⟩, hrB⟩ := hc
  have q : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h => by exact_mod_cast h
  have ql : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  have rk0 : (0 : ℝ) < s.V0.f - s.V0.g - 1 := by have := q hk0; push_cast at this; exact this
  have rk1 : (0 : ℝ) < s.V1.f - s.V1.g - 1 := by have := q hk1; push_cast at this; exact this
  have rk2 : (0 : ℝ) < s.V2.f - s.V2.g - 1 := by have := q hk2; push_cast at this; exact this
  have rC : (0 : ℝ) ≤ s.V0.g := by exact_mod_cast hC
  have rE : (0 : ℝ) ≤ s.V1.g := by exact_mod_cast hE
  have rD : (0 : ℝ) ≤ s.V1.f := by exact_mod_cast hD
  have rB : (0 : ℝ) ≤ s.V0.f := by exact_mod_cast hB
  have rf2 : (0 : ℝ) ≤ s.V2.f := by exact_mod_cast hf2
  have rBD := ql hBD; push_cast at rBD
  have rd := ql hd; push_cast at rd
  have ra := ql ha; push_cast at ra
  have r0f := ql hf0; push_cast at r0f
  have r0g := ql hg0; push_cast at r0g
  have r1f := ql hf1; push_cast at r1f
  have r1g := ql hg1; push_cast at r1g
  have r2f := ql hfB; push_cast at r2f
  have r2g := ql hgB; push_cast at r2g
  have r2r := ql hrB; push_cast at r2r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact out_step h0 h1 rk0 rk1 rC rE rD rB rBD rd ra
  · exact obs_step h0 h1 rk0 rk1 rC rE rD rB rBD rd ra
  · exact row0_step hO h0 rk0 rB r0f r0g
  · exact row1_step hO h1 h2 rk1 rk2 rf2 r1f r1g
  · exact row2_step hO h1 h2 rk2 rk1 rf2 rD r2f r2g r2r

theorem claims_state : ∀ n, n ≤ 53 → Claims n (state n)
  | 0, _ => claims_zero
  | n + 1, hn => claims_step n (state n) (chk_state n (by omega)) (claims_state n (by omega))

/-- **Part A output.** For every graph `(A, D)` under a condition `W` whose sections
`A + tD`, for all heights up to `Q₅₃(j)` outside `j` exceptions, have conditional entropy at
most `m`: `d₅₃ H(D | W) ≤ (a₅₃ - 1) m`, and `(a₅₃ - 1)/d₅₃ < 1.6724426310857480`. -/
theorem partA_out : Out 53 (state 53).a (state 53).d := (claims_state 53 le_rfl).1

theorem partA_ratio : (((state 53).a : ℝ) - 1) / (state 53).d < 16724426310857480 / 10 ^ 16 := by
  have := (Rat.cast_lt (K := ℝ)).2 final_ratio
  push_cast at this; exact this

end AK
