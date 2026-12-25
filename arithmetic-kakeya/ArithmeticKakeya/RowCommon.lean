import ArithmeticKakeya.Transfer
import ArithmeticKakeya.Base

/-!
# Common tools for the row update (Masumoto, MANUSCRIPT.md §4)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KT.FinDist
variable {α β γ β' γ' ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq β'] [DecidableEq γ']
  [DecidableEq ω] (μ : FinDist α)

lemma Ic_congr_of_det {X : α → β} {Y : α → γ} {X' : α → β'} {Y' : α → γ'} (W : α → ω)
    (F : β × ω → β') (G : β' × ω → β) (F' : γ × ω → γ') (G' : γ' × ω → γ)
    (hF : ∀ x ∈ μ.s, X' x = F (X x, W x)) (hG : ∀ x ∈ μ.s, X x = G (X' x, W x))
    (hF' : ∀ x ∈ μ.s, Y' x = F' (Y x, W x)) (hG' : ∀ x ∈ μ.s, Y x = G' (Y' x, W x)) :
    μ.Ic X Y W = μ.Ic X' Y' W := by
  unfold Ic
  rw [μ.Hc_congr_of_det W F G hF hG, μ.Hc_congr_of_det W F' G' hF' hG',
    μ.Hc_congr_of_det (X := fun x => (X x, Y x)) (Y := fun x => (X' x, Y' x)) W
      (fun p => (G (p.1.1, p.2), G' (p.1.2, p.2))) (fun p => (F (p.1.1, p.2), F' (p.1.2, p.2)))
      (fun x hx => by rw [hG x hx, hG' x hx]) (fun x hx => by rw [hF x hx, hF' x hx])]

end KT.FinDist

namespace AK
open KT KT.FinDist

/-- Combining (9) with a second bound, (14). -/
lemma combine {H0 T k w Fm Fu Fm' Mm Mu Mm' mu u mu' : ℝ} (hk : 0 < k) (hw : 0 ≤ w)
    (h9 : H0 ≤ -k * T + Fm * mu - Fu * u + Fm' * mu')
    (h2 : H0 ≤ w * T + Mm * mu - Mu * u + Mm' * mu') :
    H0 ≤ (w * Fm + k * Mm) / (w + k) * mu - (w * Fu + k * Mu) / (w + k) * u +
      (w * Fm' + k * Mm') / (w + k) * mu' := by
  have hwk : 0 < w + k := by linarith
  have a1 := mul_le_mul_of_nonneg_left h9 hw
  have a2 := mul_le_mul_of_nonneg_left h2 hk.le
  have : (w + k) * H0 ≤ (w * Fm + k * Mm) * mu - (w * Fu + k * Mu) * u +
      (w * Fm' + k * Mm') * mu' := by nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← add_div,
    le_div_iff₀ hwk]
  linarith

/-- Heights at the row update: `K = P²` with `P = Q_n(2j+6)`. -/
lemma row_heights (n j : ℕ) :
    2 ≤ Q n (2 * j + 6) ^ 2 ∧ Q n j * (Q n (2 * j + 6) ^ 2) ^ 3 ≤ Q (n + 1) j ∧
    Q n (2 * j + 6) ≤ Q n (2 * j + 6) ^ 2 ∧ Q n (2 * j + 6) ≤ Q (n + 1) j := by
  set P := Q n (2 * j + 6)
  have hP : 10 ≤ P := by have := Q_ge n (2 * j + 6); omega
  have h1 : Q n j ≤ P := Q_mono n (by omega)
  have hQ : Q (n + 1) j = 36 * P ^ 7 := rfl
  refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hQ]
    calc Q n j * (P ^ 2) ^ 3 ≤ P * P ^ 6 := by rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
      _ = P ^ 7 := by ring
      _ ≤ 36 * P ^ 7 := by omega
  · rw [hQ]
    have := Nat.le_self_pow (show 7 ≠ 0 by norm_num) P
    omega

/-- The maximal observation information `T` over the finite set of multipliers. -/
lemma exists_max_T (K : ℕ) (hK : 1 ≤ K) (F : ℚ → ℝ) :
    ∃ κ ∈ Qset K, κ ≠ 0 ∧ ∀ κ' ∈ Qset K, κ' ≠ 0 → F κ' ≤ F κ := by
  have hne : ((Qset K).erase 0).Nonempty :=
    ⟨1, Finset.mem_erase.2 ⟨one_ne_zero, mem_Qset.2 (by simp [ht]; omega)⟩⟩
  obtain ⟨κ, hκ, hmax⟩ := ((Qset K).erase 0).exists_max_image F hne
  exact ⟨κ, (Finset.mem_erase.1 hκ).2, (Finset.mem_erase.1 hκ).1,
    fun κ' h1 h2 => hmax κ' (Finset.mem_erase.2 ⟨h2, h1⟩)⟩

lemma ht_neg_inv (s : ℚ) : ht (-1 / s) ≤ ht s := by
  rw [neg_div, ht_neg, one_div]; exact ht_inv s

end AK

namespace KT.FinDist
variable {α β γ ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ω] (μ : FinDist α)

lemma Hc_congr {X X' : α → β} {W W' : α → ω} (hX : ∀ x ∈ μ.s, X x = X' x)
    (hW : ∀ x ∈ μ.s, W x = W' x) : μ.Hc X W = μ.Hc X' W' := by
  unfold Hc
  rw [μ.H_congr (X := fun x => (X x, W x)) (X' := fun x => (X' x, W' x))
    (fun x hx => by rw [hX x hx, hW x hx]), μ.H_congr hW]

lemma Ic_congr {X X' : α → β} {Y Y' : α → γ} {W W' : α → ω} (hX : ∀ x ∈ μ.s, X x = X' x)
    (hY : ∀ x ∈ μ.s, Y x = Y' x) (hW : ∀ x ∈ μ.s, W x = W' x) : μ.Ic X Y W = μ.Ic X' Y' W' := by
  unfold Ic
  rw [μ.Hc_congr hX hW, μ.Hc_congr hY hW,
    μ.Hc_congr (X := fun x => (X x, Y x)) (X' := fun x => (X' x, Y' x))
      (fun x hx => by rw [hX x hx, hY x hx]) hW]

end KT.FinDist

namespace AK
open KT KT.FinDist

/-- Markov property of the redrawn outer: given `(W, X)`, `Y` is independent of the inner
side, and `X` is a function of `(Y, W)`. -/
lemma glue_markov {αo β ω ε : Type*} [DecidableEq ω] [DecidableEq ε] (μo : FinDist αo)
    (ν : FinDist β) (Wo : αo → ω) (X Y : αo → ℝ) (Wn : β → ω) (Xn : β → ℝ)
    (hl : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wn y, Xn y))) {φo : ℝ × ω → ℝ}
    (hφo : ∀ x ∈ μo.s, X x = φo (Y x, Wo x)) (ψ : β → ε) :
    (glue μo ν (fun x => (Wo x, X x)) (fun y => (Wn y, Xn y)) hl).Hc (fun z => ψ z.2)
        (fun z => (Wo z.1, Y z.1)) =
      (glue μo ν (fun x => (Wo x, X x)) (fun y => (Wn y, Xn y)) hl).Hc (fun z => ψ z.2)
        (fun z => (Wo z.1, X z.1)) := by
  set μγ := glue μo ν (fun x => (Wo x, X x)) (fun y => (Wn y, Xn y)) hl
  have ci := glue_ci (hfg := hl) Y ψ
  have hφ' : ∀ z ∈ μγ.s, X z.1 = φo (Y z.1, Wo z.1) := fun z hz => hφo z.1 (glue_mem hz).1
  have e1 : μγ.H (fun z => (Y z.1, ψ z.2, (Wo z.1, X z.1))) =
      μγ.H (fun z => (ψ z.2, (Wo z.1, Y z.1))) :=
    μγ.H_eq_of_det (X := fun z => (Y z.1, ψ z.2, (Wo z.1, X z.1)))
      (Y := fun z => (ψ z.2, (Wo z.1, Y z.1))) (fun p => (p.2.1, (p.2.2.1, p.1)))
      (fun p => (p.2.2, p.1, (p.2.1, φo (p.2.2, p.2.1)))) (fun _ _ => rfl)
      (fun z hz => by simp only [hφ' z hz])
  have e2 : μγ.H (fun z => (Y z.1, (Wo z.1, X z.1))) = μγ.H (fun z => (Wo z.1, Y z.1)) :=
    μγ.H_eq_of_det (X := fun z => (Y z.1, (Wo z.1, X z.1)))
      (Y := fun z => (Wo z.1, Y z.1)) (fun p => (p.2.1, p.1))
      (fun p => (p.2, (p.1, φo (p.2, p.1)))) (fun _ _ => rfl)
      (fun z hz => by simp only [hφ' z hz])
  unfold FinDist.Hc
  try simp only at ci
  linarith

end AK
