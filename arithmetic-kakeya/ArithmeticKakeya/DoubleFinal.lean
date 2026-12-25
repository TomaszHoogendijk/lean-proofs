import ArithmeticKakeya.DoubleAux

/-!
# The instruction **double** (Part VI §§3–7): a new comparison D.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace AK
open KT KT.FinDist

/-- The certificate's `E` for **double** (≥ 0), as a function of `(M, H, d)`. -/
def DbE (a f z1 z2 zb an bn cn l c0 ak bk ck : ℝ) (N : ℕ) (M h d : ℝ) : ℝ :=
  (1 - (1 - l) * (1 - ak) / (2 / 5)) *
      A0D M (M - d) h (qD a f z1 z2 zb an bn cn M h d) +
    (1 - l) * (1 - ak) / (2 / 5) * A1D M (M - d) h (qD a f z1 z2 zb an bn cn M h d) +
    2 * (49 / 50) ^ N * M - T0D l c0 ak bk ck M h d

lemma DbE_lin (a f z1 z2 zb an bn cn l c0 ak bk ck : ℝ) (N : ℕ) (M h d : ℝ) :
    DbE a f z1 z2 zb an bn cn l c0 ak bk ck N M h d =
      M * DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 1 0 0 +
      h * DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 1 0 +
      d * DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 0 1 := by
  simp only [DbE, A0D, A1D, qD, Ystar, T0D, div_eq_mul_inv]
  ring

section
variable {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}

lemma rho_nonneg (w c b : ℚ) {M : ℝ} (hc : μ.Hc (Pt A D c) W ≤ M) (hb : μ.Hc (Pt A D b) W ≤ M) :
    0 ≤ rhoT μ W A D w c b M := by
  unfold rhoT
  have e1 := (two μ W A D w).Hc_pair_le (fun z => Pt A D c z.1) (fun z => Pt A D b z.2)
    (fun z => W z.1)
  have e2 : (two μ W A D w).Hc (fun z => Pt A D c z.1) (fun z => W z.1) = μ.Hc (Pt A D c) W :=
    Hc_of_sameLaw (sameLaw_glue_fst (hfg := fun _ => rfl) (fun x => (Pt A D c x, W x)))
  have e3 : (two μ W A D w).Hc (fun z => Pt A D b z.2) (fun z => W z.1) = μ.Hc (Pt A D b) W := by
    rw [← two_cond21]
    exact Hc_of_sameLaw (sameLaw_glue_snd (hfg := fun _ => rfl) (fun x => (Pt A D b x, W x)))
  linarith

lemma rho_le (w c b : ℚ) (M : ℝ) : rhoT μ W A D w c b M ≤ 2 * M := by
  unfold rhoT
  have := (two μ W A D w).Hc_nonneg (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.1)
  linarith

end

lemma hgen_Kl {T Hs Qd Y F : ℕ} (hT : T ≤ Y ^ 4) (hHs : Hs ≤ Y) (hQ : Qd ≤ Y) (hY : 4 ≤ Y)
    (hYF : Y ≤ F) : T * Hs * (2 * (Qd * F) * (2 * (Qd * F))) ≤ F ^ 10 := by
  calc T * Hs * (2 * (Qd * F) * (2 * (Qd * F))) ≤ Y ^ 4 * Y * (2 * (Y * F) * (2 * (Y * F))) := by
        gcongr
    _ = 4 * Y ^ 7 * F ^ 2 := by ring
    _ ≤ Y * Y ^ 7 * F ^ 2 := by gcongr
    _ = Y ^ 8 * F ^ 2 := by ring
    _ ≤ F ^ 8 * F ^ 2 := by gcongr
    _ = F ^ 10 := by ring

lemma hgen_pm {Qj Qj2 Hs Y F : ℕ} (hQ : Qj ≤ Y) (hQ2 : Qj2 ≤ Y) (hHs : Hs ≤ Y) (hY : 12 ≤ Y)
    (hYF : Y ≤ F) :
    Qj * (F ^ 31) ^ 2 ≤ F ^ 1024 ∧
      3 * F ^ 31 * Qj * F ^ 31 * (Hs * (2 * (Qj2 * F ^ 31) * (2 * (Qj2 * F ^ 31)))) ≤ F ^ 1024 ∧
      Qj2 ≤ F ^ 1024 := by
  have F1 : 1 ≤ F := by omega
  have mono : ∀ a b : ℕ, a ≤ b → F ^ a ≤ F ^ b := fun a b h => Nat.pow_le_pow_right F1 h
  refine ⟨?_, ?_, ?_⟩
  · calc Qj * (F ^ 31) ^ 2 ≤ F * F ^ 62 := by
          rw [← pow_mul]; exact Nat.mul_le_mul (hQ.trans hYF) le_rfl
      _ = F ^ 63 := by ring
      _ ≤ F ^ 1024 := mono _ _ (by norm_num)
  · calc 3 * F ^ 31 * Qj * F ^ 31 * (Hs * (2 * (Qj2 * F ^ 31) * (2 * (Qj2 * F ^ 31))))
        ≤ 3 * F ^ 31 * Y * F ^ 31 * (Y * (2 * (Y * F ^ 31) * (2 * (Y * F ^ 31)))) := by gcongr
      _ = 12 * Y ^ 4 * F ^ 124 := by ring
      _ ≤ Y * Y ^ 4 * F ^ 124 := by gcongr
      _ = Y ^ 5 * F ^ 124 := by ring
      _ ≤ F ^ 5 * F ^ 124 := by gcongr
      _ = F ^ 129 := by ring
      _ ≤ F ^ 1024 := mono _ _ (by norm_num)
  · calc Qj2 ≤ F := hQ2.trans hYF
      _ = F ^ 1 := (pow_one F).symm
      _ ≤ F ^ 1024 := mono _ _ (by norm_num)

lemma level_double (n j N : ℕ) {Y : ℕ} (hY : Y ≤ Q (n + 4) j) :
    Y ^ (32 ^ (N + 2)) ≤ Q (n + (2 * N + 9)) j := by
  have h1 : 32 ^ (N + 2) ≤ 7 ^ (2 * N + 5) := by
    calc 32 ^ (N + 2) ≤ 49 ^ (N + 2) := Nat.pow_le_pow_left (by norm_num) _
      _ = 7 ^ (2 * (N + 2)) := by rw [pow_mul]; norm_num
      _ ≤ 7 ^ (2 * N + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ1 : 1 ≤ Q (n + 4) j := Q_pos _ _
  calc Y ^ (32 ^ (N + 2)) ≤ Q (n + 4) j ^ (32 ^ (N + 2)) := Nat.pow_le_pow_left hY _
    _ ≤ Q (n + 4) j ^ (7 ^ (2 * N + 5)) := Nat.pow_le_pow_right hQ1 h1
    _ ≤ Q (n + 4 + (2 * N + 5)) j := Q_pow_level _ _ _
    _ = Q (n + (2 * N + 9)) j := by congr 1; ring

end AK
