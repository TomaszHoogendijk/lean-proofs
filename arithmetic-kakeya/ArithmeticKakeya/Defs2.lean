import ArithmeticKakeya.Defs
import ArithmeticKakeya.Three
import ArithmeticKakeya.Glue

/-!
# Claims (B) and (C) of the two-copy step (Part I §5), sample rules (D), and monotonicity

All heights are Masumoto's levels `Q n j`; a step of the two-copy recursion moves four levels.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- Claim (B): two copies drawn over a shared point `P_b`. -/
def ClaimB (n : ℕ) (z1 z2 zb : ℝ) : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ {α ω : Type} [DecidableEq α] [DecidableEq ω] (μ : FinDist α)
    (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j * K ^ 4) j m →
    ∀ w b lam : ℚ, ht w ≤ K → ht b ≤ K → ht lam ≤ K → w ≠ b → lam ≠ 0 →
    μ.Hc (Pt A D w) W ≤ m → μ.Hc (Pt A D b) W ≤ m →
    (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
      z1 * m - z2 * μ.Hc D W - zb * (m - μ.Hc (Pt A D b) W)

/-- Claim (C): a selected point `C = P_c` and a noise `N` with the direction law. -/
def ClaimC (n : ℕ) (a d : ℝ) : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ {α ω : Type} [DecidableEq α] [DecidableEq ω] (μ : FinDist α)
    (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j * K ^ 3) j m →
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      Cap μ W (Pt A D c) D K (j + 1) m ∧
      ∀ al ∈ Qset (2 * K ^ 2), al ≠ 0 →
        ν.Hc (fun y => N y + (al : ℝ) * Pt A D c (π y)) (fun y => W (π y)) ≤
          μ.Hc D W + (a * m - d * μ.Hc D W) - m - 6 * ν.Ic (fun y => D (π y)) N (fun y => W (π y))

/-- A sample rule (D): some nonzero multiplier `η` of height at most `Hs` retains
`A·I(Q;Y) - B·H(Y) + C·H(Q)` of information. -/
def SampleRule (A B C : ℝ) (Hs : ℕ) : Prop :=
  ∀ {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ),
    ∃ η : ℚ, η ≠ 0 ∧ ht η ≤ Hs ∧
      A * μ.Ic Q Y W - B * μ.Hc Y W + C * μ.Hc Q W ≤ μ.Ic Q (fun x => Y x + (η : ℝ) * Q x) W

/-! ### Levels -/

lemma Q_le_level {n n' : ℕ} (h : n ≤ n') (j : ℕ) : Q n j ≤ Q n' j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Q_le_succ _ j)

lemma Q_succ_ge (n j : ℕ) : Q n (2 * j + 6) ^ 7 ≤ Q (n + 1) j := by
  simp only [Q]; omega

lemma Q_four_ge (n j : ℕ) : Q n (16 * j + 90) ^ 2401 ≤ Q (n + 4) j := by
  have h1 := Q_succ_ge (n + 3) j
  have h2 := Q_succ_ge (n + 2) (2 * j + 6)
  have h3 := Q_succ_ge (n + 1) (2 * (2 * j + 6) + 6)
  have h4 := Q_succ_ge n (2 * (2 * (2 * j + 6) + 6) + 6)
  have e : 2 * (2 * (2 * (2 * j + 6) + 6) + 6) + 6 = 16 * j + 90 := by ring
  rw [e] at h4
  calc Q n (16 * j + 90) ^ 2401 = (((Q n (16 * j + 90) ^ 7) ^ 7) ^ 7) ^ 7 := by ring
    _ ≤ ((Q (n + 1) (2 * (2 * (2 * j + 6) + 6) + 6) ^ 7) ^ 7) ^ 7 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h4 7) 7) 7
    _ ≤ (Q (n + 2) (2 * (2 * j + 6) + 6) ^ 7) ^ 7 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 7) 7
    _ ≤ Q (n + 3) (2 * j + 6) ^ 7 := Nat.pow_le_pow_left h2 7
    _ ≤ Q (n + 4) j := h1

/-! ### Monotonicity in the level and in the coefficients -/

lemma Out.mono {n n' : ℕ} {a d : ℝ} (h : Out n a d) (hn : n ≤ n') : Out n' a d := by
  intro α ω _ μ W A D j m hg hc
  exact h μ W A D j m hg (hc.mono_height (Q_le_level hn j))

lemma Obs.mono {n n' : ℕ} {a d : ℝ} (h : Obs n a d) (hn : n ≤ n') : Obs n' a d := by
  intro K hK α ω _ _ μ W A D j m hg hc xA
  exact h K hK μ W A D j m hg (hc.mono_height (Nat.mul_le_mul_right _ (Q_le_level hn j))) xA

lemma Row1.mono {n n' : ℕ} {f g : ℝ} (h : Row1 n f g) (hn : n ≤ n') : Row1 n' f g := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu hgo hco hgi hci hl
  exact h μo Wo X Y μi Wi A D j m mu hgo (hco.mono_height (Q_le_level hn j)) hgi
    (hci.mono_height (Q_le_level hn j)) hl

lemma Row2.mono {n n' : ℕ} {f g r : ℝ} (h : Row2 n f g r) (hn : n ≤ n') : Row2 n' f g r := by
  intro αo αi ω _ μo Wo X Y μi Wi A A' D j m mu mu' hgo hco hgi hci hgi' hci' hl
  exact h μo Wo X Y μi Wi A A' D j m mu mu' hgo (hco.mono_height (Q_le_level hn j)) hgi
    (hci.mono_height (Q_le_level hn j)) hgi' (hci'.mono_height (Q_le_level hn j)) hl

lemma ClaimB.mono {n n' : ℕ} {z1 z2 zb : ℝ} (h : ClaimB n z1 z2 zb) (hn : n ≤ n') :
    ClaimB n' z1 z2 zb := by
  intro K hK α ω _ _ μ W A D j m hg hc
  exact h K hK μ W A D j m hg (hc.mono_height (Nat.mul_le_mul_right _ (Q_le_level hn j)))

lemma ClaimC.mono {n n' : ℕ} {a d : ℝ} (h : ClaimC n a d) (hn : n ≤ n') : ClaimC n' a d := by
  intro K hK α ω _ _ μ W A D j m hg hc
  exact h K hK μ W A D j m hg (hc.mono_height (Nat.mul_le_mul_right _ (Q_le_level hn j)))

lemma Out.coef {n : ℕ} {a d a' d' : ℝ} (h : Out n a d) (ha : a ≤ a') (hd : d' ≤ d) :
    Out n a' d' := by
  intro α ω _ μ W A D j m hg hc
  have hm : 0 ≤ m := hc.m_nonneg (by have := Q_ge n j; omega)
  have := h μ W A D j m hg hc
  have h0 := μ.Hc_nonneg D W
  nlinarith

lemma ClaimC.coef {n : ℕ} {a d a' d' : ℝ} (h : ClaimC n a d) (ha : a ≤ a') (hd : d' ≤ d) :
    ClaimC n a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hc
  have hm : 0 ≤ m := hc.m_nonneg (by
    have := Q_ge n j
    have : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith)
  obtain ⟨β, ν, π, N, c, h1, h2, h3, h4⟩ := h K hK μ W A D j m hg hc
  refine ⟨β, ν, π, N, c, h1, h2, h3, fun al hal hal0 => (h4 al hal hal0).trans ?_⟩
  have h0 := μ.Hc_nonneg D W
  nlinarith

lemma ClaimB.coef {n : ℕ} {z1 z2 zb z1' z2' zb' : ℝ} (h : ClaimB n z1 z2 zb) (h1 : z1 ≤ z1')
    (h2 : z2' ≤ z2) (h3 : zb' ≤ zb) : ClaimB n z1' z2' zb' := by
  intro K hK α ω _ _ μ W A D j m hg hc w b lam hw hb hl hwb hl0 hxw hxb
  have hm : 0 ≤ m := hc.m_nonneg (by
    have := Q_ge n j
    have : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith)
  refine (h K hK μ W A D j m hg hc w b lam hw hb hl hwb hl0 hxw hxb).trans ?_
  have h0 := μ.Hc_nonneg D W
  have : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hm, mul_le_mul_of_nonneg_left h2 h0,
    mul_le_mul_of_nonneg_left h3 this]

end AK
