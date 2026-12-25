import ArithmeticKakeya.Step4

/-!
# Claim (S1) of Part IV §2: two copies over a shared point, with an overlap saving

`ZC n z₁ z₂ z_b`: for every saving `ρ ≥ 0` valid for all pairs in the box of the cap, the mixed
sum costs at most `z₁m − z₂h − z_b(m − x_b) − (5/2)ρ`. With `ρ = 0` this is claim (B).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- Claim (S1). Positions `w, b` have height at most `Kw`, the multiplier at most `Kl`; the saving
`ρ` must hold for all pairs `(t, g)` with `ht g ≤ Q n j` and `ht t ≤ 3 Kw (Q n j) Kw Kl`. -/
def ZC (n : ℕ) (z1 z2 zb : ℝ) : Prop :=
  ∀ (Kw : ℕ), 2 ≤ Kw → ∀ (Kl : ℕ), 1 ≤ Kl → ∀ {α ω : Type} [DecidableEq α] [DecidableEq ω]
    (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ) (J : Finset ℚ),
    IsGraph μ W A D → J.card ≤ j →
    (∀ t : ℚ, ht t ≤ Q n j * Kw ^ 2 → t ∉ J → μ.Hc (Pt A D t) W ≤ m) →
    ∀ w b lam : ℚ, ht w ≤ Kw → ht b ≤ Kw → ht lam ≤ Kl → w ≠ b → lam ≠ 0 →
    μ.Hc (Pt A D w) W ≤ m → μ.Hc (Pt A D b) W ≤ m →
    ∀ ρ : ℝ, 0 ≤ ρ →
    (∀ t g : ℚ, ht t ≤ 3 * Kw * Q n j * Kw * Kl → ht g ≤ Q n j → t ∉ J → g ∉ J → b ≠ g →
      b ≠ t →
      ρ ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2)) →
    (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
      z1 * m - z2 * μ.Hc D W - zb * (m - μ.Hc (Pt A D b) W) - 5 / 2 * ρ

lemma ZC.mono {n n' : ℕ} {z1 z2 zb : ℝ} (h : ZC n z1 z2 zb) (hn : n ≤ n') : ZC n' z1 z2 zb := by
  intro Kw hKw Kl hKl α ω _ _ μ W A D j m J hg hJ hcap w b lam hw hb hl hwb hl0 hxw hxb ρ hρ hpair
  have hQ := Q_le_level hn j
  have hle : Q n j * Kw ^ 2 ≤ Q n' j * Kw ^ 2 := Nat.mul_le_mul_right _ hQ
  have hle3 : 3 * Kw * Q n j * Kw * Kl ≤ 3 * Kw * Q n' j * Kw * Kl := by gcongr
  exact h Kw hKw Kl hKl μ W A D j m J hg hJ (fun t ht1 htJ => hcap t (ht1.trans hle) htJ) w b lam
    hw hb hl hwb hl0 hxw hxb ρ hρ (fun t g h1 h2 h3 h4 h5 h6 => hpair t g (h1.trans hle3)
      (h2.trans hQ) h3 h4 h5 h6)

/-- Claim (S1) with `ρ = 0`, given caps on the whole box. -/
lemma ZC.zero {n : ℕ} {z1 z2 zb : ℝ} (h : ZC n z1 z2 zb) {Kw Kl : ℕ} (hKw : 2 ≤ Kw) (hKl : 1 ≤ Kl)
    {α ω : Type} [DecidableEq α] [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)
    (j : ℕ) (m : ℝ) (J : Finset ℚ) (hg : IsGraph μ W A D) (hJ : J.card ≤ j) {Hm : ℕ}
    (hH1 : Q n j * Kw ^ 2 ≤ Hm) (hH2 : 3 * Kw * Q n j * Kw * Kl ≤ Hm)
    (hcap : ∀ t : ℚ, ht t ≤ Hm → t ∉ J → μ.Hc (Pt A D t) W ≤ m)
    (w b lam : ℚ) (hw : ht w ≤ Kw) (hb : ht b ≤ Kw) (hl : ht lam ≤ Kl) (hwb : w ≠ b)
    (hl0 : lam ≠ 0) (hxw : μ.Hc (Pt A D w) W ≤ m) (hxb : μ.Hc (Pt A D b) W ≤ m) :
    (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
      z1 * m - z2 * μ.Hc D W - zb * (m - μ.Hc (Pt A D b) W) := by
  have hQ : Q n j ≤ Hm := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hH1
  have := h Kw hKw Kl hKl μ W A D j m J hg hJ (fun t h1 h2 => hcap t (h1.trans hH1) h2) w b lam
    hw hb hl hwb hl0 hxw hxb 0 le_rfl
    (fun t g h1 h2 h3 h4 _ _ => two_pair_cap b t g (hcap t (h1.trans hH2) h3)
      (hcap g (h2.trans hQ) h4))
  linarith

/-- The two-copy step (with the fixed nested rules) proves (S1) when the overlap multiplier `τ`
of (J) is at least `5/2`. -/
theorem zc_step4 {n : ℕ} (hn : 48 ≤ n) {a d z1 z2 zb z1' z2' zb' τ : ℝ} (hO : Out n a d)
    (hB : ClaimB n z1 z2 zb) (hC : ClaimC n a d) (hG : Good4 a d z1 z2 zb)
    (hτ : τ * EF4 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF4 a d z1 z2 zb 0 0 0 0 0 1 0 0 0)
    (hτ5 : 5 / 2 ≤ τ)
    (h1 : -EF4 a d z1 z2 zb 1 0 0 0 0 0 0 0 0 ≤ z1' * EF4 a d z1 z2 zb 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * EF4 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF4 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * EF4 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF4 a d z1 z2 zb 0 0 0 1 0 0 0 0 0) :
    ZC (n + 4) z1' z2' zb' := by
  obtain ⟨hd0, had, ha1, hzb, hAz, hAb, hAw, hAq, hAR, hAT⟩ := hG
  intro Kw hKw Kl hKl α ω _ _ μ W A D j m J hg hJ hadm w b lam hw hb hl hwb hl0 hxw hxb ρ hρ hpair
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4' n j
  set G := (HsN n * Q n (3 * j + 7)) ^ 16 with hGdef
  set Hmax := Q (n + 4) j * Kw ^ 2 with hHmaxd
  have hG1 : 1 ≤ G := by omega
  have hG6 : G ≤ G ^ 6 := Nat.le_self_pow (by norm_num) G
  have hGQ : G ≤ Q (n + 4) j := by omega
  have hHmax : 2 * Kw * Q n (3 * j + 7) ≤ Hmax := by
    calc 2 * Kw * Q n (3 * j + 7) ≤ Kw * Kw * Q (n + 4) j :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hKw) (hQP.trans hGQ)
      _ = Hmax := by ring
  have hT3 : 3 * Kw * G * Kw * Kl ≤ 3 * Kw * Q (n + 4) j * Kw * Kl := by gcongr
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairJ_graph hφ (JJ := 3 * j + 7) le_rfl (J0 := J)
    (by omega) (Hs := HsN n) (Kw := Kw) (Kl := Kl) (Hmax := Hmax) (HsN_pos n) hHmax hadm w b lam
    hw hb hl hwb hl0 hxw (ρ := ρ)
    (fun t g ht1 hg1 htJ hgJ hbg hbt => hpair t g (ht1.trans hT3) (hg1.trans hGQ) htJ hgJ hbg hbt)
    hO hB hC (srN4 hn) (srK4 hn) hd0 had ha1 ak4_le akc4_le hzb
  have hS := exf_solve hE (by linarith) hq hR hT hAw hAq hAR hAT
  have hm : 0 ≤ m := (μ.Hc_nonneg _ _).trans hxw
  have hh : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have p1 := mul_le_mul_of_nonneg_right h1 hm
  have p2 := mul_le_mul_of_nonneg_right h2 hh
  have p3 := mul_le_mul_of_nonneg_right h3 hdb
  have p4 : 5 / 2 * EF4 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 * ρ ≤
      EF4 a d z1 z2 zb 0 0 0 0 0 1 0 0 0 * ρ := by
    rw [← hτ]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hτ5) hAz.le) hρ]
  refine le_of_mul_le_mul_left ?_ hAz
  linear_combination hS + p1 + p2 + p3 + p4

lemma Row0.mono {n n' : ℕ} {f g : ℝ} (h : Row0 n f g) (hn : n ≤ n') : Row0 n' f g := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu lam ξ hgo hco hgi hci hl hlaw
  exact h μo Wo X Y μi Wi A D j m mu lam ξ hgo (hco.mono_height (Q_le_level hn j)) hgi
    (hci.mono_height (Q_le_level hn j)) hl hlaw

end AK
