import ArithmeticKakeya.Defs2
import ArithmeticKakeya.CornerFacts

/-!
# Two copies over the selected point (Part I §6, inequality (E))
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- (E): the old claim (B) at the same multiplier as a sample estimate. -/
theorem pairE {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (hg : IsGraph μ W A D) {n j K Hs : ℕ} (hK : 2 ≤ K) (hHs : Hs ≤ K)
    {z1 z2 zb ak bk ck M Bp : ℝ} (hB : ClaimB n z1 z2 zb) (hS : SampleRule ak bk ck Hs)
    (hak : ak ≤ 1) (hakc : ak + ck ≤ 1) (hzb : 0 ≤ zb)
    (hcap : Cap μ W A D (Q n j * K ^ 4) j M) (w b : ℚ) (hw : ht w ≤ K) (hb : ht b ≤ K)
    (hwb : w ≠ b) (hxw : μ.Hc (Pt A D w) W ≤ M) (hxb : μ.Hc (Pt A D b) W ≤ Bp) (hBM : Bp ≤ M) :
    μ.Hc D W - (M + Bp - μ.Hc D W) +
        (ak * (M + Bp - μ.Hc D W) - bk * μ.Hc D W + ck * M) ≤
      z1 * M - z2 * μ.Hc D W - zb * (M - Bp) := by
  obtain ⟨φ, hφ⟩ := hg
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  set V : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 with hV
  set Y : (α × α) × α → ℝ := fun ζ => D ζ.2 with hY
  set h := μ.Hc D W with hh
  set xw := μ.Hc (Pt A D w) W with hxwd
  set xb := μ.Hc (Pt A D b) W with hxbd
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  obtain ⟨m2, -, -⟩ := three_facts hφ w b
  -- marginals
  have eV : ν.Hc V W2 = xw := Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D w x, W x)))
  have eY : ν.Hc Y W2 = h := by
    rw [hh, ← Hc_of_sameLaw (law_s3 μ W A D (w := w) (b := b) (fun x => (D x, W x)))]
    exact ν.Hc_cond_congr id id (fun ζ hζ => (mem ζ hζ).2.2.2.2.1.symm)
      (fun ζ hζ => (mem ζ hζ).2.2.2.2.1)
  have hwb' : ((w : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hwb)
  -- H(V, Y) = H(D₂, D₃) = 2h - x_b
  have eVY : ν.Hc (fun ζ => (V ζ, Y ζ)) W2 = ν.Hc (fun ζ => (D ζ.1.2, D ζ.2)) W2 :=
    ν.Hc_congr_of_det W2
      (fun p => (φ (p.1.1, p.2) + (w : ℝ) * p.1.1, p.1.2))
      (fun p => ((p.1.1 - (φ (p.1.2, p.2) + (b : ℝ) * p.1.2)) / ((w : ℝ) - b), p.1.2))
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [V, Y, W2, pt_eq hφ h2])
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        have h7' := h7
        rw [pt_eq hφ h3, pt_eq hφ h2, h5] at h7'
        simp only [V, Y, W2, pt_eq hφ h2, Prod.mk.injEq, and_true]
        rw [h7']
        field_simp
        ring)
  have eI : ν.Ic V Y W2 = xw + xb - h := by
    unfold FinDist.Ic; rw [eV, eY, eVY, m2]; ring
  -- the sample
  obtain ⟨η, hη0, hηh, hηS⟩ := hS ν W2 V Y
  rw [eI, eY, eV] at hηS
  have hη0' : (η : ℝ) ≠ 0 := by exact_mod_cast hη0
  -- H(Y + η V) = H(Y) - I(V;Y) + I(V; Y + η V)
  set U : (α × α) × α → ℝ := fun ζ => Y ζ + (η : ℝ) * V ζ with hU
  have u1 := ν.Ic_eq U V W2
  have u2 : ν.Hc U (fun ζ => (W2 ζ, V ζ)) = ν.Hc Y (fun ζ => (W2 ζ, V ζ)) :=
    ν.Hc_congr_of_det _ (fun p => p.1 + (η : ℝ) * p.2.2) (fun p => p.1 - (η : ℝ) * p.2.2)
      (fun _ _ => rfl) (fun _ _ => by simp [hU])
  have u3 := ν.Ic_eq Y V W2
  have u4 := ν.Ic_comm U V W2
  have u5 := ν.Ic_comm Y V W2
  -- H(V + (1/η) Y) = H(U)
  set lam : ℚ := 1 / η with hlam
  have hlam0 : lam ≠ 0 := one_div_ne_zero hη0
  have hlamh : ht lam ≤ K := by
    rw [hlam, one_div]; exact (ht_inv η).trans (hηh.trans hHs)
  have eZ : ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2) W2 = ν.Hc U W2 :=
    ν.Hc_congr_of_det _ (fun p => (lam : ℝ) * p.1) (fun p => p.1 / (lam : ℝ))
      (fun ζ _ => by simp only [hU, V, Y, hlam]; push_cast; field_simp; ring)
      (fun ζ _ => by simp only [hU, V, Y, hlam]; push_cast; field_simp; ring)
  have hBc := hB K hK μ W A D j M ⟨φ, hφ⟩ hcap w b lam hw hb hlamh hwb hlam0 hxw
    (hxb.trans hBM)
  have etwo : (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) =
      ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2) W2 :=
    (Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
      (fun z => (Pt A D w z.1 + (lam : ℝ) * D z.2, W z.1)))).symm
  rw [etwo, eZ] at hBc
  -- combine
  have hmain : h - (xw + xb - h) + (ak * (xw + xb - h) - bk * h + ck * xw) ≤
      z1 * M - z2 * h - zb * (M - xb) := by
    have : ν.Hc U W2 = h - (xw + xb - h) + ν.Ic V U W2 := by
      have := eI; linarith
    linarith
  have t1 : (1 - ak - ck) * xw ≤ (1 - ak - ck) * M := mul_le_mul_of_nonneg_left hxw (by linarith)
  have t2 : (1 - ak) * xb ≤ (1 - ak) * Bp := mul_le_mul_of_nonneg_left hxb (by linarith)
  have t3 : zb * xb ≤ zb * Bp := mul_le_mul_of_nonneg_left hxb hzb
  nlinarith

end AK
