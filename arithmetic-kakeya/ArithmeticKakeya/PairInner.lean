import ArithmeticKakeya.Corner
import ArithmeticKakeya.HtExtra

/-!
# The graph under `Z` (Part I §7, first paragraph)

Draw lines 2, 3 over `P_b`, put `Z = P_{w2} + λ D_3`.  Under `Z`, `(-λ A_3, P_{w2})` is a graph
with entropy `u = 2h - x_b - z` and cap `2m - ρ - z`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem inner_setup {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {j : ℕ} {m0 : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1) {Kw Kl Pg : ℕ}
    (w b lamq : ℚ) (hw : ht w ≤ Kw) (hb : ht b ≤ Kw) (hl : ht lamq ≤ Kl) (hwb : w ≠ b)
    (hlam0 : lamq ≠ 0) {ρ : ℝ}
    (hmin : ∀ t g : ℚ, ht t ≤ 3 * Kw * Pg * Kw * Kl → ht g ≤ Pg → t ∉ J0 → g ∉ J0 → b ≠ g →
      b ≠ t →
      ρ ≤ 2 * m0 - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2)) :
    Cap (three μ W A D w b)
        (fun ζ => (W ζ.1.2, Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2))
        (fun ζ => -(lamq : ℝ) * A ζ.2) (fun ζ => Pt A D w ζ.1.2) Pg (2 * j + 4)
        (2 * m0 - ρ - (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2)
          (fun ζ => W ζ.1.2)) ∧
    (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2)
        (fun ζ => (W ζ.1.2, Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2)) =
      2 * μ.Hc D W - μ.Hc (Pt A D b) W -
        (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2) (fun ζ => W ζ.1.2) ∧
    (∀ ζ ∈ (three μ W A D w b).s, -(lamq : ℝ) * A ζ.2 =
      -(lamq : ℝ) * φ (((Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2) - Pt A D w ζ.1.2) / (lamq : ℝ),
        W ζ.1.2)) := by
  classical
  set lam : ℝ := (lamq : ℝ) with hlam
  have hlam0' : lam ≠ 0 := by rw [hlam]; exact_mod_cast hlam0
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  set Zs : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + lam * D ζ.2 with hZs
  set z := ν.Hc Zs W2 with hz
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  obtain ⟨fZ1, fZ2⟩ := fact_Z hφ w b hwb lam hlam0'
  have e3 : ν.Hc (fun ζ => Pt A D w ζ.1.2) (fun ζ => (W2 ζ, Zs ζ)) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Zs ζ)) :=
    ν.Hc_congr_of_det _ (fun p => p.2.2 - lam * p.1) (fun p => (p.2.2 - p.1) / lam)
      (fun ζ _ => by simp only [Zs]; ring) (fun ζ _ => by simp only [Zs]; field_simp; ring)
  refine ⟨?_, by rw [e3]; exact fZ1, fun ζ hζ => ?_⟩
  swap
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
    rw [hφ _ h3, h5]
    congr 2
    rw [show Pt A D w ζ.1.2 + lam * D ζ.2 - Pt A D w ζ.1.2 = lam * D ζ.2 by ring,
      mul_div_cancel_left₀ _ hlam0']
  refine ⟨({b, b + lamq} : Finset ℚ) ∪ J0 ∪ J0.image (fun t0 => b + lamq * (t0 - b) / (t0 - w)),
    ?_, fun g hg hgJ => ?_⟩
  · refine (card_union_le3 _ _ _).trans ?_
    have := Finset.card_le_two (a := b) (b := b + lamq)
    have := (Finset.card_image_le (s := J0) (f := fun t0 => b + lamq * (t0 - b) / (t0 - w)))
    omega
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    not_or, not_exists, not_and] at hgJ
  obtain ⟨⟨⟨hgb, hgbl⟩, hgJ0⟩, hgimg⟩ := hgJ
  have hgP := mem_Qset.1 hg
  set t : ℚ := (w * (g - b) - lamq * b) / (g - b - lamq) with ht_def
  have hden : g - b - lamq ≠ 0 := by intro h; apply hgbl; linarith
  have hgb' : g - b ≠ 0 := sub_ne_zero.2 hgb
  have hwb' : w - b ≠ 0 := sub_ne_zero.2 hwb
  have htb : t ≠ b := by
    intro h
    have : (w * (g - b) - lamq * b) = b * (g - b - lamq) := by
      rw [ht_def, div_eq_iff hden] at h; linarith
    have : (w - b) * (g - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hwb' h
    · exact hgb' h
  have htw : t ≠ w := by
    intro h
    have : (w * (g - b) - lamq * b) = w * (g - b - lamq) := by
      rw [ht_def, div_eq_iff hden] at h; linarith
    have : lamq * (w - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hlam0 h
    · exact hwb' h
  have htJ : t ∉ J0 := by
    intro htJ
    apply hgimg t htJ
    have htw' : t - w ≠ 0 := sub_ne_zero.2 htw
    have e : t * (g - b - lamq) = w * (g - b) - lamq * b := by
      rw [ht_def]; field_simp
    field_simp
    linarith
  have htht : ht t ≤ 3 * Kw * Pg * Kw * Kl :=
    ht_tsol4 (w := w) (g := g) (b := b) (lam := lamq) hw hgP hb hl hden
  have hρ := hmin t g htht hgP htJ hgJ0 (Ne.symm hgb) (Ne.symm htb)
  have hpair : ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) W2 =
      (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2) := by
    have e1 := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
      (fun z => ((Pt A D t z.1, Pt A D g z.2), W z.1)))
    rw [show ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) W2 =
      ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) (fun ζ => W ζ.1.2) from rfl, e1]
    exact (two μ W A D b).Hc_cond_congr id id (fun z hz => (two_mem μ W A D hz).2.2.1)
      (fun z hz => (two_mem μ W A D hz).2.2.1.symm)
  have tb' : ((t : ℝ) - b) ≠ 0 := by exact_mod_cast sub_ne_zero.2 htb
  have key := ν.Hc_cond_le (X := fun ζ => Pt A D t ζ.1.2) (fun ζ => Pt A D g ζ.2) W2 (Z := Zs)
    (fun p => ((w : ℝ) - b) / ((t : ℝ) - b) * p.1.1 + ((t : ℝ) - w) / ((t : ℝ) - b) * p.1.2)
    (fun ζ hζ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
      simp only [Zs, Pt]
      have h7' := h7
      simp only [Pt] at h7'
      have := id5b (A ζ.1.2) (D ζ.1.2) (A ζ.2) (D ζ.2) w b g lam h7'
        (by exact_mod_cast hgb') (by rw [hlam]; exact_mod_cast hden)
        (by exact_mod_cast hwb')
      rw [this]
      have et : (t : ℝ) = ((w : ℝ) * (g - b) - lam * b) / (g - b - lam) := by
        rw [ht_def, hlam]; push_cast; ring
      rw [et])
  -- the point of the new graph at `g` is `g Z - λ P_{g3}`
  have eg : ν.Hc (Pt (fun ζ : (α × α) × α => -lam * A ζ.2) (fun ζ => Pt A D w ζ.1.2) g)
      (fun ζ => (W2 ζ, Zs ζ)) = ν.Hc (fun ζ => Pt A D g ζ.2) (fun ζ => (W2 ζ, Zs ζ)) :=
    ν.Hc_congr_of_det _ (fun p => (g : ℝ) * p.2.2 - lam * p.1)
      (fun p => ((g : ℝ) * p.2.2 - p.1) / lam)
      (fun ζ _ => by simp only [Pt, Zs]; ring)
      (fun ζ _ => by simp only [Pt, Zs]; field_simp; ring)
  rw [eg]
  linarith

end AK
