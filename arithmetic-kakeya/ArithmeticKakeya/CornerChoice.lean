import ArithmeticKakeya.Corner

/-!
# Choosing the corner `(w; c, b)` minimising `ρ` (Masumoto, MANUSCRIPT.md §2), before any multiplier
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem exists_corner {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
    {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {P C0 : ℕ} {J0 : Finset ℚ} {m : ℝ}
    (hP : J0.card + 2 ≤ P) (hPC : P ≤ C0)
    (hadmC : ∀ t : ℚ, ht t ≤ C0 → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m) :
    ∃ (w c b : ℚ) (ρ : ℝ), ht w ≤ P ∧ ht b ≤ P ∧ ht c ≤ C0 ∧ w ∉ J0 ∧ b ∉ J0 ∧ c ∉ J0 ∧
      w ≠ b ∧ w ≠ c ∧
      (∀ t g : ℚ, ht t ≤ C0 → ht g ≤ P → t ∉ J0 → g ∉ J0 → b ≠ g → b ≠ t →
        ρ ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2)) ∧
      (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) ≤ ρ := by
  classical
  let T3 : Finset (ℚ × ℚ × ℚ) := (Qset P ×ˢ Qset C0 ×ˢ Qset P).filter
    (fun p => p.1 ∉ J0 ∧ p.2.1 ∉ J0 ∧ p.2.2 ∉ J0 ∧ p.1 ≠ p.2.2 ∧ p.1 ≠ p.2.1)
  let ρf : ℚ × ℚ × ℚ → ℝ := fun p => 2 * m -
    (two μ W A D p.1).Hc (fun z => (Pt A D p.2.1 z.1, Pt A D p.2.2 z.2)) (fun z => W z.2)
  have hne : T3.Nonempty := by
    obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible J0 P 2 (by omega)
    obtain ⟨w, hw, b, hb, hwb⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
    refine ⟨(w, b, b), ?_⟩
    simp only [T3, Finset.mem_filter, Finset.mem_product]
    have hbP := hT hb
    refine ⟨⟨hT hw, Qset_mono hPC hbP, hbP⟩, Finset.disjoint_left.1 hTJ hw,
      Finset.disjoint_left.1 hTJ hb, Finset.disjoint_left.1 hTJ hb, hwb, hwb⟩
  obtain ⟨⟨w, c, b⟩, hmem, hmin⟩ := T3.exists_min_image ρf hne
  simp only [T3, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hw, hc, hb⟩, hwJ, hcJ, hbJ, hwb, hwc⟩ := hmem
  refine ⟨w, c, b, ρf (w, c, b), mem_Qset.1 hw, mem_Qset.1 hb, mem_Qset.1 hc, hwJ, hbJ, hcJ,
    hwb, hwc, ?_, ?_⟩
  · intro t g ht hg htJ hgJ hbg hbt
    exact hmin (b, t, g) (by
      simp only [T3, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb, mem_Qset.2 ht, mem_Qset.2 hg⟩, hbJ, htJ, hgJ, hbg, hbt⟩)
  · obtain ⟨m2, m3, ell⟩ := three_facts hφ w b
    have mem := fun ζ (hζ : ζ ∈ (three μ W A D w b).s) => three_mem hζ
    rw [ell c]
    have e1 : (three μ W A D w b).Hc (fun ζ => (Pt A D c ζ.1.1, Pt A D b ζ.1.2)) (fun ζ => W ζ.1.2) =
        (two μ W A D w).Hc (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.2) :=
      Hc_of_sameLaw (law_12 μ W A D (fun z => ((Pt A D c z.1, Pt A D b z.2), W z.2)))
    have e2 : (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1) (fun ζ => W ζ.1.2) =
        μ.Hc (Pt A D c) W := by
      rw [← Hc_of_sameLaw (law_s1 μ W A D (w := w) (b := b) (fun x => (Pt A D c x, W x)))]
      exact (three μ W A D w b).Hc_cond_congr id id (fun ζ hζ => (mem ζ hζ).2.2.2.1.symm)
        (fun ζ hζ => (mem ζ hζ).2.2.2.1)
    have e3 : (three μ W A D w b).Hc (fun ζ => Pt A D b ζ.1.2) (fun ζ => W ζ.1.2) =
        μ.Hc (Pt A D b) W :=
      Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D b x, W x)))
    have hxc := hadmC c (mem_Qset.1 hc) hcJ
    have hxb := hadmC b ((mem_Qset.1 hb).trans hPC) hbJ
    unfold FinDist.Ic
    rw [e1, e2, e3]
    simp only [ρf]
    linarith

end AK
