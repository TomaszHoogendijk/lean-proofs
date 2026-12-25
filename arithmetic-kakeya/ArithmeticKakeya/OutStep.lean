import ArithmeticKakeya.Corner

/-!
# The output step: choosing the minimising corner (Masumoto, MANUSCRIPT.md §2) and claim (1) at `n+1`
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem out_step {n : ℕ} {B C Ds E a d : ℝ} (h0 : Row0 n B C) (h1 : Row1 n Ds E)
    (hk0 : 0 < B - C - 1) (hk1 : 0 < Ds - E - 1) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ Ds)
    (hB : 0 ≤ B) (hBD : (Ds - E - 1 + 1) * (B - C - 1) ≤ B * Ds)
    (hd : d * ((Ds - E - 1) * (B - C - 1)) ≤
      (Ds - E - 1) * (B - C - 1) + (Ds * (3 + 2 * C) + (3 * E + 2) * (B - C - 1)))
    (ha : (1 + Ds + 2 * E) * (B - C - 1) + Ds * (3 + 2 * B + C) ≤
      (a - 1) * ((Ds - E - 1) * (B - C - 1))) :
    Out (n + 1) a d := by
  classical
  intro α ω _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 1) j; omega)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  set P := Q n (2 * j + 6) with hPdef
  have hQ : Q (n + 1) j = 36 * P ^ 7 := rfl
  have hP : 2 * j + 6 + 4 ≤ P := Q_ge n (2 * j + 6)
  have hP1 : 1 ≤ P := by omega
  set J0 := insert (0 : ℚ) J with hJ0def
  have hJ0 : J0.card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm : ∀ t : ℚ, ht t ≤ 36 * P ^ 7 → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m := by
    intro t ht htJ
    rw [hJ0def, Finset.mem_insert, not_or] at htJ
    exact hcJ t (mem_Qset.2 (by rw [hQ]; exact ht)) htJ.2
  have hP7 : P ≤ 36 * P ^ 7 := by
    have := Nat.le_self_pow (show 7 ≠ 0 by norm_num) P; omega
  have hP4 : P ≤ 6 * P ^ 4 := by
    have := Nat.le_self_pow (show 4 ≠ 0 by norm_num) P; omega
  have h47 : 6 * P ^ 4 ≤ 36 * P ^ 7 := by
    have := Nat.pow_le_pow_right hP1 (show 4 ≤ 7 by norm_num); omega
  set C0 := 6 * P ^ 4 with hC0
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
    refine ⟨⟨hT hw, Qset_mono hP4 hbP, hbP⟩, Finset.disjoint_left.1 hTJ hw,
      Finset.disjoint_left.1 hTJ hb, Finset.disjoint_left.1 hTJ hb, hwb, hwb⟩
  obtain ⟨⟨w, c, b⟩, hmem, hmin⟩ := T3.exists_min_image ρf hne
  simp only [T3, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hw, hc, hb⟩, hwJ, hcJ, hbJ, hwb, hwc⟩ := hmem
  set ρ := ρf (w, c, b) with hρ
  have hmin' : ∀ t g : ℚ, ht t ≤ 6 * P ^ 4 → ht g ≤ P → t ∉ J0 → g ∉ J0 → b ≠ g → b ≠ t →
      ρ ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2) := by
    intro t g ht hg htJ hgJ hbg hbt
    have := hmin (b, t, g) (by
      simp only [T3, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb, mem_Qset.2 ht, mem_Qset.2 hg⟩, hbJ, htJ, hgJ, hbg, hbt⟩)
    exact this
  obtain ⟨m2, m3, ell⟩ := three_facts hφ w b
  have mem := fun ζ (hζ : ζ ∈ (three μ W A D w b).s) => three_mem hζ
  have hℓρ : (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2)
      (fun ζ => W ζ.1.2) ≤ ρ := by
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
    have hxc := hadm c (h47.trans' (mem_Qset.1 hc)) hcJ
    have hxb := hadm b (hP7.trans' (mem_Qset.1 hb)) hbJ
    unfold FinDist.Ic
    rw [e1, e2, e3]
    simp only [ρ, ρf]
    linarith
  have hH1 : 2 * P * P ≤ 36 * P ^ 7 := by
    have : P * P ≤ P ^ 7 := by
      calc P * P = P ^ 2 := by ring
        _ ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
    nlinarith
  have hH2 : 3 * P ^ 3 * (2 * 1 * P) ≤ 6 * P ^ 4 := by ring_nf; omega
  have hH3 : 3 * (6 * P ^ 4) * P ^ 2 ≤ 36 * P ^ 7 := by
    have : P ^ 6 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
    ring_nf; omega
  have key := corner_out (n := n) (j := j) (m := m) (Lh := 1) hφ hJ0 hH1 hH2 hH3 hP7 hadm
    (mem_Qset.1 hw) (mem_Qset.1 hb)
    (mem_Qset.1 hc) hwJ hbJ hcJ hwb hwc hmin' h0 h1 le_rfl hk0 hk1 hC hE hD hB hBD hm hℓρ
  -- conclude d h ≤ (a - 1) m
  have hh := μ.Hc_nonneg D W
  have hK : 0 < (Ds - E - 1) * (B - C - 1) := mul_pos hk1 hk0
  have s1 := mul_le_mul_of_nonneg_right hd hh
  have s2 := mul_le_mul_of_nonneg_right ha hm
  have : d * μ.Hc D W * ((Ds - E - 1) * (B - C - 1)) ≤
      (a - 1) * m * ((Ds - E - 1) * (B - C - 1)) := by nlinarith
  exact le_of_mul_le_mul_right this hK

end AK
