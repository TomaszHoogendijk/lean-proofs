import ArithmeticKakeya.CornerOut
import ArithmeticKakeya.Defs2

/-!
# Claim (C) from the last ordinary round (Part I §3, (8))
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem claimC_step_partA {n : ℕ} {B C Ds E a d : ℝ} (h0 : Row0 n B C) (h1 : Row1 n Ds E)
    (hk0 : 0 < B - C - 1) (hk1 : 0 < Ds - E - 1) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ Ds)
    (hB : 0 ≤ B) (hBD : (Ds - E - 1 + 1) * (B - C - 1) ≤ B * Ds)
    (hd : d * ((Ds - E - 1) * (B - C - 1)) ≤
      (Ds - E - 1) * (B - C - 1) + (Ds * (3 + 2 * C) + (3 * E + 2) * (B - C - 1)))
    (ha : (1 + Ds + 2 * E) * (B - C - 1) + Ds * (3 + 2 * B + C) ≤
      (a - 1) * ((Ds - E - 1) * (B - C - 1)))
    (hτ6 : (6 * (Ds - E - 1) + 1) * (B - C - 1) ≤ Ds * B) :
    ClaimC (n + 1) a d := by
  classical
  intro K hK α ω _ _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  set P := Q n (2 * j + 6) with hPdef
  have hQ : Q (n + 1) j = 36 * P ^ 7 := rfl
  have hP : 2 * j + 6 + 4 ≤ P := Q_ge n (2 * j + 6)
  have hP1 : 1 ≤ P := by omega
  have hK1 : 1 ≤ K := by omega
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by
    have := Q_ge (n + 1) j
    calc j < Q (n + 1) j := by omega
      _ ≤ Q (n + 1) j * K ^ 3 := Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨J, hJ, hcJ⟩ := hcap
  set Hmax := 36 * P ^ 7 * K ^ 3 with hHmax
  set C0 := 12 * P ^ 4 * K ^ 2 with hC0
  set J0 := insert (0 : ℚ) J with hJ0def
  have hJ0 : J0.card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m := by
    intro t ht htJ
    rw [hJ0def, Finset.mem_insert, not_or] at htJ
    exact hcJ t (mem_Qset.2 (by rw [hQ]; exact ht)) htJ.2
  have p47 : P ^ 4 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p67 : P ^ 6 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p27 : P ^ 2 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p14 : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have k23 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hH1 : 2 * P * P ≤ Hmax := by
    have : P * P = P ^ 2 := by ring
    rw [hHmax]; nlinarith
  have hH2 : 3 * P ^ 3 * (2 * (2 * K ^ 2) * P) ≤ C0 := by rw [hC0]; ring_nf; omega
  have hH3 : 3 * C0 * P ^ 2 ≤ Hmax := by
    rw [hC0, hHmax]
    have : 3 * (12 * P ^ 4 * K ^ 2) * P ^ 2 = 36 * P ^ 6 * K ^ 2 := by ring
    rw [this]
    have := Nat.mul_le_mul p67 k23
    nlinarith
  have hPC : P ≤ C0 := by rw [hC0]; nlinarith
  have hCH : 2 * C0 * K ≤ Hmax := by
    rw [hC0, hHmax]
    have : 2 * (12 * P ^ 4 * K ^ 2) * K = 24 * P ^ 4 * K ^ 3 := by ring
    rw [this]
    have := Nat.mul_le_mul_right (K ^ 3) p47
    nlinarith
  have hH4 : P ≤ Hmax := hPC.trans (by rw [hC0, hHmax]; nlinarith)
  have h0J : (0 : ℚ) ∈ J0 := by rw [hJ0def]; exact Finset.mem_insert_self _ _
  have hjP : j + 3 ≤ P := by omega
  set k0 := B - C - 1 with hk0def
  have hZP : ZProv μ W A D J0 m P C0 (2 * K ^ 2) ((3 + 2 * B + C) / k0) ((3 + 2 * C) / k0)
      (B / k0) := by
    intro w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1
    have := corner_z hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin h0 hC l hl0
      hlh s hs hs0 hs1
    rw [show (3 + 2 * B + C) / k0 * m - (3 + 2 * C) / k0 * μ.Hc D W - B / k0 * ρ =
      ((3 + 2 * B + C) * m - (3 + 2 * C) * μ.Hc D W - B * ρ) / k0 by field_simp]
    rw [le_div_iff₀ hk0]
    linarith
  have ha' : 1 + Ds + 2 * E + Ds * ((3 + 2 * B + C) / k0) ≤ (a - 1) * (Ds - E - 1) := by
    rw [show 1 + Ds + 2 * E + Ds * ((3 + 2 * B + C) / k0) =
      ((1 + Ds + 2 * E) * k0 + Ds * (3 + 2 * B + C)) / k0 by field_simp, div_le_iff₀ hk0]
    linarith
  have hd' : d * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * ((3 + 2 * C) / k0) + 3 * E + 2) := by
    rw [show (Ds - E - 1) + (Ds * ((3 + 2 * C) / k0) + 3 * E + 2) =
      ((Ds - E - 1) * k0 + (Ds * (3 + 2 * C) + (3 * E + 2) * k0)) / k0 by field_simp; ring,
      le_div_iff₀ hk0]
    linarith
  have hτ6' : 6 * (Ds - E - 1) + 1 ≤ Ds * (B / k0) := by
    rw [show Ds * (B / k0) = Ds * B / k0 by ring, le_div_iff₀ hk0]; linarith
  obtain ⟨β, ν, π, N, c, h1', h2', h3', h4'⟩ :=
    claimC_graph hφ hJ0 h0J (le_refl P) hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hk1 hZP ha' hd' hm
      K hK rfl hCH hτ6'
  exact ⟨β, ν, π, N, c, h1', h2', h3', h4'⟩
end AK
