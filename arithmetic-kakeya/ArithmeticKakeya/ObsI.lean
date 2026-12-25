import ArithmeticKakeya.ZC

/-!
# Instructions **obs** and **beta** (Part IV §3): a new observation from (S1) and row 1

From a claim (S1) at level `N ≤ n` and row 1 at level `n`, the unrestricted minimising corner
gives the scalar output, the observation and claim (C) at level `n + 4`, with the overlap
multiplier `5/2` of (S1) in place of `τ`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- (S1) provides the bound needed by the minimising corner. -/
theorem zprovZ {N : ℕ} {z1 z2 zb : ℝ} (hZ : ZC N z1 z2 zb) (hzb : 0 ≤ zb) {α ω : Type}
    [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
    {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {j : ℕ} {m : ℝ} {J0 : Finset ℚ}
    (hJ0 : J0.card ≤ j + 1) {P C0 Lh Hmax : ℕ} (hQP : Q N (j + 1) ≤ P) (hP2 : 2 ≤ P)
    (hL : 1 ≤ Lh) (hcapH : Q N (j + 1) * P ^ 2 ≤ Hmax)
    (hC0 : 3 * P * Q N (j + 1) * P * (2 * Lh * P) ≤ C0) (hPH : P ≤ Hmax) (hC0H : C0 ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m) :
    ZProv μ W A D J0 m P C0 Lh z1 z2 (5 / 2) := by
  intro w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1
  have hlam0 : l * (1 + 1 / s) ≠ 0 := mul_ne_zero hl0 (one_add_inv_ne hs0 hs1)
  have hl := ht_lam hlh hs hs0
  have hxb := hadm b (hb.trans hPH) hbJ
  have hxw := hadm w (hw.trans hPH) hwJ
  have hPg : Q N (j + 1) ≤ Hmax := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hcapH
  set ρ' := max ρ 0 with hρ'
  have hpair : ∀ t g : ℚ, ht t ≤ 3 * P * Q N (j + 1) * P * (2 * Lh * P) → ht g ≤ Q N (j + 1) →
      t ∉ J0 → g ∉ J0 → b ≠ g → b ≠ t →
      ρ' ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2) := by
    intro t g h1 h2 h3 h4 h5 h6
    refine max_le (hmin t g (h1.trans hC0) (h2.trans hQP) h3 h4 h5 h6) ?_
    exact two_pair_cap b t g (hadm t (h1.trans (hC0.trans hC0H)) h3) (hadm g (h2.trans hPg) h4)
  have hZb := hZ P hP2 (2 * Lh * P) (by nlinarith) μ W A D (j + 1) m J0 ⟨φ, hφ⟩ hJ0
    (fun t h1 h2 => hadm t (h1.trans hcapH) h2) w b (l * (1 + 1 / s)) hw hb hl hwb hlam0 hxw hxb
    ρ' (le_max_right _ _) hpair
  have e3 := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
    (fun z => (Pt A D w z.1 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D z.2, W z.1)))
  rw [e3]
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have h1 : ρ ≤ ρ' := le_max_left _ _
  nlinarith [mul_nonneg hzb hdb]

section cornerZ
variable {N n : ℕ} (hNn : N ≤ n) {z1 z2 zb Ds E a' d' : ℝ} (hZ : ZC N z1 z2 zb) (hzb : 0 ≤ zb)
  (h1 : Row1 n Ds E) (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1)
  (ha : 1 + Ds + 2 * E + Ds * z1 ≤ (a' - 1) * (Ds - E - 1))
  (hd : d' * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * z2 + 3 * E + 2))

include hNn hZ hzb h1 hE hk1 ha hd

/-- Everything the corner needs, for a graph with caps up to `Hmax ≥ 36 Lh P⁶`. -/
lemma corner_inputsZ {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {j : ℕ} {m : ℝ}
    {J : Finset ℚ} (hJ : J.card ≤ j) {Lh Hmax : ℕ} (hL : 1 ≤ Lh)
    (hH : 36 * Lh * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J → μ.Hc (Pt A D t) W ≤ m) (hm : 0 ≤ m) :
    ∀ {R : Prop},
      (∀ (P C0 : ℕ), Q n (2 * j + 6) ≤ P → 2 * P * P ≤ Hmax → 3 * P ^ 3 * (2 * Lh * P) ≤ C0 →
        3 * C0 * P ^ 2 ≤ Hmax → P ≤ Hmax → P ≤ C0 → j + 3 ≤ P → C0 = 6 * Lh * P ^ 4 →
        P = (HsN n * Q n (3 * j + 7)) ^ 16 → ZProv μ W A D (insert 0 J) m P C0 Lh z1 z2 (5 / 2) → R) → R := by
  intro R k
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4' n j
  set P := (HsN n * Q n (3 * j + 7)) ^ 16 with hPdef
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hH1, hH2, hH3, hH4, hPC, hC0, -⟩ := corner_nat hP1 hL hH
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm0 : ∀ t : ℚ, ht t ≤ Hmax → t ∉ insert 0 J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))
  have hQN : Q N (j + 1) ≤ Q n (3 * j + 7) := (Q_le_level hNn _).trans (Q_mono n (by omega))
  have hP2 : 2 ≤ P := by have := Q_ge n (2 * j + 6); omega
  have hP21 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hCH : 6 * Lh * P ^ 4 ≤ Hmax :=
    le_trans (by nlinarith : 6 * Lh * P ^ 4 ≤ 3 * (6 * Lh * P ^ 4) * P ^ 2) hH3
  have hP3 : P ^ 3 ≤ Hmax := by
    have : P ^ 3 ≤ 3 * (6 * Lh * P ^ 4) * P ^ 2 := by
      have : P ≤ 6 * Lh * P ^ 4 := hPC
      calc P ^ 3 = P * P ^ 2 := by ring
        _ ≤ 3 * (6 * Lh * P ^ 4) * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
    exact this.trans hH3
  have hcapH : Q N (j + 1) * P ^ 2 ≤ Hmax :=
    (Nat.mul_le_mul_right _ ((hQN.trans hQP))).trans (by
      calc P * P ^ 2 = P ^ 3 := by ring
        _ ≤ Hmax := hP3)
  have hC0' : 3 * P * Q N (j + 1) * P * (2 * Lh * P) ≤ 6 * Lh * P ^ 4 := by
    have := hQN.trans hQP
    calc 3 * P * Q N (j + 1) * P * (2 * Lh * P) ≤ 3 * P * P * P * (2 * Lh * P) := by gcongr
      _ ≤ 6 * Lh * P ^ 4 := hC0
  exact k P (6 * Lh * P ^ 4) hPQ hH1 hH2 hH3 hH4 hPC hjP rfl rfl
    (zprovZ hZ hzb hφ hJ0 (hQN.trans hQP) hP2 hL hcapH hC0' hH4 hCH hadm0)

/-- The new scalar output. -/
theorem out_obsI (hτ1 : Ds - E ≤ Ds * (5 / 2)) : Out (n + 4) a' d' := by
  classical
  intro α ω _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; omega)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  refine corner_inputsZ hNn hZ hzb h1 hE hk1 ha hd hφ hJ le_rfl (by omega) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP _ _ hZP => ?_)
  exact out_graph hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    le_rfl hτ1

/-- The new observation. -/
theorem obs_obsI (hτ1 : Ds - E ≤ Ds * (5 / 2)) : Obs (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap xA
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputsZ hNn hZ hzb h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K3 hK hbig) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP hC0 hPe hZP => ?_)
  have hCH : 2 * C0 * K ≤ Q (n + 4) j * K ^ 3 := by
    rw [hC0]
    rw [← hPe] at hbig
    have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
    have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
    calc 2 * (6 * (2 * K ^ 2) * P ^ 4) * K = (24 * P ^ 4) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
  exact obs_graph hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    K hK rfl hCH hτ1 xA

/-- The new claim (C). -/
theorem claimC_obsI (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * (5 / 2)) : ClaimC (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputsZ hNn hZ hzb h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K3 hK hbig) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP hC0 hPe hZP => ?_)
  have hCH : 2 * C0 * K ≤ Q (n + 4) j * K ^ 3 := by
    rw [hC0]
    rw [← hPe] at hbig
    have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
    have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
    calc 2 * (6 * (2 * K ^ 2) * P ^ 4) * K = (24 * P ^ 4) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
  exact claimC_graph hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    K hK rfl hCH hτ6

end cornerZ

end AK
