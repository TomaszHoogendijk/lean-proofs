import ArithmeticKakeya.CornerR
import ArithmeticKakeya.ObsI

/-!
# Claim (C5) of Part III §3: the inner corner priced with the direction row

`RetC n sm su sw`: for an inner graph `(A, D)` of point cap `m` and an outer law `(X_o, Y_o)`
whose `X_o` has the law of `D`, with ordinary cap `m_o`, a fourth line `N` over a point `C = P_c`
satisfies `H(N + α C) ≤ u + S - m - 6 I(D; N)` with
`S = sm m - su u + sw w_o`, `w_o = m_o - (H(Y_o) - u)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- Claim (C5) of Part III §3 at level `n`. -/
def RetC (n : ℕ) (sm su sw : ℝ) : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ {α αo ω : Type} [DecidableEq α] [DecidableEq ω] (μ : FinDist α)
    (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ) (μo : FinDist αo) (Wo : αo → ω) (Xo Yo : αo → ℝ)
    (mo : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j * K ^ 3) j m →
    IsGraph μo Wo Xo Yo → Cap μo Wo Xo Yo (Q n j) j mo →
    SameLaw μo (fun x => (Wo x, Xo x)) μ (fun x => (W x, D x)) →
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      Cap μ W (Pt A D c) D K (j + 1) m ∧
      ∀ al ∈ Qset (2 * K ^ 2), al ≠ 0 →
        ν.Hc (fun y => N y + (al : ℝ) * Pt A D c (π y)) (fun y => W (π y)) ≤
          μ.Hc D W + (sm * m - su * μ.Hc D W + sw * (mo - (μo.Hc Yo Wo - μ.Hc D W))) - m -
            6 * ν.Ic (fun y => D (π y)) N (fun y => W (π y))

theorem claimR_graph {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
    {P Hmax C0 : ℕ} (K : ℕ) (hK : 2 ≤ K) (hPQ : Q n (2 * j + 6) ≤ P)
    (hH1 : 2 * P * P ≤ Hmax) (hH2 : 3 * P ^ 3 * (2 * (2 * K ^ 2) * P) ≤ C0)
    (hH3 : 3 * C0 * P ^ 2 ≤ Hmax) (hH4 : P ≤ Hmax) (hPC : P ≤ C0) (hjP : j + 3 ≤ P)
    (hCH : 2 * C0 * K ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
    {Z1 Z2 τ : ℝ} (hZP : ZProv μ W A D J0 m P C0 (2 * K ^ 2) Z1 Z2 τ)
    {f g sm su sw : ℝ} (h0 : Row0 n f g) (hg1 : 0 ≤ 1 + g) (hk : 0 < f - 1 - g)
    (hsm : f + f * Z1 + 2 * (1 + g) + (f - 1 - g) ≤ sm * (f - 1 - g))
    (hsu : su * (f - 1 - g) ≤ (f - 1 - g) + (f * Z2 + 3 * (1 + g)))
    (hsw : sw * (f - 1 - g) = 1) (hτ6 : 6 * (f - 1 - g) ≤ f * τ) (hm : 0 ≤ m)
    {αo : Type} {μo : FinDist αo} {Wo : αo → ω} {Xo Yo : αo → ℝ} {Po jo : ℕ} {mo : ℝ}
    (hgO : IsGraph μo Wo Xo Yo) (hcO : Cap μo Wo Xo Yo Po jo mo)
    (hPo : Q n (2 * j + 6) ≤ Po) (hjo : jo ≤ 2 * j + 6)
    (hlawO : SameLaw μo (fun x => (Wo x, Xo x)) μ (fun x => (W x, D x))) :
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      Cap μ W (Pt A D c) D K (j + 1) m ∧
      ∀ al ∈ Qset (2 * K ^ 2), al ≠ 0 →
        ν.Hc (fun y => N y + (al : ℝ) * Pt A D c (π y)) (fun y => W (π y)) ≤
          μ.Hc D W + (sm * m - su * μ.Hc D W + sw * (mo - (μo.Hc Yo Wo - μ.Hc D W))) - m -
            6 * ν.Ic (fun y => D (π y)) N (fun y => W (π y)) := by
  have hCH' : C0 ≤ Hmax := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨w, c, b, ρ, hw, hb, hc, hwJ, hbJ, hcJ, hwb, hwc, hmin, hℓρ⟩ :=
    exists_corner hφ (P := P) (C0 := C0) (J0 := J0) (by omega) hPC
      (fun t ht htJ => hadm t (ht.trans hCH') htJ)
  refine ⟨_, four μ W A D w b c, Prod.snd, fun ξ => D ξ.1.2, c,
    sameLaw_glue_snd (fun x => x), ?_, ?_, ?_⟩
  · refine SameLaw.congr_left (X := fun ξ => (W ξ.1.2, D ξ.1.2)) ?_ ?_
    · exact (sameLaw_glue_fst (fun ζ : (α × α) × α => (W ζ.2, D ζ.2))).trans
        (law_s3 μ W A D (fun x => (W x, D x)))
    · intro ξ hξ
      obtain ⟨h1, h2, h3, h4⟩ := four_mem hξ
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := three_mem h1
      simp only [← h3, g4, g5]
  · refine ⟨J0.image (fun v => v - c), Finset.card_image_le.trans hJ0, fun t htK htJ => ?_⟩
    have e : Pt (Pt A D c) D t = Pt A D (c + t) := by
      funext x; simp only [Pt]; push_cast; ring
    rw [e]
    refine hadm _ ((ht_add_le hc (mem_Qset.1 htK)).trans hCH) (fun h => htJ ?_)
    exact Finset.mem_image.2 ⟨c + t, h, by ring⟩
  intro al hal hal0
  set ν := four μ W A D w b c with hν
  have mem := fun ξ (hξ : ξ ∈ ν.s) => four_mem hξ
  set h := μ.Hc D W with hh
  set l : ℚ := 1 / al with hl
  have hl0 : l ≠ 0 := one_div_ne_zero hal0
  have hlh : ht l ≤ 2 * K ^ 2 := by
    rw [hl, one_div]; exact (ht_inv al).trans (mem_Qset.1 hal)
  have SA := corner_yR hφ hJ0 hPQ hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc h0 hg1
    hgO hcO hPo hjo hlawO l hl0 hlh (Z1 * m - Z2 * h - τ * ρ)
    (fun s hs hs0 hs1 => hZP w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1)
  set L : ((α × α) × α) → ℝ := fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2 with hL
  set y := (three μ W A D w b).Hc L (fun ζ => W ζ.1.2) with hy
  set ℓ := (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
    with hℓ
  have hal' : (al : ℝ) ≠ 0 := by exact_mod_cast hal0
  have W0 : ∀ ξ ∈ ν.s, W ξ.2 = W ξ.1.1.2 := fun ξ hξ => by
    obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
    rw [← h3, (three_mem h1).2.2.2.1]
  have E1 : ν.Hc (fun ξ => D ξ.1.2 + (al : ℝ) * Pt A D c ξ.2) (fun ξ => W ξ.2) =
      ν.Hc (fun ξ => L ξ.1) (fun ξ => W ξ.2) :=
    ν.Hc_congr_of_det _ (fun p => (al : ℝ) * p.1) (fun p => p.1 / (al : ℝ))
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [hL, hl, ← h4]; push_cast; field_simp; ring)
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [hL, hl, ← h4]; push_cast; field_simp; ring)
  have E4 : ν.Hc (fun ξ => L ξ.1) (fun ξ => W ξ.2) = y := by
    rw [hy, ← Hc_of_sameLaw (sameLaw_glue_fst
      (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) (fun ζ => (L ζ, W ζ.1.2)))]
    exact ν.Hc_cond_congr id id (fun ξ hξ => W0 ξ hξ) (fun ξ hξ => (W0 ξ hξ).symm)
  have E9 : ν.Ic (fun ξ => D ξ.2) (fun ξ => D ξ.1.2) (fun ξ => W ξ.2) = ℓ := four_ell hφ w b c
  show ν.Hc (fun ξ => D ξ.1.2 + (al : ℝ) * Pt A D c ξ.2) (fun ξ => W ξ.2) ≤
    h + (sm * m - su * h + sw * (mo - (μo.Hc Yo Wo - h))) - m -
      6 * ν.Ic (fun ξ => D ξ.2) (fun ξ => D ξ.1.2) (fun ξ => W ξ.2)
  rw [E1, E4, E9]
  have hℓ0 : 0 ≤ ℓ := Ic_nonneg _ _ _ _
  have hρ0 : 0 ≤ ρ := hℓ0.trans hℓρ
  have hh0 : 0 ≤ h := μ.Hc_nonneg D W
  set k := f - 1 - g with hkd
  set wo := mo - (μo.Hc Yo Wo - h) with hwo
  have S4 : 6 * k * ℓ ≤ f * τ * ρ :=
    (mul_le_mul_of_nonneg_left hℓρ (by linarith)).trans (mul_le_mul_of_nonneg_right hτ6 hρ0)
  have s1 := mul_le_mul_of_nonneg_right hsm hm
  have s2 := mul_le_mul_of_nonneg_right hsu hh0
  have s3 : sw * wo * k = wo := by rw [mul_right_comm, hsw, one_mul]
  have fin : (y + 6 * ℓ) * k ≤ (h + (sm * m - su * h + sw * wo) - m) * k := by
    have e : (h + (sm * m - su * h + sw * wo) - m) * k =
        h * k + sm * k * m - su * k * h + sw * wo * k - m * k := by ring
    rw [e, s3]
    nlinarith
  have := le_of_mul_le_mul_right fin hk
  linarith

end AK

namespace AK
open KT KT.FinDist

/-- `corner_inputsZ` without the row-1 hypotheses. -/
lemma corner_inputsZ0 {N n : ℕ} (hNn : N ≤ n) {z1 z2 zb : ℝ} (hZ : ZC N z1 z2 zb) (hzb : 0 ≤ zb)
    {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {j : ℕ} {m : ℝ}
    {J : Finset ℚ} (hJ : J.card ≤ j) {Lh Hmax : ℕ} (hL : 1 ≤ Lh)
    (hH : 36 * Lh * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J → μ.Hc (Pt A D t) W ≤ m) :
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
  have hCH : 6 * Lh * P ^ 4 ≤ Hmax :=
    le_trans (by nlinarith : 6 * Lh * P ^ 4 ≤ 3 * (6 * Lh * P ^ 4) * P ^ 2) hH3
  exact k P (6 * Lh * P ^ 4) hPQ hH1 hH2 hH3 hH4 hPC hjP rfl rfl
    (zprovZ hZ hzb hφ hJ0 (hQN.trans hQP) hP2 hL hcapH hC0' hH4 hCH hadm0)

/-- (C5) at level `n + 4` from (S1) at a level `N ≤ n` and row 0 at level `n`. -/
theorem retC_step {N n : ℕ} (hNn : N ≤ n) {z1 z2 zb f g sm su sw : ℝ} (hZ : ZC N z1 z2 zb)
    (hzb : 0 ≤ zb) (h0 : Row0 n f g) (hg1 : 0 ≤ 1 + g) (hk : 0 < f - 1 - g)
    (hsm : f + f * z1 + 2 * (1 + g) + (f - 1 - g) ≤ sm * (f - 1 - g))
    (hsu : su * (f - 1 - g) ≤ (f - 1 - g) + (f * z2 + 3 * (1 + g)))
    (hsw : sw * (f - 1 - g) = 1) (hτ6 : 6 * (f - 1 - g) ≤ f * (5 / 2)) :
    RetC (n + 4) sm su sw := by
  intro K hK α αo ω _ _ μ W A D j m μo Wo Xo Yo mo hg hcap hgO hcO hlawO
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨hPQ0, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hPo : Q n (2 * j + 6) ≤ Q (n + 4) j := by
    have : (HsN n * Q n (3 * j + 7)) ^ 16 ≤ ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 :=
      Nat.le_self_pow (by norm_num) _
    omega
  refine corner_inputsZ0 hNn hZ hzb hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K3 hK hbig) hadm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP hC0 hPe hZP => ?_)
  have hCH : 2 * C0 * K ≤ Q (n + 4) j * K ^ 3 := by
    rw [hC0]
    rw [← hPe] at hbig
    have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
    have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
    calc 2 * (6 * (2 * K ^ 2) * P ^ 4) * K = (24 * P ^ 4) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
  exact claimR_graph hφ hJ0 K hK hPQ hH1 hH2 hH3 hH4 hPC hjP hCH
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) hZP h0 hg1 hk hsm hsu
    hsw hτ6 hm hgO hcO hPo (by omega) hlawO

end AK
