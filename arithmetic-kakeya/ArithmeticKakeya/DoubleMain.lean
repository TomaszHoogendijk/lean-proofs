import ArithmeticKakeya.DoubleStage

/-!
# **double**: `D, Z, D̃` and two sample rules give a new comparison D (Part VI, with (W2) of Part VII).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace AK
attribute [local irreducible] Q
open KT KT.FinDist

/-- The admissible triples `(w; c, b)` of height at most `F`. -/
def triples (F : ℕ) (Jx : Finset ℚ) : Finset (ℚ × ℚ × ℚ) :=
  (Qset F ×ˢ Qset F ×ˢ Qset F).filter (fun τ => τ.1 ≠ 0 ∧ τ.1 ∉ Jx ∧ τ.2.1 ≠ 0 ∧ τ.2.1 ∉ Jx ∧
    τ.2.2 ≠ 0 ∧ τ.2.2 ∉ Jx ∧ τ.2.1 ≠ τ.1 ∧ τ.2.2 ≠ τ.1)

lemma triples_ne {F : ℕ} {Jx : Finset ℚ} (hF : Jx.card + 2 ≤ F) : (triples F Jx).Nonempty := by
  classical
  obtain ⟨k, hk, hkJ⟩ := exists_nat_notMem Jx
  obtain ⟨k', hk', hk'J⟩ := exists_nat_notMem (insert ((k : ℚ) + 1) Jx)
  have hc := Finset.card_insert_le ((k : ℚ) + 1) Jx
  rw [Finset.mem_insert, not_or] at hk'J
  have ht1 : ∀ m : ℕ, m + 1 ≤ F → ht ((m : ℚ) + 1) ≤ F := fun m hm => by
    have : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this, ht_natCast' _ (by omega)]; exact hm
  refine ⟨((k : ℚ) + 1, (k' : ℚ) + 1, (k' : ℚ) + 1), ?_⟩
  simp only [triples, Finset.mem_filter, Finset.mem_product, mem_Qset]
  refine ⟨⟨ht1 k (by omega), ht1 k' (by omega), ht1 k' (by omega)⟩, by positivity, hkJ,
    by positivity, hk'J.2, by positivity, hk'J.2, hk'J.1, hk'J.1⟩

theorem dc_double {n : ℕ} {a f z1 z2 zb l c0 an bn cn ak bk ck a' f' : ℝ} (N : ℕ)
    (hD : DC n a f) (hZ : ZC n z1 z2 zb) (hDt : DC n l c0)
    (hSn : SampleRule an bn cn (HsN n)) (hSk : SampleRule ak bk ck (HsN n))
    (ha0 : 0 ≤ a) (ha1 : a < 1) (han : an < 1) (hanc : 0 ≤ 1 - an - cn) (hzb : 0 ≤ zb)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hak0 : 0 ≤ ak) (hak : ak ≤ 1) (hakc : 0 ≤ 1 - ak - ck)
    (hθ : (1 - l) * (1 - ak) / (2 / 5) ≤ 49 / 50)
    (hem : 0 < DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 1 0 0)
    (h1 : a' * DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 1 0 0 ≤
      -DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 1 0)
    (h2 : f' * DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 1 0 0 ≤
      -DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 0 1) :
    DC (n + (2 * N + 9)) a' f' := by
  intro α ω _ μ W A D j M B hg hcap hmark hBM
  classical
  obtain ⟨Jx, hJx, hcx⟩ := hcap
  obtain ⟨Hbox, hHbox⟩ : ∃ H, H = Q (n + (2 * N + 9)) j := ⟨_, rfl⟩
  have hcap' : ∀ t : ℚ, ht t ≤ Hbox → t ∉ Jx → μ.Hc (Pt A D t) W ≤ M :=
    fun t h1 h2 => hcx t (mem_Qset.2 (by rw [← hHbox]; exact h1)) h2
  obtain ⟨Hs, hHs⟩ : ∃ H, H = HsN n := ⟨_, rfl⟩
  rw [← hHs] at hSn hSk
  obtain ⟨X, hX⟩ : ∃ X, X = Q n (5 * j + 32) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X ^ 2 := ⟨_, rfl⟩
  have hXj : 5 * j + 36 ≤ X := by rw [hX]; exact Q_ge n (5 * j + 32)
  have hX36 : 36 ≤ X := by omega
  have hXY : X ≤ Y := by rw [hY]; nlinarith
  have hY4 : 32 * X ≤ Y := by rw [hY]; nlinarith
  have hHsY : Hs ≤ Y := by
    have : Q n 16 ≤ X := by rw [hX]; exact Q_mono n (by omega)
    rw [hHs]; unfold HsN; omega
  have hQjD : Q n (5 * j + 15) ≤ Y := by
    have : Q n (5 * j + 15) ≤ X := by rw [hX]; exact Q_mono n (by omega)
    omega
  have hQj : Q n j ≤ Y := by
    have : Q n j ≤ X := by rw [hX]; exact Q_mono n (by omega)
    omega
  have hQj2 : Q n (j + 2) ≤ Y := by
    have : Q n (j + 2) ≤ X := by rw [hX]; exact Q_mono n (by omega)
    omega
  -- heights of the stages
  set Fs : ℕ → ℕ := fun i => Y ^ (32 ^ i) with hFs
  have hY1 : 1 ≤ Y := by omega
  have Fmono : ∀ {i i' : ℕ}, i ≤ i' → Fs i ≤ Fs i' := fun h =>
    Nat.pow_le_pow_right hY1 (Nat.pow_le_pow_right (by norm_num) h)
  have FY : ∀ i, Y ≤ Fs i := fun i => by
    have := Fmono (Nat.zero_le i); simpa [hFs] using this
  have Fsucc : ∀ i, Fs (i + 1) = Fs i ^ 32 := fun i => by
    simp only [hFs]; rw [pow_succ, pow_mul]
  have Fsucc2 : ∀ i, Fs (i + 2) = Fs i ^ 1024 := fun i => by
    rw [Fsucc, Fsucc, ← pow_mul]
  have hYQ4 : Y ≤ Q (n + 4) j := by
    have h1 : X ^ 2 ≤ X ^ 2401 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : X ≤ Q n (16 * j + 90) := by rw [hX]; exact Q_mono n (by omega)
    have h2 : X ^ 2401 ≤ Q n (16 * j + 90) ^ 2401 := Nat.pow_le_pow_left h3 _
    rw [hY]; exact h1.trans (h2.trans (Q_four_ge n j))
  have Ftop : Fs (N + 2) ≤ Hbox := by rw [hHbox]; exact level_double n j N hYQ4
  have Fbox : ∀ i ≤ N + 2, Fs i ≤ Hbox := fun i hi => (Fmono hi).trans Ftop
  -- the successive minima
  have hne : ∀ i, (triples (Fs i) Jx).Nonempty := fun i =>
    triples_ne (by have := FY i; omega)
  set ρ : ℕ → ℝ := fun i =>
    (triples (Fs i) Jx).inf' (hne i) (fun τ => rhoT μ W A D τ.1 τ.2.1 τ.2.2 M) with hρ
  have ρle : ∀ i, ∀ τ ∈ triples (Fs i) Jx, ρ i ≤ rhoT μ W A D τ.1 τ.2.1 τ.2.2 M :=
    fun i τ hτ => Finset.inf'_le _ hτ
  have memT : ∀ {F : ℕ} {τ : ℚ × ℚ × ℚ}, τ ∈ triples F Jx → ht τ.1 ≤ F ∧ ht τ.2.1 ≤ F ∧
      ht τ.2.2 ≤ F ∧ τ.1 ≠ 0 ∧ τ.1 ∉ Jx ∧ τ.2.1 ≠ 0 ∧ τ.2.1 ∉ Jx ∧
      τ.2.2 ≠ 0 ∧ τ.2.2 ∉ Jx ∧ τ.2.1 ≠ τ.1 ∧ τ.2.2 ≠ τ.1 := fun {F τ} hτ => by
    simp only [triples, Finset.mem_filter, Finset.mem_product, mem_Qset] at hτ
    obtain ⟨⟨a1, a2, a3⟩, b1⟩ := hτ
    exact ⟨a1, a2, a3, b1⟩
  have ρnn : ∀ i ≤ N + 2, 0 ≤ ρ i := fun i hi => by
    obtain ⟨τ, hτ, e⟩ := Finset.exists_mem_eq_inf' (hne i)
      (fun τ => rhoT μ W A D τ.1 τ.2.1 τ.2.2 M)
    have m := memT hτ
    have : ρ i = rhoT μ W A D τ.1 τ.2.1 τ.2.2 M := e
    rw [this]
    exact rho_nonneg _ _ _ (hcap' _ (m.2.1.trans (Fbox i hi)) m.2.2.2.2.2.2.1)
      (hcap' _ (m.2.2.1.trans (Fbox i hi)) m.2.2.2.2.2.2.2.2.1)
  set h := μ.Hc D W with hhd
  set q := qD a f z1 z2 zb an bn cn M h (M - B) with hq
  set v := (1 - l) * (1 - ak) with hv
  -- one stage
  have stage : ∀ i ≤ N,
      T0D l c0 ak bk ck M h (M - B) ≤ A0D M B h q + v * ρ i ∧
      T0D l c0 ak bk ck M h (M - B) ≤ A1D M B h q - 2 / 5 * ρ (i + 1) + v * ρ i := by
    intro i hi
    obtain ⟨τ, hτ, e⟩ := Finset.exists_mem_eq_inf' (hne i)
      (fun τ => rhoT μ W A D τ.1 τ.2.1 τ.2.2 M)
    have eρ : ρ i = rhoT μ W A D τ.1 τ.2.1 τ.2.2 M := e
    obtain ⟨hwF, hcF, hbF, hw0, hwJ, hc0, hcJ, hb0, hbJ, hcw, hbw⟩ := memT hτ
    have hF2 : Fs i ^ 1024 ≤ Hbox := by rw [← Fsucc2]; exact Fbox (i + 2) (by omega)
    have h32 : Fs i ^ 31 ≤ Fs (i + 1) := by
      rw [Fsucc]; exact Nat.pow_le_pow_right (by have := FY i; omega) (by norm_num)
    have st := double_stage hg hD hZ hDt hSn hSk ha0 ha1 han hanc hzb hl0 hl1 hak hakc hJx
      hcap' hmark hBM hXj hY4 hXY hHsY hQjD hQj hQj2 (FY i) hF2 hwF hcF hbF hw0 hwJ hc0 hcJ
      hb0 hbJ hcw hbw (ρn := ρ (i + 1)) (fun t g ht hg t0 tJ g0 gJ tb gb => by
        refine ρle (i + 1) (τ.2.2, t, g) ?_
        simp only [triples, Finset.mem_filter, Finset.mem_product, mem_Qset]
        exact ⟨⟨hbF.trans (Fmono (Nat.le_succ i)), ht.trans h32, hg.trans h32⟩,
          hb0, hbJ, t0, tJ, g0, gJ, tb, gb⟩)
    rw [eρ]
    exact st
  -- the chain
  set θ := v / (2 / 5) with hθd
  have hvθ : v = 2 / 5 * θ := by rw [hθd]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθd, hv]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hθ1 : θ ≤ 1 := by rw [hθd, hv]; linarith
  set σ : ℕ → ℝ := fun k => ρ (N - k) with hσ
  have cN : T0D l c0 ak bk ck M h (M - B) ≤ A0D M B h q + 2 / 5 * θ * σ 0 := by
    have := (stage N le_rfl).1; rw [hvθ] at this; simpa [hσ] using this
  have cI : ∀ k < N, T0D l c0 ak bk ck M h (M - B) ≤
      A1D M B h q + 2 / 5 * θ * σ (k + 1) - 2 / 5 * σ k := by
    intro k hk
    have := (stage (N - (k + 1)) (by omega)).2
    have e : N - (k + 1) + 1 = N - k := by omega
    rw [e, hvθ] at this
    simp only [hσ]; linarith
  have cL : T0D l c0 ak bk ck M h (M - B) ≤ A1D M B h q + 2 / 5 * θ * σ N := by
    have := (stage 0 (by omega)).2
    have := ρnn 1 (by omega)
    rw [hvθ] at *
    simp only [hσ, Nat.sub_self]; linarith
  have hch := chain_final N σ hθ0 hθ1 cN cI cL
  -- the finite charge
  have hσN : σ N = ρ 0 := by simp [hσ]
  have hρ0 : 0 ≤ ρ 0 := ρnn 0 (by omega)
  have hρ2 : ρ 0 ≤ 2 * M := by
    obtain ⟨τ, hτ, e⟩ := Finset.exists_mem_eq_inf' (hne 0)
      (fun τ => rhoT μ W A D τ.1 τ.2.1 τ.2.2 M)
    have : ρ 0 = rhoT μ W A D τ.1 τ.2.1 τ.2.2 M := e
    rw [this]; exact rho_le _ _ _ _
  have hM0 : 0 ≤ M := by
    have := μ.Hc_nonneg (Pt A D 0) W; linarith
  have hθN : θ ^ N ≤ (49 / 50) ^ N := pow_le_pow_left₀ hθ0 (by rw [hθd]; exact hθ) N
  have hv1 : 2 / 5 * θ ≤ 1 := by
    rw [← hvθ, hv]; exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
  have hcharge : 2 / 5 * θ * θ ^ N * σ N ≤ 2 * (49 / 50) ^ N * M := by
    rw [hσN]
    have p1 : 0 ≤ θ ^ N := pow_nonneg hθ0 N
    have p2 : 2 / 5 * θ * θ ^ N ≤ (49 / 50) ^ N := by
      calc 2 / 5 * θ * θ ^ N ≤ 1 * θ ^ N := mul_le_mul_of_nonneg_right hv1 p1
        _ ≤ (49 / 50) ^ N := by rw [one_mul]; exact hθN
    have p3 : 0 ≤ 2 / 5 * θ * θ ^ N := mul_nonneg (by linarith) p1
    calc 2 / 5 * θ * θ ^ N * ρ 0 ≤ (49 / 50) ^ N * ρ 0 := mul_le_mul_of_nonneg_right p2 hρ0
      _ ≤ (49 / 50) ^ N * (2 * M) := mul_le_mul_of_nonneg_left hρ2 (by positivity)
      _ = 2 * (49 / 50) ^ N * M := by ring
  have hE : 0 ≤ DbE a f z1 z2 zb an bn cn l c0 ak bk ck N M h (M - B) := by
    unfold DbE
    rw [sub_sub_cancel]
    have e1 : (1 - l) * (1 - ak) / (2 / 5) = θ := by rw [hθd, hv]
    rw [e1]
    linarith
  rw [DbE_lin] at hE
  set e1 := DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 1 0 0
  set e2 := DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 1 0
  set e3 := DbE a f z1 z2 zb an bn cn l c0 ak bk ck N 0 0 1
  have hh0 : 0 ≤ h := μ.Hc_nonneg D W
  have hd0 : 0 ≤ M - B := by linarith
  have k1 := mul_le_mul_of_nonneg_left h1 hh0
  have k2 := mul_le_mul_of_nonneg_left h2 hd0
  have : (a' * h + f' * (M - B)) * e1 ≤ M * e1 := by linarith
  exact le_of_mul_le_mul_right this hem

end AK
