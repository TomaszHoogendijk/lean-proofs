import ArithmeticKakeya.CrossEnt
import ArithmeticKakeya.Shift

/-!
# The instruction **cross** (Part V §§2–3): a new **D** from **D**, **Z** and a sample rule
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AK
open KT KT.FinDist

lemma ht_natCast' (k : ℕ) (hk : 1 ≤ k) : ht (k : ℚ) = k := by
  have := ht_intCast (k : ℤ)
  simp only [Int.cast_natCast, Int.natAbs_natCast] at this
  rw [this]; exact max_eq_left hk

/-- The linear form of (R10): `m + U − y₀ − a (J₀ − y₀) − f d ≥ 0`. -/
def CrE (a f z1 z2 zb an bn cn m h d : ℝ) : ℝ :=
  let U := z1 * m - z2 * h - zb * d
  let J0 := 3 * h - 2 * m + d
  let y0 := J0 - U + (an * (h + U - J0) - bn * h + cn * U)
  m + U - y0 - a * (J0 - y0) - f * d

lemma CrE_lin (a f z1 z2 zb an bn cn m h d : ℝ) :
    CrE a f z1 z2 zb an bn cn m h d = m * CrE a f z1 z2 zb an bn cn 1 0 0 +
      h * CrE a f z1 z2 zb an bn cn 0 1 0 + d * CrE a f z1 z2 zb an bn cn 0 0 1 := by
  simp only [CrE]; ring

/-- The heights used by **cross**. -/
lemma cross_heights (n j : ℕ) :
    let Kw := j + 2
    let P1 := Q n (j + 2)
    let T := HsN n * (Kw + 1)
    let Kl := (2 * (P1 * Kw)) * (2 * (P1 * (2 * Kw * (T * HsN n))))
    Q n j * Kw ^ 2 ≤ Q (n + 4) j ∧ 3 * Kw * Q n j * Kw * Kl ≤ Q (n + 4) j ∧
      P1 ≤ Q (n + 4) j ∧ 1 ≤ Kl := by
  intro Kw P1 T Kl
  set X := Q n (16 * j + 90) with hX
  set B := 32 * X with hB
  have hX40 : 40 ≤ X := by have := Q_ge n (16 * j + 90); omega
  have hKw : Kw ≤ X := by have := Q_ge n (16 * j + 90); omega
  have hP1 : P1 ≤ X := Q_mono n (by omega)
  have hQj : Q n j ≤ X := Q_mono n (by omega)
  have hHs : HsN n ≤ B := by
    have : Q n 16 ≤ X := Q_mono n (by omega)
    unfold HsN; omega
  have hH1 : 1 ≤ HsN n := HsN_pos n
  have hXB : X ≤ B := by omega
  have hB16 : 16 ≤ B := by omega
  have hTB : T ≤ B * (B + 1) := Nat.mul_le_mul hHs (by omega)
  have hKl : Kl ≤ (2 * (B * B)) * (2 * (B * (2 * B * (B * (B + 1) * B)))) := by
    have h1 : P1 * Kw ≤ B * B := Nat.mul_le_mul (hP1.trans hXB) (hKw.trans hXB)
    have h2 : 2 * Kw * (T * HsN n) ≤ 2 * B * (B * (B + 1) * B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hKw.trans hXB)) (Nat.mul_le_mul hTB hHs)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hP1.trans hXB) h2))
  have hB1 : B + 1 ≤ 2 * B := by omega
  have hKl2 : Kl ≤ B ^ 8 := by
    refine hKl.trans ?_
    calc (2 * (B * B)) * (2 * (B * (2 * B * (B * (B + 1) * B))))
        ≤ (2 * (B * B)) * (2 * (B * (2 * B * (B * (2 * B) * B)))) := by gcongr
      _ = 16 * B ^ 7 := by ring
      _ ≤ B * B ^ 7 := Nat.mul_le_mul_right _ hB16
      _ = B ^ 8 := by ring
  have hBX : B ≤ X ^ 2 := by
    calc B = 32 * X := rfl
      _ ≤ X * X := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 2 := by ring
  have hQ4 : B ^ 13 ≤ Q (n + 4) j := by
    calc B ^ 13 ≤ (X ^ 2) ^ 13 := Nat.pow_le_pow_left hBX 13
      _ = X ^ 26 := by ring
      _ ≤ X ^ 2401 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q (n + 4) j := Q_four_ge n j
  have hB13 : ∀ k ≤ 13, B ^ k ≤ B ^ 13 := fun k hk => Nat.pow_le_pow_right (by omega) hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc Q n j * Kw ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul (hQj.trans hXB)
          (Nat.pow_le_pow_left (hKw.trans hXB) 2)
      _ = B ^ 3 := by ring
      _ ≤ Q (n + 4) j := (hB13 3 (by norm_num)).trans hQ4
  · calc 3 * Kw * Q n j * Kw * Kl ≤ B * B * B * B * B ^ 8 := by
          gcongr
          · omega
          · exact hKw.trans hXB
          · exact hQj.trans hXB
          · exact hKw.trans hXB
      _ = B ^ 12 := by ring
      _ ≤ Q (n + 4) j := (hB13 12 (by norm_num)).trans hQ4
  · exact (hP1.trans hXB).trans ((Nat.le_self_pow (by norm_num) B).trans hQ4)
  · have : 0 < P1 := Q_pos n _
    have : 0 < Kl := by positivity
    omega

/-- **cross** (Part V (R10)). -/
theorem dc_cross {n : ℕ} {a f z1 z2 zb an bn cn a' f' : ℝ}
    (hD : DC n a f) (hZ : ZC n z1 z2 zb) (hS : SampleRule an bn cn (HsN n))
    (hzb : 0 ≤ zb) (ha1 : a ≤ 1) (hcJ : 0 ≤ 1 - (1 - a) * an) (hcz : 0 ≤ (1 - a) * (1 - an - cn))
    (hem : 0 < CrE a f z1 z2 zb an bn cn 1 0 0)
    (h1 : a' * CrE a f z1 z2 zb an bn cn 1 0 0 ≤ -CrE a f z1 z2 zb an bn cn 0 1 0)
    (h2 : f' * CrE a f z1 z2 zb an bn cn 1 0 0 ≤ -CrE a f z1 z2 zb an bn cn 0 0 1) :
    DC (n + 4) a' f' := by
  classical
  intro α ω _ μ W A D j m b hg hcap hmark hbm
  have hg0 := hg
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨Jx, hJx, hcx⟩ := hcap
  obtain ⟨hH1, hH2, hP1Q, hKl1⟩ := cross_heights n j
  set Kw := j + 2 with hKwd
  set P1 := Q n (j + 2) with hP1d
  set Hs := HsN n with hHsd
  set T : ℕ := Hs * (Kw + 1) with hTd
  set Kl := (2 * (P1 * Kw)) * (2 * (P1 * (2 * Kw * (T * Hs)))) with hKld
  have hHs1 : 1 ≤ Hs := HsN_pos n
  have hQ4 : j + 4 ≤ Q (n + 4) j := Q_ge _ _
  -- an ordinary nonzero time `w`
  obtain ⟨w, hwS, hwJ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Jx) (t := (Finset.range (j + 1)).image (fun k : ℕ => ((k : ℚ) + 1))) (by
      rw [Finset.card_image_of_injective _ (fun x y hxy => by
        simp only [add_left_inj, Nat.cast_inj] at hxy; exact hxy), Finset.card_range]; omega)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hwS
  rw [Finset.mem_range] at hk
  set w : ℚ := (k : ℚ) + 1 with hwd
  have hw0 : w ≠ 0 := by rw [hwd]; positivity
  have hwh : ht w ≤ j + 1 := by
    have : w = ((k + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [this, ht_natCast' _ (by omega)]; omega
  have hwK : ht w ≤ Kw := by omega
  have hxw : μ.Hc (Pt A D w) W ≤ m := hcx w (mem_Qset.2 (by omega)) hwJ
  have hx0 : μ.Hc (Pt A D 0) W ≤ m := hmark.trans hbm
  set h := μ.Hc D W with hhd
  set d := m - b with hdd
  set U := z1 * m - z2 * h - zb * d with hUd
  set ν := three μ W A D w 0 with hν
  set Wc : (α × α) × α → ω := fun ζ => W ζ.1.2 with hWc
  -- (S1) with `ρ = 0` for the pair of lines 2, 3
  have hZl : ∀ lam : ℚ, lam ≠ 0 → ht lam ≤ Kl →
      ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2) Wc ≤ U := by
    intro lam hl0 hlK
    have e := (Hc_of_sameLaw (law_23 μ W A D (w := w) (b := 0)
      (fun z => (Pt A D w z.1 + (lam : ℝ) * D z.2, W z.1))))
    have := hZ.zero (Kw := Kw) (Kl := Kl) (by omega) hKl1 μ W A D j m Jx hg0 hJx hH1 hH2
      (fun t ht1 ht2 => hcx t (mem_Qset.2 ht1) ht2) w 0 lam hwK (by simp [ht]; omega) hlK hw0 hl0
      hxw hx0
    have hzb' : zb * d ≤ zb * (m - μ.Hc (Pt A D 0) W) :=
      mul_le_mul_of_nonneg_left (by rw [hdd]; linarith) hzb
    calc ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2) Wc
        = (two μ W A D 0).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) := e
      _ ≤ U := by rw [hUd]; linarith
  set Zf : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + D ζ.2 with hZf
  set z := ν.Hc Zf Wc with hzd
  have hzU : z ≤ U := by
    have := hZl 1 one_ne_zero (by simp [ht]; omega)
    simpa [hzd, hZf] using this
  set J := ν.Hc (fun ζ => (D ζ.1.1, Zf ζ)) Wc with hJd
  have hJ0 : 3 * h - 2 * m + d ≤ J := by
    have := three_J hφ w hw0
    rw [hJd]; simp only [hZf]; rw [this]; rw [hdd]; linarith
  have hsupp : ∀ ζ ∈ ν.s, W ζ.1.1 = W ζ.1.2 ∧ Pt A D w ζ.1.2 = A ζ.1.1 + (w : ℝ) * D ζ.1.1 :=
    fun ζ hζ => by
      obtain ⟨-, -, -, h4, -, h6, -⟩ := three_mem hζ
      exact ⟨h4, by rw [← h6]; rfl⟩
  have hD1 : ν.Hc (fun ζ => D ζ.1.1) Wc = h := by
    rw [ν.Hc_cond_congr (W' := fun ζ => W ζ.1.1) (fun p => p) (fun p => p)
      (fun ζ hζ => ((hsupp ζ hζ).1).symm) (fun ζ hζ => (hsupp ζ hζ).1)]
    exact Hc_of_sameLaw (law_s1 μ W A D (fun x => (D x, W x)))
  -- the sample rule on `(Z, T D₁)`
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  obtain ⟨η, hη0, hηH, hSr⟩ := hS ν Wc Zf (fun ζ => (T : ℝ) * D ζ.1.1)
  have hη0' : (η : ℝ) ≠ 0 := by exact_mod_cast hη0
  set c : ℚ := w + (T : ℚ) / η with hcd
  have hcw : (c : ℝ) - w = (T : ℝ) / η := by rw [hcd]; push_cast; ring
  have hcw0 : c ≠ w := by
    intro e; have : (c : ℝ) - w = 0 := by rw [e]; ring
    rw [hcw] at this; exact div_ne_zero hT0 hη0' this
  have hc0 : c ≠ 0 := by
    intro e
    have e2 : (T : ℚ) = -w * η := by
      have : w + (T : ℚ) / η = 0 := by rw [← hcd, e]
      field_simp at this; linarith
    have a1 := abs_le_ht w
    have a2 := abs_le_ht η
    have e3 : (T : ℝ) = |(w : ℝ)| * |(η : ℝ)| := by
      have : ((T : ℚ) : ℝ) = ((-w * η : ℚ) : ℝ) := by rw [e2]
      push_cast at this
      rw [← abs_mul, show (w : ℝ) * η = -(T : ℝ) by linarith, abs_neg,
        abs_of_nonneg (by positivity)]
    have e4 : |(w : ℝ)| * |(η : ℝ)| ≤ (ht w : ℝ) * (ht η : ℝ) :=
      mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have e5 : (ht w : ℝ) * (ht η : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (Hs : ℝ) :=
      mul_le_mul (by exact_mod_cast hwh) (by exact_mod_cast hηH) (by positivity) (by positivity)
    have e6 : (T : ℝ) = (Hs : ℝ) * ((j : ℝ) + 3) := by rw [hTd, hKwd]; push_cast; ring
    have e7 : (1 : ℝ) ≤ Hs := by exact_mod_cast hHs1
    push_cast at e5
    nlinarith
  -- the second sum
  set L : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 + D ζ.2 with hLd
  have hLZ : ∀ ζ ∈ ν.s, L ζ = Zf ζ + ((c : ℝ) - w) * D ζ.1.1 := fun ζ hζ => by
    simp only [hLd, hZf]; rw [(hsupp ζ hζ).2]; simp only [Pt]; ring
  have hcw' : (c : ℝ) - w ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hcw0)
  set y := ν.Hc L Wc with hyd
  have eZL : ν.Hc (fun ζ => (Zf ζ, L ζ)) Wc = J :=
    ν.Hc_congr_of_det _ (fun p => (p.1.2, p.1.2 + ((c : ℝ) - w) * p.1.1))
      (fun p => ((p.1.2 - p.1.1) / ((c : ℝ) - w), p.1.1))
      (fun ζ hζ => by simp only [hLZ ζ hζ])
      (fun ζ hζ => by simp only [hLZ ζ hζ]; refine Prod.ext ?_ rfl; field_simp; ring)
  have eLD : ν.Hc (fun ζ => (L ζ, D ζ.1.1)) Wc = J :=
    ν.Hc_congr_of_det _ (fun p => (p.1.2 + ((c : ℝ) - w) * p.1.1, p.1.1))
      (fun p => (p.1.2, p.1.1 - ((c : ℝ) - w) * p.1.2))
      (fun ζ hζ => by simp only [hLZ ζ hζ])
      (fun ζ hζ => by simp only [hLZ ζ hζ]; refine Prod.ext rfl ?_; ring)
  -- (R7)
  have eT : ν.Hc (fun ζ => (T : ℝ) * D ζ.1.1) Wc = h := by
    rw [← hD1]
    exact ν.Hc_congr_of_det _ (fun p => (T : ℝ) * p.1) (fun p => p.1 / (T : ℝ)) (fun _ _ => rfl)
      (fun _ _ => by field_simp)
  have eI1 : ν.Ic Zf (fun ζ => (T : ℝ) * D ζ.1.1) Wc = z + h - J := by
    unfold Ic
    rw [eT]
    have : ν.Hc (fun ζ => (Zf ζ, (T : ℝ) * D ζ.1.1)) Wc = J :=
      ν.Hc_congr_of_det _ (fun p => (p.1.2, (T : ℝ) * p.1.1)) (fun p => (p.1.2 / (T : ℝ), p.1.1))
        (fun _ _ => rfl) (fun _ _ => by refine Prod.ext ?_ rfl; field_simp)
    rw [this]
  have eI2 : ν.Ic Zf (fun ζ => (T : ℝ) * D ζ.1.1 + (η : ℝ) * Zf ζ) Wc = z + y - J := by
    have : ν.Ic Zf (fun ζ => (T : ℝ) * D ζ.1.1 + (η : ℝ) * Zf ζ) Wc = ν.Ic Zf L Wc := by
      refine ν.Ic_congr_of_det _ (fun p => p.1) (fun p => p.1) (fun p => p.1 / (η : ℝ))
        (fun p => (η : ℝ) * p.1) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_
      · intro ζ hζ; simp only [hLZ ζ hζ, hcw]; field_simp; ring
      · intro ζ hζ; simp only [hLZ ζ hζ, hcw]; field_simp; ring
    rw [this]; unfold Ic; rw [eZL]
  have R7 : an * (z + h - J) - bn * h + cn * z ≤ z + y - J := by
    have := hSr; rw [eI1, eI2, eT] at this; exact this
  -- (R8): caps of the first line given `L`
  set WL : (α × α) × α → ω × ℝ := fun ζ => (Wc ζ, L ζ) with hWL
  set A1 : (α × α) × α → ℝ := fun ζ => A ζ.1.1 with hA1
  set D1 : (α × α) × α → ℝ := fun ζ => D ζ.1.1 with hD1d
  have hcH : ht c ≤ 2 * Kw * (T * Hs) := by
    refine ht_add_le hwK ((ht_div _ _).trans (Nat.mul_le_mul ?_ hηH))
    rw [ht_natCast' _ (by rw [hTd]; exact Nat.mul_pos hHs1 (by omega))]
  have hpt : ∀ t : ℚ, t ≠ w → t ≠ c → ht t ≤ P1 → ∀ M' : ℝ, μ.Hc (Pt A D t) W ≤ M' →
      ν.Hc (Pt A1 D1 t) WL ≤ M' + U - y := by
    intro t htw htc htP M' hM'
    have htw' : (t : ℝ) - w ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htw)
    have htc' : (t : ℝ) - c ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htc)
    set lam : ℚ := (t - w) / (t - c) with hlam
    have hl0 : lam ≠ 0 := div_ne_zero (sub_ne_zero.2 htw) (sub_ne_zero.2 htc)
    have hlK : ht lam ≤ Kl := by
      refine (ht_div _ _).trans (Nat.mul_le_mul ((ht_sub _ _).trans ?_) ((ht_sub _ _).trans ?_))
      · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul htP hwK)
      · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul htP hcH)
    have hZ' := hZl lam hl0 hlK
    set Zl : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2 with hZld
    set κ1 : ℝ := ((c : ℝ) - w) / ((t : ℝ) - w) with hκ1
    set κ2 : ℝ := ((t : ℝ) - c) / ((t : ℝ) - w) with hκ2
    have hR8 : ∀ ζ ∈ ν.s, L ζ = κ1 * Pt A1 D1 t ζ + κ2 * Zl ζ := fun ζ hζ => by
      simp only [hLd, hZld, hA1, hD1d]
      rw [(hsupp ζ hζ).2]
      simp only [Pt, hκ1, hκ2, hlam]
      push_cast
      field_simp
      ring
    have c1 := ν.Hc_chain L (Pt A1 D1 t) Wc
    have c2 : ν.Hc (fun ζ => (L ζ, Pt A1 D1 t ζ)) Wc ≤
        ν.Hc (fun ζ => (Pt A1 D1 t ζ, Zl ζ)) Wc :=
      ν.Hc_le_of_det _ (fun p => (κ1 * p.1.1 + κ2 * p.1.2, p.1.1))
        (fun ζ hζ => by simp only [hR8 ζ hζ])
    have c3 := ν.Hc_pair_le (Pt A1 D1 t) Zl Wc
    have c4 : ν.Hc (Pt A1 D1 t) Wc = μ.Hc (Pt A D t) W := by
      rw [ν.Hc_cond_congr (W' := fun ζ => W ζ.1.1) (fun p => p) (fun p => p)
        (fun ζ hζ => ((hsupp ζ hζ).1).symm) (fun ζ hζ => (hsupp ζ hζ).1)]
      exact Hc_of_sameLaw (law_s1 μ W A D (fun x => (Pt A D t x, W x)))
    have c5 : ν.Hc (Pt A1 D1 t) WL = ν.Hc (Pt A1 D1 t) (fun ζ => (Wc ζ, L ζ)) := rfl
    rw [c5]
    linarith
  have hcL : Cap ν WL A1 D1 (Q n (j + 2)) (j + 2) (m + U - y) := by
    refine ⟨insert w (insert c Jx), ?_, fun t ht1 ht2 => ?_⟩
    · have := Finset.card_insert_le w (insert c Jx)
      have := Finset.card_insert_le c Jx
      omega
    simp only [Finset.mem_insert, not_or] at ht2
    obtain ⟨htw, htc, htJ⟩ := ht2
    exact hpt t htw htc (mem_Qset.1 ht1) m
      (hcx t (mem_Qset.2 ((mem_Qset.1 ht1).trans hP1Q)) htJ)
  have hmL : ν.Hc (Pt A1 D1 0) WL ≤ b + U - y :=
    hpt 0 (Ne.symm hw0) (Ne.symm hc0) (by simp [ht]; have := Q_pos n (j + 2); omega) b hmark
  have hgL : IsGraph ν WL A1 D1 := ⟨fun p => φ (p.1, p.2.1), fun ζ hζ => by
    obtain ⟨h1', -, -, h4, -⟩ := three_mem hζ
    simp only [hA1, hD1d, hWL, hWc]; rw [hφ _ h1', h4]⟩
  have R9 := hD ν WL A1 D1 (j + 2) (m + U - y) (b + U - y) hgL hcL hmL (by linarith)
  have eh' : ν.Hc D1 WL = J - y := by
    have := ν.Hc_chain L D1 Wc
    rw [eLD] at this
    have e : ν.Hc D1 WL = ν.Hc D1 (fun ζ => (Wc ζ, L ζ)) := rfl
    linarith
  rw [eh'] at R9
  -- (R9) + (R7) ⇒ (R10)
  have hE : 0 ≤ CrE a f z1 z2 zb an bn cn m h d := by
    have p1 := mul_le_mul_of_nonneg_left R7 (sub_nonneg.2 ha1)
    have p2 := mul_le_mul_of_nonneg_left hJ0 hcJ
    have p3 := mul_le_mul_of_nonneg_left hzU hcz
    simp only [CrE]
    rw [hUd] at p3
    nlinarith
  rw [CrE_lin] at hE
  have hh0 : 0 ≤ h := μ.Hc_nonneg _ _
  have hd0 : 0 ≤ d := by rw [hdd]; linarith
  have q1 := mul_le_mul_of_nonneg_right h1 hh0
  have q2 := mul_le_mul_of_nonneg_right h2 hd0
  refine le_of_mul_le_mul_left ?_ hem
  nlinarith

end AK
