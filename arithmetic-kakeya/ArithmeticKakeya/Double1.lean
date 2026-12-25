import ArithmeticKakeya.Line1

/-!
# Part VI §3, (D3)–(D5): the first use of the mark.
Lines 1, 2 drawn over their shared point at `w̄`: `H(P_{c̄,1}, P_{0,2}) ≤ M + B − q`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AK
open KT KT.FinDist

/-- The price `Y*` of (D4). -/
def Ystar (a f z1 z2 zb M h d : ℝ) : ℝ :=
  (M + (z1 * M - z2 * h - zb * d) - a * (3 * h - 2 * M + d) - f * d) / (1 - a)

/-- The saving `q` of (D4), for a sample rule `(an, bn, cn)`. -/
def qD (a f z1 z2 zb an bn cn M h d : ℝ) : ℝ :=
  (h - bn * h + cn * M - Ystar a f z1 z2 zb M h d) / (1 - an)

theorem pair_mark {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (hg : IsGraph μ W A D) {n j : ℕ} {a f z1 z2 zb an bn cn : ℝ}
    (hD : DC n a f) (hZ : ZC n z1 z2 zb) {Hs : ℕ} (hS : SampleRule an bn cn Hs)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (han : an < 1) (hanc : 0 ≤ 1 - an - cn) (hzb : 0 ≤ zb)
    {Jx : Finset ℚ} (hJx : Jx.card ≤ j) {Hbox Kw : ℕ} (hKw : 2 ≤ Kw)
    (hb1 : Q n j * Kw ^ 2 ≤ Hbox)
    (hb2 : 3 * Kw * Q n j * Kw * (Hs * (2 * (Q n (j + 2) * Kw) * (2 * (Q n (j + 2) * Kw)))) ≤ Hbox)
    (hb3 : Q n (j + 2) ≤ Hbox) {M B : ℝ}
    (hcap : ∀ t : ℚ, ht t ≤ Hbox → t ∉ Jx → μ.Hc (Pt A D t) W ≤ M)
    (hmark : μ.Hc (Pt A D 0) W ≤ B) (hBM : B ≤ M)
    {wb cb : ℚ} (hw0 : wb ≠ 0) (hc0 : cb ≠ 0) (hwc : cb ≠ wb) (hwJ : wb ∉ Jx) (hcJ : cb ∉ Jx)
    (hwK : ht wb ≤ Kw) (hcK : ht cb ≤ Kw) :
    (two μ W A D wb).Hc (fun z => (Pt A D cb z.1, Pt A D 0 z.2)) (fun z => W z.2) ≤
      M + B - qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B) := by
  classical
  have hg0 := hg
  obtain ⟨φ, hφ⟩ := hg
  set h := μ.Hc D W with hhd
  set d := M - B with hdd
  set U := z1 * M - z2 * h - zb * d with hUd
  set ν := three μ W A D wb 0 with hν
  set Wc : (α × α) × α → ω := fun ζ => W ζ.1.2 with hWc
  have hsupp : ∀ ζ ∈ ν.s, W ζ.1.1 = W ζ.1.2 ∧ W ζ.2 = W ζ.1.2 ∧
      Pt A D 0 ζ.2 = Pt A D 0 ζ.1.2 := fun ζ hζ => by
    obtain ⟨-, -, -, h4, h5, -, h7⟩ := three_mem hζ
    exact ⟨h4, h5, h7⟩
  set C : (α × α) × α → ℝ := fun ζ => Pt A D cb ζ.1.1 with hCd
  set N : (α × α) × α → ℝ := fun ζ => D ζ.2 with hNd
  set P02 : (α × α) × α → ℝ := fun ζ => Pt A D 0 ζ.1.2 with hP02
  -- the pair of lines 1, 2
  have e12 : (two μ W A D wb).Hc (fun z => (Pt A D cb z.1, Pt A D 0 z.2)) (fun z => W z.2) =
      ν.Hc (fun ζ => (C ζ, P02 ζ)) Wc :=
    (Hc_of_sameLaw (law_12 μ W A D (w := wb) (b := 0)
      (fun z => ((Pt A D cb z.1, Pt A D 0 z.2), W z.2)))).symm
  rw [e12]
  -- marginals
  have hC : ν.Hc C Wc = μ.Hc (Pt A D cb) W := by
    rw [ν.Hc_cond_congr (W' := fun ζ => W ζ.1.1) (fun p => p) (fun p => p)
      (fun ζ hζ => ((hsupp ζ hζ).1).symm) (fun ζ hζ => (hsupp ζ hζ).1)]
    exact Hc_of_sameLaw (law_s1 μ W A D (fun x => (Pt A D cb x, W x)))
  have hN : ν.Hc N Wc = h := by
    rw [ν.Hc_cond_congr (W' := fun ζ => W ζ.2) (fun p => p) (fun p => p)
      (fun ζ hζ => ((hsupp ζ hζ).2.1).symm) (fun ζ hζ => (hsupp ζ hζ).2.1)]
    exact Hc_of_sameLaw (law_s3 μ W A D (fun x => (D x, W x)))
  have hP : ν.Hc P02 Wc = μ.Hc (Pt A D 0) W :=
    Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D 0 x, W x)))
  -- `H(C | P₀₂) = H(C | N)` (the third line is drawn through `P₀₂` alone)
  set x := ν.Ic C N Wc with hxd
  have hmk : ν.Hc C (fun ζ => (Wc ζ, P02 ζ)) = ν.Hc C (fun ζ => (Wc ζ, N ζ)) := by
    have m1 : ν.Hc C (fun ζ => ((W ζ.1.2, Pt A D 0 ζ.1.2), D ζ.2)) =
        ν.Hc C (fun ζ => (W ζ.1.2, Pt A D 0 ζ.1.2)) :=
      glue_markov1 (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D 0 x)) c)
        (fun z : α × α => Pt A D cb z.1) D
    have m2 : ν.Hc C (fun ζ => ((W ζ.1.2, Pt A D 0 ζ.1.2), D ζ.2)) =
        ν.Hc C (fun ζ => (Wc ζ, N ζ)) :=
      ν.Hc_cond_congr (fun p => ((p.1, φ (p.2, p.1) + ((0 : ℚ) : ℝ) * p.2), p.2))
        (fun p => (p.1.1, p.2))
        (fun ζ hζ => by
          obtain ⟨-, -, h3, -, h5, -, h7⟩ := three_mem hζ
          show ((W ζ.1.2, Pt A D 0 ζ.1.2), D ζ.2) =
            ((W ζ.1.2, φ (D ζ.2, W ζ.1.2) + ((0 : ℚ) : ℝ) * D ζ.2), D ζ.2)
          rw [← h7]; simp only [Pt]; rw [hφ _ h3, h5])
        (fun _ _ => rfl)
    rw [← m2, m1]
  have hpair : ν.Hc (fun ζ => (C ζ, P02 ζ)) Wc = μ.Hc (Pt A D 0) W + μ.Hc (Pt A D cb) W - x := by
    have c1 := ν.Hc_chain P02 C Wc
    have c2 : ν.Hc (fun ζ => (C ζ, P02 ζ)) Wc = ν.Hc (fun ζ => (P02 ζ, C ζ)) Wc :=
      ν.Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl)
        (fun _ _ => rfl)
    have c3 := ν.Ic_eq C N Wc
    rw [c2, c1, hP, hmk, ← hC]
    linarith
  -- the sample rule on `(C, N)`
  obtain ⟨η, hη0, hηH, hSr⟩ := hS ν Wc C N
  have hη0' : (η : ℝ) ≠ 0 := by exact_mod_cast hη0
  set ξ : ℚ := 1 / η with hξd
  have hξ0 : ξ ≠ 0 := by rw [hξd]; exact div_ne_zero one_ne_zero hη0
  have hξH : ht ξ ≤ Hs := by
    rw [hξd, one_div]; exact (ht_inv η).trans hηH
  set Lx : (α × α) × α → ℝ := fun ζ => Pt A D cb ζ.1.1 + (ξ : ℝ) * D ζ.2 with hLx
  set y := ν.Hc Lx Wc with hyd
  have hI : ν.Ic C (fun ζ => N ζ + (η : ℝ) * C ζ) Wc = y - h + x := by
    have e1 : ν.Hc (fun ζ => N ζ + (η : ℝ) * C ζ) Wc = y :=
      ν.Hc_congr_of_det _ (fun p => (η : ℝ) * p.1) (fun p => p.1 / (η : ℝ))
        (fun ζ _ => by simp only [hLx, hCd, hNd, hξd]; push_cast; field_simp; ring)
        (fun ζ _ => by simp only [hLx, hCd, hNd, hξd]; push_cast; field_simp; ring)
    have e2 : ν.Hc (fun ζ => N ζ + (η : ℝ) * C ζ) (fun ζ => (Wc ζ, C ζ)) =
        ν.Hc N (fun ζ => (Wc ζ, C ζ)) :=
      ν.Hc_congr_of_det _ (fun p => p.1 + (η : ℝ) * p.2.2) (fun p => p.1 - (η : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have e3 := ν.Ic_eq C (fun ζ => N ζ + (η : ℝ) * C ζ) Wc
    have e4 := ν.Ic_comm C (fun ζ => N ζ + (η : ℝ) * C ζ) Wc
    have e5 := ν.Ic_eq (fun ζ => N ζ + (η : ℝ) * C ζ) C Wc
    have e6 := ν.Ic_comm C N Wc
    have e7 := ν.Ic_eq N C Wc
    rw [e4, e5, e1, e2]
    rw [← hxd] at e6
    linarith
  have hsamp : an * x - bn * h + cn * μ.Hc (Pt A D cb) W ≤ y - h + x := by
    have := hSr; rw [hI, hN, hC] at this; exact this
  -- (D5): the comparison D on line 1 under `L = C + ξ N`
  set P1 := Q n (j + 2) with hP1
  set Kl := Hs * (2 * (P1 * Kw) * (2 * (P1 * Kw))) with hKl
  have hKl1 : 1 ≤ Kl := by
    have : 0 < P1 := Q_pos n _
    have : 0 < Hs * (2 * (P1 * Kw) * (2 * (P1 * Kw))) := by
      have : 1 ≤ Hs := (one_le_ht η).trans hηH
      positivity
    omega
  have hZl : ∀ r : ℚ, ht r ≤ P1 → r ≠ wb → r ≠ cb →
      ν.Hc (fun ζ => Pt A D wb ζ.1.2 + (lamR ξ wb cb r : ℝ) * D ζ.2) Wc ≤ U := by
    intro r hr hrw hrc
    have hl0 : lamR ξ wb cb r ≠ 0 :=
      mul_ne_zero hξ0 (div_ne_zero (sub_ne_zero.2 hrw) (sub_ne_zero.2 hrc))
    have hlK : ht (lamR ξ wb cb r) ≤ Kl := by
      unfold lamR
      refine (ht_mul _ _).trans (Nat.mul_le_mul hξH ((ht_div _ _).trans
        (Nat.mul_le_mul ((ht_sub _ _).trans ?_) ((ht_sub _ _).trans ?_))))
      · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hwK)
      · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hcK)
    have e := (Hc_of_sameLaw (law_23 μ W A D (w := wb) (b := 0)
      (fun z => (Pt A D wb z.1 + (lamR ξ wb cb r : ℝ) * D z.2, W z.1))))
    have hxw : μ.Hc (Pt A D wb) W ≤ M := hcap wb (hwK.trans (by
      have := Q_pos n j; nlinarith)) hwJ
    have := hZ.zero (Kw := Kw) (Kl := Kl) hKw hKl1 μ W A D j M Jx hg0 hJx hb1 hb2
      (fun t ht1 ht2 => hcap t ht1 ht2) wb 0 _ hwK (by simp [ht]; omega) hlK hw0 hl0
      hxw (hmark.trans hBM)
    have hzb' : zb * d ≤ zb * (M - μ.Hc (Pt A D 0) W) :=
      mul_le_mul_of_nonneg_left (by rw [hdd]; linarith) hzb
    calc ν.Hc (fun ζ => Pt A D wb ζ.1.2 + (lamR ξ wb cb r : ℝ) * D ζ.2) Wc
        = (two μ W A D 0).Hc (fun z => Pt A D wb z.1 + (lamR ξ wb cb r : ℝ) * D z.2)
            (fun z => W z.1) := e
      _ ≤ U := by rw [hUd]; linarith
  have hR9 := line1_D hφ hD (w := wb) (b := 0) (c := cb) (ξ := ξ) hw0 hwc hξ0 hc0 hw0
    (nD := n) (jD := j + 2) (Jexc := Jx) (by omega) (Zup := U) (M := M) (B := B)
    (fun r hr hrw hrc hrJ => ⟨hcap r (hr.trans hb3) hrJ, hZl r hr hrw hrc⟩)
    ⟨hmark, hZl 0 (by simp [ht]; have := Q_pos n (j + 2); omega) (Ne.symm hw0) (Ne.symm hc0)⟩
    hBM
  have hxw : μ.Hc (Pt A D wb) W ≤ M := hcap wb (hwK.trans (by
    have := Q_pos n j; nlinarith)) hwJ
  have hcM : μ.Hc (Pt A D cb) W ≤ M := hcap cb (hcK.trans (by
    have := Q_pos n j; nlinarith)) hcJ
  -- `y ≤ Y*`
  have hy : y ≤ Ystar a f z1 z2 zb M h d := by
    unfold Ystar
    rw [le_div_iff₀ (by linarith)]
    have hJ3 : 3 * h - 2 * M + d ≤ 3 * h - μ.Hc (Pt A D wb) W - μ.Hc (Pt A D 0) W := by
      rw [hdd]; linarith
    have := mul_le_mul_of_nonneg_left hJ3 ha0
    rw [hUd] at hR9
    simp only [hyd, hLx] at hR9 ⊢
    nlinarith
  -- (D3)
  rw [hpair]
  unfold qD
  have hpos : 0 < 1 - an := by linarith
  set s := M - μ.Hc (Pt A D cb) W with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : h - bn * h + cn * M - Ystar a f z1 z2 zb M h d ≤ (1 - an) * (x + s) := by
    have := mul_nonneg hs0 hanc
    rw [hs] at this ⊢
    nlinarith
  have : (h - bn * h + cn * M - Ystar a f z1 z2 zb M h d) / (1 - an) ≤ x + s := by
    rw [div_le_iff₀ hpos]; linarith
  rw [hs] at this
  linarith

end AK
