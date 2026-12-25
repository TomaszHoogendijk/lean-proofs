import ArithmeticKakeya.Ineq14
import ArithmeticKakeya.SampleRules

/-!
# The homogeneous sample rule (15) (Part I §4(b))

From the scalar output claim `Out n0 a d` with `1/2 ≤ p = d/(a-1) < 1`:
`K x ≤ y - H(Q) + L e` with `K = n - 2 + 1/v`, `L = n(n-1)/2 + n/v`, `v = 1 - p`,
i.e. the sample rule `(K, 1, 1)/L` at height `2·Q n0 j0·n`.
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- The constants of rule (15), written with `a, d` (`1/v = (a-1)/(a-1-d)`). -/
def homK (a d : ℝ) (n : ℕ) : ℝ := (n : ℝ) - 2 + (a - 1) / (a - 1 - d)
def homL (a d : ℝ) (n : ℕ) : ℝ := (n : ℝ) * (n - 1) / 2 + n * (a - 1) / (a - 1 - d)

lemma homL_pos {a d : ℝ} (hd : 0 ≤ d) (hda : d < a - 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < homL a d n := by
  unfold homL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < a - 1 - d := by linarith
  have h1 : 0 ≤ (n : ℝ) * (n - 1) / 2 := by
    have : (0 : ℝ) ≤ n - 1 := by linarith
    positivity
  have h2 : 0 < (n : ℝ) * (a - 1) / (a - 1 - d) := by
    have : 0 < a - 1 := by linarith
    positivity
  linarith

/-- The core inequality (15) for `n = m + 1` samples. -/
theorem hom_core {n0 : ℕ} {a d : ℝ} (hO : Out n0 a d) (hd : 0 ≤ d) (hda : d < a - 1)
    (h2d : a - 1 ≤ 2 * d) (m j0 : ℕ) (hj : m + 1 ≤ j0)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) (e : ℝ)
    (he : ∀ s : ℚ, s ≠ 0 → ht s ≤ 2 * AK.Q n0 j0 * (m + 1) →
      μ.Ic Q (fun x => Y x + (s : ℝ) * Q x) W ≤ e) :
    (a - 1 - d) * μ.Hc Q W + (d - (a - 1 - d) + (a - 1 - d) * (m + 1)) * μ.Ic Q Y W -
        (a - 1 - d) * μ.Hc Y W ≤
      ((a - 1 - d) * ((m + 1) * m / 2) + (a - 1) * (m + 1)) * e := by
  set P0 := AK.Q n0 j0 with hP0
  have hP1 : 1 ≤ P0 := by rw [hP0]; exact Q_pos n0 j0
  -- the integer bound for the stages
  have hint : ∀ c : ℤ, c ≠ 0 → |c| ≤ (m + 1 : ℕ) →
      ItrC μ Q Y W c ≤ e := by
    intro c hc hcn
    have := he (c : ℚ) (by exact_mod_cast hc) (by
      rw [ht_intCast]
      have : c.natAbs ≤ m + 1 := by
        have := hcn; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
      have h2 : m + 1 ≤ 2 * P0 * (m + 1) := by nlinarith
      omega)
    unfold ItrC; push_cast at this ⊢; exact this
  obtain ⟨β, ν, K, Wt, Wn, hm, hinv, hF⟩ := stageC_all μ Q Y W (m + 1) e hint m le_rfl
  set F := diffsC Wt K with hFdef
  set W' := fun z => (Wn z, F z) with hW'
  set D := fun z => Wt z 0 with hD
  set c0 := c0C μ Q Y W with hc0
  set HF := ν.Hc F Wn with hHF
  set m' := ((m : ℝ) + 1) * (c0 + e) - HF with hm'
  -- the cap
  set J : Finset ℚ := insert 0 ((Finset.Icc 1 m).image (fun i : ℕ => -1 / (i : ℚ))) with hJ
  have hJc : J.card ≤ j0 := by
    have h1 : J.card ≤ ((Finset.Icc 1 m).image (fun i : ℕ => -1 / (i : ℚ))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 := Finset.card_image_le (s := Finset.Icc 1 m) (f := fun i : ℕ => -1 / (i : ℚ))
    simp only [Nat.card_Icc] at h2
    omega
  have hcap : Cap ν W' K D P0 j0 m' := by
    refine ⟨J, hJc, fun t htQ htJ => ?_⟩
    have ht0 : t ≠ 0 := fun h => htJ (by rw [h]; exact Finset.mem_insert_self _ _)
    set b := t⁻¹ with hb
    have hbi : ∀ i : Fin (m + 1), b + (i : ℕ) ≠ 0 := by
      intro i h
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · rw [hi, Nat.cast_zero, add_zero, hb] at h; exact ht0 (inv_eq_zero.1 h)
      · apply htJ
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, ?_, ?_⟩)
        · simp only [Finset.mem_Icc]; omega
        · have : t⁻¹ = -((i : ℕ) : ℚ) := by rw [← hb]; linarith
          rw [show t = (t⁻¹)⁻¹ by simp, this]; field_simp
    have hbh : ∀ i : Fin (m + 1), ht (b + (i : ℕ)) ≤ 2 * P0 * (m + 1) := by
      intro i
      refine (ht_add _ _).trans ?_
      have h1 : ht b ≤ P0 := (ht_inv t).trans (mem_Qset.1 htQ)
      have h2 : ht ((i : ℕ) : ℚ) ≤ m + 1 := by
        have := ht_intCast ((i : ℕ) : ℤ)
        push_cast at this
        rw [this]
        have := i.isLt
        simp only [Int.natAbs_natCast]
        omega
      calc 2 * (ht b * ht ((i : ℕ) : ℚ)) ≤ 2 * (P0 * (m + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
        _ = 2 * P0 * (m + 1) := by ring
    -- `K + t D` and `D + b K` carry the same information
    have s1 : ν.Hc (Pt K D t) W' = ν.Hc (fun z => D z + (b : ℝ) * K z) W' := by
      refine ν.Hc_congr_of_det W' (fun p => (t : ℝ) * p.1) (fun p => (b : ℝ) * p.1)
        (fun z _ => ?_) (fun z _ => ?_)
      · simp only [Pt, hb]; push_cast
        field_simp; ring
      · simp only [Pt, hb]; push_cast
        field_simp; ring
    -- split off `F`
    set G : β → Fin (m + 1) → ℝ := fun z i => Wt z i + ((b : ℝ) + (i : ℕ)) * K z with hG
    have s2 : ν.Hc (fun z => D z + (b : ℝ) * K z) W' =
        ν.Hc (fun z => (F z, D z + (b : ℝ) * K z)) Wn - HF := by
      have := ν.Hc_chain F (fun z => D z + (b : ℝ) * K z) Wn
      rw [this, hHF]; ring
    have s3 : ν.Hc (fun z => (F z, D z + (b : ℝ) * K z)) Wn = ν.Hc G Wn := by
      refine ν.Hc_congr_of_det Wn (fun p => (fun i => p.1 i - p.1 0, p.1 0))
        (fun p i => p.1.1 i + p.1.2) (fun z _ => ?_) (fun z _ => ?_)
      · simp only [hG, hFdef, diffsC, hD, Prod.mk.injEq]
        constructor
        · funext i; simp only [diffsC, Fin.val_zero, Nat.cast_zero]; ring
        · simp
      · funext i; simp only [hG, hFdef, diffsC, hD]; ring
    have s4 : ν.Hc G Wn ≤ ((m : ℝ) + 1) * (c0 + e) := by
      refine (Hc_pi_le_sum ν Wn (m + 1) (fun i z => G z i)).trans ?_
      have : ∀ i : Fin (m + 1), ν.Hc (fun z => G z i) Wn ≤ c0 + e := by
        intro i
        have hl : ν.Hc (fun z => G z i) Wn =
            μ.Hc (fun x => Y x + ((b : ℝ) + (i : ℕ)) * Q x) W :=
          Hc_of_sameLaw ((hm i).comp (fun p => (p.1 + ((b : ℝ) + (i : ℕ)) * p.2.2, p.2.1)))
        rw [hl, Hc_translate]
        have := he (b + (i : ℕ)) (hbi i) (hbh i)
        push_cast at this
        unfold ItrC; rw [hc0]; linarith
      calc ∑ i, ν.Hc (fun z => G z i) Wn ≤ ∑ _i : Fin (m + 1), (c0 + e) :=
            Finset.sum_le_sum (fun i _ => this i)
        _ = ((m : ℝ) + 1) * (c0 + e) := by simp; ring
    rw [s1, s2, s3, hm']
    linarith
  have h14 := ineq14 hO hd hda.le ν W' K D j0 m' hcap
  -- the identities
  set ω' := ν.Hc K (fun z => (D z, W' z)) with hω'
  set a0 := μ.Hc Q (fun x => (W x, Y x)) with ha0
  have hω'le : ω' ≤ a0 := by
    have h1 : ω' ≤ ν.Hc K (fun z => (Wn z, D z)) :=
      ν.Hc_anti (fun w => (w.2.1, w.1)) (fun _ _ => rfl)
    have h2 : ν.Hc K (fun z => (Wn z, D z)) = a0 :=
      Hc_of_sameLaw ((hm 0).comp (fun p => (p.2.2, (p.2.1, p.1))))
    linarith
  have hJt : ν.Hc D W' + ω' = μ.Hc Q W + ((m : ℝ) + 1) * c0 - HF := by
    have c1 := ν.Hc_chain D K W'
    have c2 : ν.Hc K (fun z => (W' z, D z)) = ω' :=
      (ν.Hc_cond_congr (X := K) (W := fun z => (D z, W' z)) (W' := fun z => (W' z, D z))
        (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ _ => rfl)).symm
    have c3 := ν.Hc_chain F (fun z => (D z, K z)) Wn
    have c4 : ν.Hc (fun z => (F z, (D z, K z))) Wn = ν.Hc (fun z => (K z, Wt z)) Wn := by
      refine ν.Hc_congr_of_det Wn
        (fun p => (fun i => p.1.2 i - p.1.2 0 + ((i : ℕ) : ℝ) * p.1.1, (p.1.2 0, p.1.1)))
        (fun p => (p.1.2.2, fun i => p.1.1 i + p.1.2.1 - ((i : ℕ) : ℝ) * p.1.2.2))
        (fun z _ => rfl) (fun z _ => ?_)
      simp only [hFdef, diffsC, hD, Prod.mk.injEq, true_and]
      funext i; ring
    have c5 := ν.Hc_chain K Wt Wn
    have c6 : ν.Hc K Wn = μ.Hc Q W :=
      Hc_of_sameLaw ((hm 0).comp (fun p => (p.2.2, p.2.1)))
    have : ν.Hc Wt (fun z => (Wn z, K z)) = ((m : ℝ) + 1) * c0 := by rw [hinv, hc0]
    linarith
  -- algebra
  have hc0' : c0 = μ.Hc Y W - μ.Ic Q Y W := by
    have := μ.Ic_eq Y Q W; rw [μ.Ic_comm] at this; rw [hc0]; unfold c0C; linarith
  have ha0' : a0 = μ.Hc Q W - μ.Ic Q Y W := by
    have := μ.Ic_eq Q Y W; rw [ha0]; linarith
  set v' := a - 1 - d with hv'
  have hv0 : 0 < v' := by rw [hv']; linarith
  have hdv : 0 ≤ d - v' := by rw [hv']; linarith
  have hprod : 0 ≤ (d - v') * (a0 - ω') := mul_nonneg hdv (by linarith)
  have hFv : v' * ((m : ℝ) * μ.Hc Y W - ((m + 1) * m / 2 : ℝ) * e) ≤ v' * HF :=
    mul_le_mul_of_nonneg_left (by rw [hHF]; exact_mod_cast hF) hv0.le
  have hD' : ν.Hc D W' = μ.Hc Q W + ((m : ℝ) + 1) * c0 - HF - ω' := by linarith
  rw [hD', hm'] at h14
  have ha1 : a - 1 = d + v' := by rw [hv']; ring
  rw [ha1] at h14 ⊢
  rw [hc0'] at h14
  rw [ha0'] at hprod
  nlinarith [hprod, hFv, h14]

/-- **The homogeneous sample rule (15)** with `n = m + 1` samples, as a rule (D). -/
theorem sampleRule_hom {n0 : ℕ} {a d : ℝ} (hO : Out n0 a d) (hd : 0 ≤ d) (hda : d < a - 1)
    (h2d : a - 1 ≤ 2 * d) (m j0 : ℕ) (hj : m + 1 ≤ j0) :
    SampleRule (homK a d (m + 1) / homL a d (m + 1)) (1 / homL a d (m + 1))
      (1 / homL a d (m + 1)) (2 * AK.Q n0 j0 * (m + 1)) := by
  intro α ω _ μ W Q Y
  classical
  set Hs := 2 * AK.Q n0 j0 * (m + 1) with hHs
  set T : Finset ℚ := (Qset Hs).erase 0 with hT
  have h1 : 1 ≤ Hs := by
    have := Q_pos n0 j0
    rw [hHs]; nlinarith
  have hne : T.Nonempty := ⟨1, by
    rw [hT, Finset.mem_erase, mem_Qset]; exact ⟨one_ne_zero, by simp [ht]; omega⟩⟩
  obtain ⟨η, hηT, hmax⟩ := T.exists_max_image
    (fun s : ℚ => μ.Ic Q (fun x => Y x + (s : ℝ) * Q x) W) hne
  rw [hT, Finset.mem_erase, mem_Qset] at hηT
  refine ⟨η, hηT.1, hηT.2, ?_⟩
  have core := hom_core hO hd hda h2d m j0 hj μ W Q Y _ (fun s hs0 hs => hmax s (by
    rw [hT, Finset.mem_erase, mem_Qset]; exact ⟨hs0, hs⟩))
  set e := μ.Ic Q (fun x => Y x + (η : ℝ) * Q x) W
  have hL := homL_pos hd hda (Nat.succ_pos m)
  have hv : 0 < a - 1 - d := by linarith
  set x := μ.Ic Q Y W
  set y := μ.Hc Y W
  set hq := μ.Hc Q W
  have key : homK a d (m + 1) * x - y + hq ≤ homL a d (m + 1) * e := by
    have e1 : homL a d (m + 1) * e - (homK a d (m + 1) * x - y + hq) =
        ((((a - 1 - d) * ((m + 1) * m / 2) + (a - 1) * (m + 1)) * e) -
          ((a - 1 - d) * hq + (d - (a - 1 - d) + (a - 1 - d) * (m + 1)) * x -
            (a - 1 - d) * y)) / (a - 1 - d) := by
      unfold homK homL
      push_cast
      field_simp
      ring
    have : 0 ≤ homL a d (m + 1) * e - (homK a d (m + 1) * x - y + hq) := by
      rw [e1]; exact div_nonneg (by linarith) hv.le
    linarith
  have e2 : homK a d (m + 1) / homL a d (m + 1) * x - 1 / homL a d (m + 1) * y +
      1 / homL a d (m + 1) * hq = (homK a d (m + 1) * x - y + hq) / homL a d (m + 1) := by
    field_simp
  rw [e2, div_le_iff₀ hL]
  linarith

end AK
