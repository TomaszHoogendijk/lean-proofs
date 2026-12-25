import ArithmeticKakeya.Mid

/-!
# Part VI §5, (D8)–(D10): the lower comparison for a selected triple `(w; c, b)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace AK
open KT KT.FinDist

/-- `ρ = 2M − H(P_{c,1}, P_{b,2})` for two lines through the point at `w`. -/
def rhoT {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)
    (w c b : ℚ) (M : ℝ) : ℝ :=
  2 * M - (two μ W A D w).Hc (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.1)

/-- The left side `T₀` of (D10), for `D̃ = (l, c₀)` and the sample rule `(ak, bk, ck)`. -/
def T0D (l c0 ak bk ck M h d : ℝ) : ℝ :=
  l * (3 * h - 2 * M) + (1 - l) * (h - bk * h + ck * M) + c0 * d - M

lemma preim_ok {ξ w c r lam : ℚ} (hξ : ξ ≠ 0) (hcw : c ≠ w) (hrc : r ≠ c)
    (h : lamR ξ w c r = lam) : (lam * c - ξ * w) / (lam - ξ) = r := by
  subst h
  unfold lamR
  have h1 : r - c ≠ 0 := sub_ne_zero.2 hrc
  have h2 : c - w ≠ 0 := sub_ne_zero.2 hcw
  have h3 : ξ * ((r - w) / (r - c)) - ξ = ξ * (c - w) / (r - c) := by field_simp; ring
  rw [h3]
  have h4 : ξ * ((r - w) / (r - c)) * c - ξ * w = ξ * r * (c - w) / (r - c) := by
    field_simp; ring
  rw [h4]
  field_simp

theorem stage_lower {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (hg : IsGraph μ W A D) {nD jD : ℕ} {l c0 ak bk ck : ℝ} (hDt : DC nD l c0)
    {Hs : ℕ} (hS : SampleRule ak bk ck Hs)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hak : ak ≤ 1) (hakc : 0 ≤ 1 - ak - ck)
    {Jx : Finset ℚ} {Hbox Kw Klam T : ℕ} (hT1 : 1 ≤ T) {Bad : Finset ℚ}
    (hJe : Jx.card + Bad.card + 2 ≤ jD) (hQb : Q nD jD ≤ Hbox)
    (hKl : T * Hs * (2 * (Q nD jD * Kw) * (2 * (Q nD jD * Kw))) ≤ Klam) {M B Zup : ℝ}
    (hcap : ∀ t : ℚ, ht t ≤ Hbox → t ∉ Jx → μ.Hc (Pt A D t) W ≤ M)
    (hmark : μ.Hc (Pt A D 0) W ≤ B) (hBM : B ≤ M)
    {w c b : ℚ} (hw0 : w ≠ 0) (hc0 : c ≠ 0) (hcw : c ≠ w) (hwb : w ≠ b)
    (hwJ : ht w ≤ Hbox ∧ w ∉ Jx) (hbJ : ht b ≤ Hbox ∧ b ∉ Jx) (hcJ : ht c ≤ Hbox ∧ c ∉ Jx)
    (hwK : ht w ≤ Kw) (hcK : ht c ≤ Kw)
    (hT : ∀ η : ℚ, η ≠ 0 → ht η ≤ Hs → lamR ((T : ℚ) / η) w c 0 ∉ Bad)
    (hZ : ∀ lam : ℚ, lam ∉ Bad → ht lam ≤ Klam →
      (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤ Zup) :
    T0D l c0 ak bk ck M (μ.Hc D W) (M - B) ≤ Zup + (1 - l) * (1 - ak) * rhoT μ W A D w c b M := by
  classical
  have hg0 := hg
  obtain ⟨φ, hφ⟩ := hg
  set h := μ.Hc D W with hhd
  set ν := three μ W A D w b with hν
  set Wc : (α × α) × α → ω := fun ζ => W ζ.1.2 with hWc
  have hsupp : ∀ ζ ∈ ν.s, W ζ.1.1 = W ζ.1.2 ∧ W ζ.2 = W ζ.1.2 := fun ζ hζ => by
    obtain ⟨-, -, -, h4, h5, -, -⟩ := three_mem hζ
    exact ⟨h4, h5⟩
  have hT0 : (T : ℝ) ≠ 0 := by have : (0 : ℝ) < T := by exact_mod_cast hT1
                               exact this.ne'
  set C : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 with hCd
  set N : (α × α) × α → ℝ := fun ζ => (T : ℝ) * D ζ.2 with hNd
  set Pb2 : (α × α) × α → ℝ := fun ζ => Pt A D b ζ.1.2 with hPb2
  -- `ρ` read on the three lines
  have e12 : (two μ W A D w).Hc (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.1) =
      ν.Hc (fun ζ => (C ζ, Pb2 ζ)) Wc := by
    have q0 : (two μ W A D w).Hc (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.1) =
        (two μ W A D w).Hc (fun z => (Pt A D c z.1, Pt A D b z.2)) (fun z => W z.2) :=
      (two μ W A D w).Hc_cond_congr (fun p => p) (fun p => p)
        (fun z hz => (two_mem μ W A D hz).2.2.1) (fun z hz => ((two_mem μ W A D hz).2.2.1).symm)
    rw [q0]
    exact (Hc_of_sameLaw (law_12 μ W A D (w := w) (b := b)
      (fun z => ((Pt A D c z.1, Pt A D b z.2), W z.2)))).symm
  have hC : ν.Hc C Wc = μ.Hc (Pt A D c) W := by
    rw [ν.Hc_cond_congr (W' := fun ζ => W ζ.1.1) (fun p => p) (fun p => p)
      (fun ζ hζ => ((hsupp ζ hζ).1).symm) (fun ζ hζ => (hsupp ζ hζ).1)]
    exact Hc_of_sameLaw (law_s1 μ W A D (fun x => (Pt A D c x, W x)))
  have hN : ν.Hc N Wc = h := by
    have e : ν.Hc N Wc = ν.Hc (fun ζ => D ζ.2) Wc :=
      ν.Hc_congr_of_det _ (fun p => (T : ℝ) * p.1) (fun p => p.1 / (T : ℝ)) (fun _ _ => rfl)
        (fun _ _ => by simp only [hNd]; field_simp)
    rw [e, ν.Hc_cond_congr (W' := fun ζ => W ζ.2) (fun p => p) (fun p => p)
      (fun ζ hζ => ((hsupp ζ hζ).2).symm) (fun ζ hζ => (hsupp ζ hζ).2)]
    exact Hc_of_sameLaw (law_s3 μ W A D (fun x => (D x, W x)))
  have hP : ν.Hc Pb2 Wc = μ.Hc (Pt A D b) W :=
    Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D b x, W x)))
  set x := ν.Ic C N Wc with hxd
  have hmk : ν.Hc C (fun ζ => (Wc ζ, Pb2 ζ)) = ν.Hc C (fun ζ => (Wc ζ, N ζ)) := by
    have m1 : ν.Hc C (fun ζ => ((W ζ.1.2, Pt A D b ζ.1.2), D ζ.2)) =
        ν.Hc C (fun ζ => (W ζ.1.2, Pt A D b ζ.1.2)) :=
      glue_markov1 (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c)
        (fun z : α × α => Pt A D c z.1) D
    have m2 : ν.Hc C (fun ζ => ((W ζ.1.2, Pt A D b ζ.1.2), D ζ.2)) =
        ν.Hc C (fun ζ => (Wc ζ, N ζ)) :=
      ν.Hc_cond_congr (fun p => ((p.1, φ (p.2 / (T : ℝ), p.1) + (b : ℝ) * (p.2 / (T : ℝ))),
          p.2 / (T : ℝ)))
        (fun p => (p.1.1, (T : ℝ) * p.2))
        (fun ζ hζ => by
          obtain ⟨-, -, h3, -, h5, -, h7⟩ := three_mem hζ
          have eT : (T : ℝ) * D ζ.2 / (T : ℝ) = D ζ.2 := by field_simp
          show ((W ζ.1.2, Pt A D b ζ.1.2), D ζ.2) =
            ((W ζ.1.2, φ ((T : ℝ) * D ζ.2 / (T : ℝ), W ζ.1.2) +
              (b : ℝ) * ((T : ℝ) * D ζ.2 / (T : ℝ))), (T : ℝ) * D ζ.2 / (T : ℝ))
          rw [eT, ← h7]; simp only [Pt]; rw [hφ _ h3, h5])
        (fun _ _ => rfl)
    rw [← m2, m1]
  have hpair : ν.Hc (fun ζ => (C ζ, Pb2 ζ)) Wc = μ.Hc (Pt A D b) W + μ.Hc (Pt A D c) W - x := by
    have c1 := ν.Hc_chain Pb2 C Wc
    have c2 : ν.Hc (fun ζ => (C ζ, Pb2 ζ)) Wc = ν.Hc (fun ζ => (Pb2 ζ, C ζ)) Wc :=
      ν.Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl)
        (fun _ _ => rfl)
    have c3 := ν.Ic_eq C N Wc
    rw [c2, c1, hP, hmk, ← hC]
    linarith
  -- the sample rule on `(C, T N)`
  obtain ⟨η, hη0, hηH, hSr⟩ := hS ν Wc C N
  have hη0' : (η : ℝ) ≠ 0 := by exact_mod_cast hη0
  set ξ : ℚ := (T : ℚ) / η with hξd
  have hξ0 : ξ ≠ 0 := div_ne_zero (by exact_mod_cast hT0) hη0
  set Lx : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 + (ξ : ℝ) * D ζ.2 with hLx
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
  have hsamp : ak * x - bk * h + ck * μ.Hc (Pt A D c) W ≤ y - h + x := by
    have := hSr; rw [hI, hN, hC] at this; exact this
  -- the comparison `D̃` on line 1 under `L`
  set Pre : Finset ℚ := Bad.image (fun lam => (lam * c - ξ * w) / (lam - ξ)) with hPre
  have hnotBad : ∀ r : ℚ, r ≠ c → r ∉ Pre → lamR ξ w c r ∉ Bad := by
    intro r hrc hr hB
    apply hr
    exact Finset.mem_image.2 ⟨_, hB, preim_ok hξ0 hcw hrc rfl⟩
  have hξH : ht ξ ≤ T * Hs := by
    rw [hξd]
    refine (ht_div _ _).trans (Nat.mul_le_mul ?_ hηH)
    rw [ht_natCast' _ hT1]
  have hlK : ∀ r : ℚ, ht r ≤ Q nD jD → ht (lamR ξ w c r) ≤ Klam := by
    intro r hr
    unfold lamR
    refine le_trans ?_ hKl
    refine (ht_mul _ _).trans (Nat.mul_le_mul hξH ((ht_div _ _).trans
      (Nat.mul_le_mul ((ht_sub _ _).trans ?_) ((ht_sub _ _).trans ?_))))
    · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hwK)
    · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hcK)
  have hZ3 : ∀ lam : ℚ, lam ∉ Bad → ht lam ≤ Klam →
      ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2) (fun ζ => W ζ.1.2) ≤ Zup := by
    intro lam h1 h2
    have e := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
      (fun z => (Pt A D w z.1 + (lam : ℝ) * D z.2, W z.1)))
    exact e.trans_le (hZ lam h1 h2)
  have hcJe : (Jx ∪ Pre).card + 2 ≤ jD := by
    have := Finset.card_union_le Jx Pre
    have : Pre.card ≤ Bad.card := Finset.card_image_le
    omega
  have hQ1 : 1 ≤ Q nD jD := Q_pos nD jD
  have hR9 := line1_D hφ hDt (w := w) (b := b) (c := c) (ξ := ξ) hwb hcw hξ0 hc0 hw0
    (nD := nD) (jD := jD) (Jexc := Jx ∪ Pre) hcJe (Zup := Zup) (M := M) (B := B)
    (fun r hr hrw hrc hrJ => by
      rw [Finset.mem_union, not_or] at hrJ
      exact ⟨hcap r (hr.trans hQb) hrJ.1, hZ3 _ (hnotBad r hrc hrJ.2) (hlK r hr)⟩)
    ⟨hmark, hZ3 _ (hT η hη0 hηH) (hlK 0 (by simp [ht]; omega))⟩ hBM
  -- algebra
  have hxw := hcap w hwJ.1 hwJ.2
  have hxb := hcap b hbJ.1 hbJ.2
  have hxc := hcap c hcJ.1 hcJ.2
  have hρ : M - μ.Hc (Pt A D c) W + x ≤ rhoT μ W A D w c b M := by
    unfold rhoT; rw [e12, hpair]; linarith
  set ρ := rhoT μ W A D w c b M with hρd
  set s := M - μ.Hc (Pt A D c) W with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have f1 : 0 ≤ (1 - l) * (y - h + x - (ak * x - bk * h + ck * μ.Hc (Pt A D c) W)) :=
    mul_nonneg (by linarith) (by linarith)
  have f2 : 0 ≤ (1 - l) * (1 - ak - ck) * s := mul_nonneg (mul_nonneg (by linarith) hakc) hs0
  have f3 : 0 ≤ (1 - l) * (1 - ak) * (ρ - s - x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have f4 : 0 ≤ l * (M - μ.Hc (Pt A D w) W) := mul_nonneg hl0 (by linarith)
  have f5 : 0 ≤ l * (M - μ.Hc (Pt A D b) W) := mul_nonneg hl0 (by linarith)
  simp only [hyd, hLx] at hR9 f1
  unfold T0D
  rw [hs] at f2 f3
  linarith

end AK
