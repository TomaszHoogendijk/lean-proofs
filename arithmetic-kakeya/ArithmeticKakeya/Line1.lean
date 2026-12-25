import ArithmeticKakeya.Weighted

/-!
# The comparison **D** on the first of three lines, given the sum `L = P_{c,1} + ξ D₃`
(Part V (R8)–(R9), Part VI (D5), (D9)).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AK
open KT KT.FinDist

/-- The multiplier of `D₃` needed at time `r` in (R8). -/
def lamR (ξ w c r : ℚ) : ℚ := ξ * ((r - w) / (r - c))

theorem line1_D {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {nD jD : ℕ} {aa ff : ℝ} (hD : DC nD aa ff) {w b c ξ : ℚ} (hwb : w ≠ b) (hcw : c ≠ w)
    (hξ : ξ ≠ 0) (hc0 : c ≠ 0) (hw0 : w ≠ 0) {Jexc : Finset ℚ} (hJe : Jexc.card + 2 ≤ jD)
    {Zup M B : ℝ}
    (hcap : ∀ r : ℚ, ht r ≤ Q nD jD → r ≠ w → r ≠ c → r ∉ Jexc →
      μ.Hc (Pt A D r) W ≤ M ∧
      (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2 + (lamR ξ w c r : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) ≤ Zup)
    (hmark : μ.Hc (Pt A D 0) W ≤ B ∧
      (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2 + (lamR ξ w c 0 : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) ≤ Zup)
    (hBM : B ≤ M) :
    aa * (3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W -
        (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (ξ : ℝ) * D ζ.2) (fun ζ => W ζ.1.2)) +
      ff * (M - B) ≤
      M + Zup - (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (ξ : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) := by
  classical
  set ν := three μ W A D w b with hν
  set Wc : (α × α) × α → ω := fun ζ => W ζ.1.2 with hWc
  set h := μ.Hc D W with hhd
  have hsupp : ∀ ζ ∈ ν.s, W ζ.1.1 = W ζ.1.2 ∧ Pt A D w ζ.1.2 = A ζ.1.1 + (w : ℝ) * D ζ.1.1 :=
    fun ζ hζ => by
      obtain ⟨-, -, -, h4, -, h6, -⟩ := three_mem hζ
      exact ⟨h4, by rw [← h6]; rfl⟩
  set L : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 + (ξ : ℝ) * D ζ.2 with hLd
  set Zξ : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + (ξ : ℝ) * D ζ.2 with hZξ
  have hLZ : ∀ ζ ∈ ν.s, L ζ = Zξ ζ + ((c : ℝ) - w) * D ζ.1.1 := fun ζ hζ => by
    simp only [hLd, hZξ]; rw [(hsupp ζ hζ).2]; simp only [Pt]; ring
  set y := ν.Hc L Wc with hyd
  set J := ν.Hc (fun ζ => (D ζ.1.1, Zξ ζ)) Wc with hJd
  have hJ : J = 3 * h - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W := three_Jb hφ w b ξ hwb hξ
  have eLD : ν.Hc (fun ζ => (L ζ, D ζ.1.1)) Wc = J :=
    ν.Hc_congr_of_det _ (fun p => (p.1.2 + ((c : ℝ) - w) * p.1.1, p.1.1))
      (fun p => (p.1.2, p.1.1 - ((c : ℝ) - w) * p.1.2))
      (fun ζ hζ => by simp only [hLZ ζ hζ])
      (fun ζ hζ => by simp only [hLZ ζ hζ]; refine Prod.ext rfl ?_; ring)
  set WL : (α × α) × α → ω × ℝ := fun ζ => (Wc ζ, L ζ) with hWL
  set A1 : (α × α) × α → ℝ := fun ζ => A ζ.1.1 with hA1
  set D1 : (α × α) × α → ℝ := fun ζ => D ζ.1.1 with hD1d
  have hξ' : (ξ : ℝ) ≠ 0 := by exact_mod_cast hξ
  have hpt : ∀ t : ℚ, t ≠ w → t ≠ c → ∀ M' : ℝ, μ.Hc (Pt A D t) W ≤ M' →
      ν.Hc (fun ζ => Pt A D w ζ.1.2 + (lamR ξ w c t : ℝ) * D ζ.2) Wc ≤ Zup →
      ν.Hc (Pt A1 D1 t) WL ≤ M' + Zup - y := by
    intro t htw htc M' hM' hZ'
    have htw' : (t : ℝ) - w ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htw)
    have htc' : (t : ℝ) - c ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htc)
    set Zl : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + (lamR ξ w c t : ℝ) * D ζ.2 with hZld
    set κ1 : ℝ := ((c : ℝ) - w) / ((t : ℝ) - w) with hκ1
    set κ2 : ℝ := ((t : ℝ) - c) / ((t : ℝ) - w) with hκ2
    have hR8 : ∀ ζ ∈ ν.s, L ζ = κ1 * Pt A1 D1 t ζ + κ2 * Zl ζ := fun ζ hζ => by
      simp only [hLd, hZld, hA1, hD1d]
      rw [(hsupp ζ hζ).2]
      simp only [Pt, hκ1, hκ2, lamR]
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
  have hcL : Cap ν WL A1 D1 (Q nD jD) jD (M + Zup - y) := by
    refine ⟨insert w (insert c Jexc), ?_, fun t ht1 ht2 => ?_⟩
    · have := Finset.card_insert_le w (insert c Jexc)
      have := Finset.card_insert_le c Jexc
      omega
    simp only [Finset.mem_insert, not_or] at ht2
    obtain ⟨htw, htc, htJ⟩ := ht2
    obtain ⟨k1, k2⟩ := hcap t (mem_Qset.1 ht1) htw htc htJ
    exact hpt t htw htc M k1 k2
  have hmL : ν.Hc (Pt A1 D1 0) WL ≤ B + Zup - y :=
    hpt 0 (Ne.symm hw0) (Ne.symm hc0) B hmark.1 hmark.2
  have hgL : IsGraph ν WL A1 D1 := ⟨fun p => φ (p.1, p.2.1), fun ζ hζ => by
    obtain ⟨h1', -, -, h4, -⟩ := three_mem hζ
    simp only [hA1, hD1d, hWL, hWc]; rw [hφ _ h1', h4]⟩
  have R9 := hD ν WL A1 D1 jD (M + Zup - y) (B + Zup - y) hgL hcL hmL (by linarith)
  have eh' : ν.Hc D1 WL = J - y := by
    have := ν.Hc_chain L D1 Wc
    rw [eLD] at this
    have e : ν.Hc D1 WL = ν.Hc D1 (fun ζ => (Wc ζ, L ζ)) := rfl
    linarith
  rw [eh', hJ] at R9
  have e2 : (M + Zup - y) - (B + Zup - y) = M - B := by ring
  rw [e2] at R9
  exact R9

end AK
