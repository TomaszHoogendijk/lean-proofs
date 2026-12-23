import KatzTaoFourSlopes.Bridge
import KatzTaoFourSlopes.Cert391

/-!
# The four-slope Katz–Tao exponent is below 7/4

Main results, in every abelian group `G` (with decidable equality):

* `entropy_391`: for every finitely supported pair `(X, Y)` such that `X - Y` determines the
  pair, `224 H(X - Y) ≤ 108 H(X) + 116 H(Y) + 109 H(X + Y) + 58 H(X + 2Y)`.
* `card_bound_391`: for finite `A, B ⊆ G` and `E ⊆ A × B`,
  `|A -_E B|^224 ≤ |A|^108 |B|^116 |A +_E B|^109 |A +_E 2B|^58`.
* `max_bound_391`: `|A -_E B| ≤ max(|A|, |B|, |A +_E B|, |A +_E 2B|)^(391/224)`.

For the constant `C_3c = SD({0, 1, 2, ∞}; -1)` of the optimization-problems database
(finite sets of reals): `one_le_C_3c`, `C_3c_le_391`, `C_3c_lt_seven_fourths`.
-/

open Finset Real

noncomputable section

namespace KT

open FinDist

section groups

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The 391/224 entropy inequality for difference-injective finitely supported pairs. -/
theorem entropy_391 (μ0 : FinDist (G × G)) (hdi : DiffInj μ0) :
    (224 : ℝ) * μ0.H (fun e => e.1 - e.2) ≤ (108 : ℝ) * μ0.H Prod.fst + (116 : ℝ) * μ0.H Prod.snd
      + (109 : ℝ) * μ0.H (fun e => e.1 + e.2) + (58 : ℝ) * μ0.H (fun e => e.1 + 2 • e.2) := by
  have h := cert391 μ0 hdi
  rw [Hs_AV, H_pair_eq_diff μ0 hdi, Hs_A, Hs_V, Hs_J, Hs_Z] at h
  exact h

/-- `|A -_E B|^224 ≤ |A|^108 |B|^116 |A +_E B|^109 |A +_E 2B|^58`. -/
theorem card_bound_391 (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ^ 224 ≤ (A.card : ℝ) ^ 108 * (B.card : ℝ) ^ 116
      * ((graphSum E).card : ℝ) ^ 109 * ((graphSum2 E).card : ℝ) ^ 58 :=
  card_bound_of_entropy (x := 108) (y := 116) (s := 109) (t := 58) (d := 224) (by norm_num)
    (fun μ0 hdi => by exact_mod_cast entropy_391 μ0 hdi) A B E hE

/-- `|A -_E B| ≤ max(|A|, |B|, |A +_E B|, |A +_E 2B|)^(391/224)`. -/
theorem max_bound_391 (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤ (max (A.card : ℝ) (max (B.card : ℝ)
      (max ((graphSum E).card : ℝ) ((graphSum2 E).card : ℝ)))) ^ ((391 : ℝ) / 224) := by
  have h := max_bound_of_card (x := 108) (y := 116) (s := 109) (t := 58) (d := 224) (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (card_bound_391 A B E hE)
  convert h using 2

end groups

/-! ### The database constant `C_3c` -/

/-- `c` is admissible if `|A -_E B| ≤ max(|A|, |B|, |A +_E B|, |A +_E 2B|)^c` for all finite
`A, B ⊂ ℝ` and `E ⊆ A × B`. -/
def IsAdmissible3c (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)), E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤ (max (A.card : ℝ) (max (B.card : ℝ)
      (max ((graphSum E).card : ℝ) ((graphSum2 E).card : ℝ)))) ^ c

/-- `C_3c = SD({0, 1, 2, ∞}; -1)`: the infimum of the admissible exponents. -/
def C_3c : ℝ := sInf {c : ℝ | IsAdmissible3c c}

/-- Over the reals, `A +_E 2B` is `{a + 2b}`. -/
lemma graphSum2_real (E : Finset (ℝ × ℝ)) : graphSum2 E = E.image (fun p => p.1 + 2 * p.2) := by
  unfold graphSum2
  congr 1
  funext p
  rw [two_nsmul, two_mul]

theorem admissible_391 : IsAdmissible3c (391 / 224) := fun A B E hE => max_bound_391 A B E hE

/-- Every admissible exponent is at least `1` (take `A = {0, 1}`, `B = {0}`, `E = A × B`). -/
theorem one_le_of_admissible {c : ℝ} (hc : IsAdmissible3c c) : 1 ≤ c := by
  have hE : ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) ⊆ ({0, 1} : Finset ℝ) ×ˢ ({0} : Finset ℝ) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  have h := hc {0, 1} {0} {(0, 0), (1, 0)} hE
  have e1 : graphDiff ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) = {0, 1} := by simp [graphDiff]
  have e2 : graphSum ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) = {0, 1} := by simp [graphSum]
  have e3 : graphSum2 ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) = {0, 1} := by simp [graphSum2]
  have c2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  rw [e1, e2, e3, c2] at h
  norm_num at h
  by_contra hlt
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (not_le.mp hlt)
  rw [Real.rpow_one] at this
  linarith

theorem bddBelow_admissible : BddBelow {c : ℝ | IsAdmissible3c c} :=
  ⟨1, fun _ hc => one_le_of_admissible hc⟩

theorem one_le_C_3c : 1 ≤ C_3c :=
  le_csInf ⟨_, admissible_391⟩ (fun _ hc => one_le_of_admissible hc)

theorem C_3c_le_391 : C_3c ≤ 391 / 224 := csInf_le bddBelow_admissible admissible_391

theorem C_3c_lt_seven_fourths : C_3c < 7 / 4 := lt_of_le_of_lt C_3c_le_391 (by norm_num)

/-- Everything in one statement: the weighted and `max` forms in every abelian group, and
`1 ≤ C_3c ≤ 391/224 < 7/4`. -/
theorem main_statement :
    (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
      E ⊆ A ×ˢ B →
      ((graphDiff E).card : ℝ) ^ 224 ≤ (A.card : ℝ) ^ 108 * (B.card : ℝ) ^ 116
        * ((graphSum E).card : ℝ) ^ 109 * ((graphSum2 E).card : ℝ) ^ 58) ∧
    (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
      E ⊆ A ×ˢ B →
      ((graphDiff E).card : ℝ) ≤ (max (A.card : ℝ) (max (B.card : ℝ)
        (max ((graphSum E).card : ℝ) ((graphSum2 E).card : ℝ)))) ^ ((391 : ℝ) / 224)) ∧
    BddBelow {c : ℝ | IsAdmissible3c c} ∧
    1 ≤ C_3c ∧ C_3c ≤ 391 / 224 ∧ C_3c < 7 / 4 :=
  ⟨fun A B E hE => card_bound_391 A B E hE, fun A B E hE => max_bound_391 A B E hE,
    bddBelow_admissible, one_le_C_3c, C_3c_le_391, C_3c_lt_seven_fourths⟩

end KT
