import FreimanPigarev.Resample
import FreimanPigarev.Statement

/-!
# The theorem

For every finite set `A` with at least two elements in an abelian group,
`|A - A| ≤ |A + A| ^ (4/3 - 1/912)` (`FP.MainStatement`, proved as `main_theorem`).

Section 1 of the proof: choose one edge `(x_d, y_d)` of `A × A` for every difference `d`
(`reps`), take the uniform law on these edges (`H(c, d) = log |A - A|`), and use the injection
`(t, d) ↦ (x_d + t, y_d + t)` for `|A| |A - A| ≤ |A + A|²`. Then `final912` gives
`912 log |A - A| ≤ 1215 log |A + A|`, and `1215 / 912 = 4/3 - 1/912`.

For constant 3e of the optimization-constants list (finite non-empty sets of integers):
`1 ≤ C_3e ≤ 4/3 - 1/912 < 4/3` (`C_3e_bounds`).
-/

open Finset Function
open scoped Pointwise

noncomputable section

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### One edge per difference -/

/-- The differences of the edges of `E`. -/
def graphDiff (E : Finset (G × G)) : Finset G := E.image (fun p => p.1 - p.2)

section reps

variable (E : Finset (G × G))

/-- A chosen edge of `E` with difference `d` (when there is one). -/
def rep (d : G) : G × G := by
  classical
  exact if h : ∃ e ∈ E, e.1 - e.2 = d then h.choose else 0

lemma rep_spec {d : G} (hd : d ∈ graphDiff E) : rep E d ∈ E ∧ (rep E d).1 - (rep E d).2 = d := by
  classical
  have h : ∃ e ∈ E, e.1 - e.2 = d := by simpa [graphDiff] using hd
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

/-- One edge for each difference. -/
def reps : Finset (G × G) := (graphDiff E).image (rep E)

lemma reps_sub : reps E ⊆ E := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
  exact (rep_spec E hd).1

lemma reps_card : (reps E).card = (graphDiff E).card := by
  apply Finset.card_image_of_injOn
  intro d hd d' hd' h
  have h1 := (rep_spec E hd).2
  have h2 := (rep_spec E hd').2
  rw [← h1, ← h2, h]

lemma reps_diffInj : Decodes (reps E) := by
  intro e he e' he' h
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 he'
  rw [(rep_spec E hd).2, (rep_spec E hd').2] at h
  rw [h]

end reps

/-- The uniform law on a nonempty finite set. -/
def uniform {α : Type*} (s : Finset α) (hs : s.Nonempty) : FinDist α where
  s := s
  p := fun _ => 1 / (s.card : ℝ)
  pos := fun _ _ => by
    have : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    positivity
  sum_one := by
    have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp

lemma graphDiff_prod (A : Finset G) : graphDiff (A ×ˢ A) = A - A := by
  ext d
  simp only [graphDiff, Finset.mem_image, Finset.mem_product, Finset.mem_sub, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

/-- `|A| |A - A| ≤ |A + A|²`, by the injection `(t, d) ↦ (x_d + t, y_d + t)`. -/
theorem card_mul_card_le (A : Finset G) :
    A.card * (A - A).card ≤ (A + A).card * (A + A).card := by
  classical
  let F : G × G → G × G := fun p => ((rep (A ×ˢ A) p.2).1 + p.1, (rep (A ×ˢ A) p.2).2 + p.1)
  have hd : ∀ d ∈ A - A, d ∈ graphDiff (A ×ˢ A) := fun d h => by rwa [graphDiff_prod]
  have hmap : Set.MapsTo F (A ×ˢ (A - A) : Finset (G × G)) ((A + A) ×ˢ (A + A) : Finset (G × G)) := by
    rintro ⟨t, d⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_product]
    have hr := Finset.mem_product.1 (rep_spec (A ×ˢ A) (hd d hp.2)).1
    exact ⟨Finset.add_mem_add hr.1 hp.1, Finset.add_mem_add hr.2 hp.1⟩
  have hinj : Set.InjOn F (A ×ˢ (A - A) : Finset (G × G)) := by
    rintro ⟨t, d⟩ hp ⟨t', d'⟩ hp' h
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have e1 := (rep_spec (A ×ˢ A) (hd d hp.2)).2
    have e2 := (rep_spec (A ×ˢ A) (hd d' hp'.2)).2
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hdd : d = d' := by
      rw [← e1, ← e2]
      calc (rep (A ×ˢ A) d).1 - (rep (A ×ˢ A) d).2
          = ((rep (A ×ˢ A) d).1 + t) - ((rep (A ×ˢ A) d).2 + t) := by abel
        _ = ((rep (A ×ˢ A) d').1 + t') - ((rep (A ×ˢ A) d').2 + t') := by rw [h1, h2]
        _ = (rep (A ×ˢ A) d').1 - (rep (A ×ˢ A) d').2 := by abel
    subst hdd
    have ht : t = t' := add_left_cancel h1
    rw [ht]
  have := Finset.card_le_card_of_injOn F hmap hinj
  rwa [Finset.card_product, Finset.card_product] at this

/-! ### The theorem -/

/-- `912 log |A - A| ≤ 1215 log |A + A|` for every nonempty finite set. -/
theorem main_log (A : Finset G) (hA : A.Nonempty) :
    912 * Real.log (A - A).card ≤ 1215 * Real.log (A + A).card := by
  classical
  have hD : (A - A).Nonempty := hA.sub hA
  have hEne : (reps (A ×ˢ A)).Nonempty := by
    have : (graphDiff (A ×ˢ A)).Nonempty := by
      rw [graphDiff_prod]
      exact hD
    exact this.image _
  let μ0 := uniform (reps (A ×ˢ A)) hEne
  have hE : ∀ e ∈ μ0.s, e ∈ reps (A ×ˢ A) := fun e he => he
  have hH : μ0.H id = Real.log (A - A).card := by
    rw [μ0.H_uniform id (Set.injOn_id _) (fun _ _ => rfl)]
    show Real.log ((reps (A ×ˢ A)).card : ℝ) = _
    rw [reps_card, graphDiff_prod]
  have hθ : Real.log A.card + μ0.H id ≤ 2 * Real.log (A + A).card := by
    rw [hH]
    have h1 := card_mul_card_le A
    have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hpos2 : (0 : ℝ) < (A - A).card := by exact_mod_cast hD.card_pos
    have hpos3 : (0 : ℝ) < (A + A).card := by exact_mod_cast (hA.add hA).card_pos
    rw [← Real.log_mul hpos.ne' hpos2.ne', two_mul, ← Real.log_mul hpos3.ne' hpos3.ne']
    apply Real.log_le_log (by positivity)
    exact_mod_cast h1
  have h := final912 (μ0 := μ0) hE (reps_diffInj _) (reps_sub _) hθ
  rwa [hH] at h

/-- `|A - A| ≤ |A + A| ^ (1215 / 912)` for every nonempty finite set. -/
theorem rpow_bound (A : Finset G) (hA : A.Nonempty) :
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((1215 : ℝ) / 912) := by
  have h := main_log A hA
  have hD : (0 : ℝ) < (A - A).card := by exact_mod_cast (hA.sub hA).card_pos
  have hS : (0 : ℝ) < (A + A).card := by exact_mod_cast (hA.add hA).card_pos
  rw [← Real.log_le_log_iff hD (Real.rpow_pos_of_pos hS _), Real.log_rpow hS]
  linarith

/-- **The theorem.** For every finite set `A` with at least two elements in an abelian group,
`|A - A| ≤ |A + A| ^ (4/3 - 1/912)`. -/
theorem main_theorem : FP.MainStatement := by
  intro G _ _ A hA
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  rw [show (4 : ℝ) / 3 - 1 / 912 = 1215 / 912 by norm_num]
  exact rpow_bound A hne

/-! ### Constant 3e -/

theorem admissible_3e : FP.IsAdmissible3e (1215 / 912) := fun A hA => rpow_bound A hA

theorem one_le_of_admissible {C : ℝ} (hC : FP.IsAdmissible3e C) : 1 ≤ C := by
  have h := hC {0, 1} (by simp)
  have h3 : (({0, 1} : Finset ℤ) - {0, 1}).card = 3 := by decide
  have h3' : (({0, 1} : Finset ℤ) + {0, 1}).card = 3 := by decide
  rw [h3, h3'] at h
  by_contra hlt
  rw [not_le] at hlt
  have h4 : (3 : ℝ) ^ C < 3 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_one] at h4
  norm_num at h
  linarith

theorem bddBelow_admissible_3e : BddBelow {C : ℝ | FP.IsAdmissible3e C} :=
  ⟨1, fun _ hC => one_le_of_admissible hC⟩

theorem C_3e_le : FP.C_3e ≤ 4 / 3 - 1 / 912 := by
  rw [show (4 : ℝ) / 3 - 1 / 912 = 1215 / 912 by norm_num]
  exact csInf_le bddBelow_admissible_3e admissible_3e

theorem one_le_C_3e : 1 ≤ FP.C_3e :=
  le_csInf ⟨_, admissible_3e⟩ (fun _ hC => one_le_of_admissible hC)

/-- Constant 3e: `1 ≤ C_3e ≤ 4/3 - 1/912 < 4/3`. -/
theorem C_3e_bounds : 1 ≤ FP.C_3e ∧ FP.C_3e ≤ 4 / 3 - 1 / 912 ∧ FP.C_3e < 4 / 3 :=
  ⟨one_le_C_3e, C_3e_le, lt_of_le_of_lt C_3e_le (by norm_num)⟩

end FP
