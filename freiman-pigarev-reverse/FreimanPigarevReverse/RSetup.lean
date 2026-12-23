import FreimanPigarevReverse.RTools

/-!
# The law of the reverse direction

§1 of Part I: choose one edge `(x_s, y_s)` of `A × A` for every sum `s ∈ A + A` (`sreps`)
and take the uniform law on these edges.  The sum of an edge determines the edge
(`DecodesS`), and `H(X, Y) = log |A + A|` (`sum_law`).  Ruzsa's triangle inequality
`|A + A| |A| ≤ |A - A|²` (Mathlib's `Finset.ruzsa_triangle_inequality_add_sub_sub`) gives
`θ = 2 log |A - A| - log |A| - log |A + A| ≥ 0` (`theta_nonneg`).
-/

open Finset Function
open scoped Pointwise

noncomputable section

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The sums of the edges of `E`. -/
def graphSum (E : Finset (G × G)) : Finset G := E.image (fun p => p.1 + p.2)

section sreps

variable (E : Finset (G × G))

/-- A chosen edge of `E` with sum `s` (when there is one). -/
def srep (s : G) : G × G := by
  classical
  exact if h : ∃ e ∈ E, e.1 + e.2 = s then h.choose else 0

lemma srep_spec {s : G} (hs : s ∈ graphSum E) :
    srep E s ∈ E ∧ (srep E s).1 + (srep E s).2 = s := by
  classical
  have h : ∃ e ∈ E, e.1 + e.2 = s := by simpa [graphSum] using hs
  unfold srep
  rw [dite_cond_eq_true (eq_true h)]
  exact h.choose_spec

/-- One edge for each sum. -/
def sreps : Finset (G × G) := (graphSum E).image (srep E)

lemma sreps_sub : sreps E ⊆ E := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
  exact (srep_spec E hs).1

lemma sreps_card : (sreps E).card = (graphSum E).card := by
  apply Finset.card_image_of_injOn
  intro s hs s' hs' h
  have h1 := (srep_spec E hs).2
  have h2 := (srep_spec E hs').2
  rw [← h1, ← h2, h]

lemma sreps_decodes : DecodesS (sreps E) := by
  intro e he e' he' h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 he'
  rw [(srep_spec E hs).2, (srep_spec E hs').2] at h
  rw [h]

end sreps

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

lemma graphSum_prod (A : Finset G) : graphSum (A ×ˢ A) = A + A := by
  ext s
  simp only [graphSum, Finset.mem_image, Finset.mem_product, Finset.mem_add, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

/-- The uniform law on one edge of `A × A` for each sum. -/
theorem sum_law (A : Finset G) (hA : A.Nonempty) :
    ∃ (μ0 : FinDist (G × G)) (E : Finset (G × G)), (∀ e ∈ μ0.s, e ∈ E) ∧ DecodesS E ∧
      E ⊆ A ×ˢ A ∧ μ0.H id = Real.log (A + A).card := by
  classical
  have hEne : (sreps (A ×ˢ A)).Nonempty := by
    have : (graphSum (A ×ˢ A)).Nonempty := by
      rw [graphSum_prod]
      exact hA.add hA
    exact this.image _
  refine ⟨uniform (sreps (A ×ˢ A)) hEne, sreps (A ×ˢ A), fun e he => he, sreps_decodes _,
    sreps_sub _, ?_⟩
  rw [(uniform (sreps (A ×ˢ A)) hEne).H_uniform id (Set.injOn_id _) (fun _ _ => rfl)]
  show Real.log ((sreps (A ×ˢ A)).card : ℝ) = _
  rw [sreps_card, graphSum_prod]

/-- `θ ≥ 0`, from Ruzsa's triangle inequality `|A + A| |A| ≤ |A - A|²`. -/
theorem theta_nonneg (A : Finset G) (hA : A.Nonempty) :
    0 ≤ 2 * Real.log (A - A).card - Real.log A.card - Real.log (A + A).card := by
  have h1 := Finset.ruzsa_triangle_inequality_add_sub_sub A A A
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hD : (0 : ℝ) < (A - A).card := by exact_mod_cast (hA.sub hA).card_pos
  have hS : (0 : ℝ) < (A + A).card := by exact_mod_cast (hA.add hA).card_pos
  have h2 : Real.log (((A + A).card : ℝ) * A.card) ≤ Real.log (((A - A).card : ℝ) * (A - A).card) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h1)
  rw [Real.log_mul hS.ne' hpos.ne', Real.log_mul hD.ne' hD.ne'] at h2
  linarith

end FP
