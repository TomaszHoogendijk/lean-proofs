import ThresholdDistance.Runs
import ThresholdDistance.Sharpness

/-! # Problem 8.4. Public results and dependency checks. -/

namespace ThresholdDistance

/-- Problem 8.4 with the threshold property and eigenvalue count spelled out
using only Mathlib in the statement. In the ordering e, each vertex is adjacent
to all or none of its predecessors. -/
theorem problem_8_4_explicit {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)
    (G : SimpleGraph V) (hc : G.Connected)
    (h : ∀ j : Fin n, (∀ i < j, G.Adj (e i) (e j)) ∨ (∀ i < j, ¬ G.Adj (e i) (e j))) :
    let D : Matrix V V ℝ := Matrix.of fun u v => (G.dist u v : ℝ)
    let hD : D.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp [D, SimpleGraph.dist_comm (u := j) (v := i)]
    (Finset.univ.filter fun i => 0 < hD.eigenvalues i).card ≤ (n + 4) / 6 := by
  classical
  let b (j : ℕ) := if hj : 0 < j ∧ j < n then
    decide (∀ i < (⟨j,hj.2⟩ : Fin n), G.Adj (e i) (e ⟨j,hj.2⟩)) else false
  have ht : IsThreshold G := by
    refine ⟨n, e, b, by simp [b], ?_⟩
    intro i j hij
    have hj : 0 < j.val ∧ j.val < n := ⟨by omega, j.isLt⟩
    simp only [b, dite_eq_left hj, Fin.eta, decide_eq_true_eq]
    exact ⟨fun ha => (h j).elim id (fun hn => (hn i hij ha).elim), fun hh => hh i hij⟩
  have hi := problem_8_4 G hc ht
  have he : Fintype.card V = n := by simpa using Fintype.card_congr e.symm
  unfold distanceIndex iPlus at hi
  rw [Fintype.card_subtype, he] at hi
  exact hi

end ThresholdDistance

#print axioms ThresholdDistance.problem_8_4_explicit
#print axioms ThresholdDistance.problem_8_4
#print axioms ThresholdDistance.maximum
#print axioms ThresholdDistance.sharp
#print axioms ThresholdDistance.Prefix.upper
#print axioms ThresholdDistance.Pivots.bound
#print axioms ThresholdDistance.tridiagonal_count
#print axioms ThresholdDistance.tridiagonal_bound
#print axioms ThresholdDistance.Signature.dual_bound
#print axioms ThresholdDistance.Signature.Realizes.reduction
#print axioms ThresholdDistance.Signature.Realizes.exact_count
#print axioms ThresholdDistance.Signature.Realizes.bound
#print axioms ThresholdDistance.Signature.graph_bound
#print axioms ThresholdDistance.signature_iff
#print axioms ThresholdDistance.problem_8_4_via_signature
#print axioms ThresholdDistance.Signature.family_index
