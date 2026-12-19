import BatchCodesEvenQ.Model

/-!
# Counting lower bound

This is Lemma 2.5 of arXiv:2611.34382 with denominators cleared.
We only need constant lists and make no locality assumption.
-/

namespace BatchCodesEvenQ
open Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s n t : ℕ} {B : Type*}

/-- Charge one unit per column, with an additional unit when it lies on p.
A recovery of p must cost at least two units, even with zero columns allowed. -/
private theorem recovery_cost (C : B → Vec K s) (p : Point K s) (A : Finset B)
    (h : Recovers C p.rep A) :
    2 ≤ A.card + (A.filter (fun j => orbit (C j) = some p)).card := by
  by_cases h2 : 2 ≤ A.card
  · omega
  have hn : A ≠ ∅ := by
    intro he
    simp [Recovers, he, p.rep_nonzero] at h
  obtain ⟨j, rfl⟩ := card_eq_one.mp (show A.card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    omega)
  rw [Recovers, coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ha
    exact p.rep_nonzero ha.symm
  have horb : orbit (C j) = some p := by
    rw [← orbit_smul ha0, ha, orbit_rep]
  simp [filter_singleton, horb]

/-- Sum of the sizes of pairwise disjoint subsets of S. -/
private theorem sum_sizes {I : Type*} [Fintype I] (A : I → Finset B)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (S : Finset B) (hS : ∀ i, A i ⊆ S) :
    ∑ i, (A i).card ≤ S.card := by
  have hd' : (↑(univ : Finset I) : Set I).PairwiseDisjoint A := fun _ _ _ _ hij => hd hij
  rw [← card_biUnion hd']
  exact card_le_card (biUnion_subset.mpr fun i _ => hS i)

/-- Indices of the nonzero columns on p. -/
def onPoint [Fintype B] (C : B → Vec K s) (p : Point K s) : Finset B :=
  univ.filter (fun j => orbit (C j) = some p)

theorem constant_list_bound [Fintype B] (C : B → Vec K s) (p : Point K s)
    (h : Serves C (fun _ : Fin t => p.rep)) :
    2 * t ≤ Fintype.card B + (onPoint C p).card := by
  obtain ⟨A, hd, hrec⟩ := h
  let D (i : Fin t) := (A i).filter (fun j => orbit (C j) = some p)
  have hc : ∑ _i : Fin t, 2 ≤ ∑ i, ((A i).card + (D i).card) :=
    sum_le_sum (fun i _ => recovery_cost C p (A i) (hrec i))
  have hd' : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun i j hij => (hd hij).mono (filter_subset _ _) (filter_subset _ _)
  have hD (i) : D i ⊆ onPoint C p :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, sum_add_distrib] at hc
  have hA := sum_sizes A hd univ (fun _ => subset_univ _)
  rw [card_univ] at hA
  exact hc.trans (Nat.add_le_add hA (sum_sizes D hd' _ hD))

theorem sum_onPoint_le [Fintype K] [Fintype B] (C : B → Vec K s) :
    ∑ p, (onPoint C p).card ≤ Fintype.card B := by
  have hd : Pairwise (fun p q => Disjoint (onPoint C p) (onPoint C q)) := by
    intro p q hpq
    apply disjoint_left.mpr
    intro j hj hj'
    exact hpq (Option.some.inj (((mem_filter.mp hj).2).symm.trans (mem_filter.mp hj').2))
  simpa only [card_univ] using sum_sizes _ hd univ (fun _ => subset_univ _)

/-- General counting bound, using just the constant lists. -/
theorem counting_bound [Fintype K] (M : Matrix (Fin s) (Fin n) K)
    (h : ∀ r : Vec K s, r ≠ 0 → Serves M.col (fun _ : Fin t => r)) :
    2 * t * N (Fintype.card K) s ≤ n * (N (Fintype.card K) s + 1) := by
  have hb : ∑ _p : Point K s, 2 * t ≤
      ∑ p : Point K s, (Fintype.card (Fin n) + (onPoint M.col p).card) :=
    sum_le_sum fun p _ => constant_list_bound M.col p (h p.rep p.rep_nonzero)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, point_count,
    smul_eq_mul, smul_eq_mul] at hb
  have hc := sum_onPoint_le M.col
  rw [Fintype.card_fin] at hc
  linarith

theorem batch_lower [Fintype K] (M : Matrix (Fin s) (Fin n) K)
    (h : IsBatch M (N (Fintype.card K) s + 1)) :
    2 * N (Fintype.card K) s ≤ n := by
  have hb := counting_bound M (t := N (Fintype.card K) s + 1)
    (fun r hr => h (fun _ => r) (fun _ => hr))
  rw [mul_right_comm 2] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.succ_pos _)

end
end BatchCodesEvenQ
