import ThresholdDistance.Reduction

/-!
# From creation sequences to signatures

Counting the changes of bit gives consecutive run numbers. This lets
the tridiagonal proof start with exactly the graph hypotheses, without
being supplied with a cell partition.
-/

namespace ThresholdDistance
open Finset SimpleGraph

/-- Zero-based number of the run containing vertex j in creation order. -/
def runNumber (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => runNumber b j + if b j = b (j+1) then 0 else 1

theorem run_mono (b : ℕ → Bool) : Monotone (runNumber b) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [runNumber]
  exact Nat.le_add_right _ _

theorem run_bit {b : ℕ → Bool} (hb : b 0 = false) (j : ℕ) :
    runNumber b j % 2 = 1 ↔ b j = true := by
  induction j with
  | zero => simp [runNumber, hb]
  | succ j ih =>
    cases h : b j <;> cases h' : b (j+1) <;>
      simp [runNumber, h, h'] at ih ⊢ <;> omega

theorem run_onto (b : ℕ → Bool) (n i : ℕ) (hi : i ≤ runNumber b n) :
    ∃ j ≤ n, runNumber b j = i := by
  induction n with
  | zero =>
    rw [runNumber] at hi
    exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero hi).symm⟩
  | succ n ih =>
    by_cases h : i ≤ runNumber b n
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, by omega, he⟩
    · refine ⟨n+1, le_rfl, ?_⟩
      rw [runNumber] at hi ⊢
      split_ifs at * <;> omega

variable {V : Type*} [Fintype V] {n : ℕ} {G : SimpleGraph V}

theorem CreationOrder.realization {e : Fin n ≃ V} {b : ℕ → Bool}
    (ho : CreationOrder G e b) (hc : G.Connected) (hn : 2 ≤ n) :
    ∃ (s : Signature) (cell : V → s.Cell), s.Realizes G cell := by
  have hodd := (run_bit ho.1 (n-1)).mpr (ho.last_true hc hn)
  let k := (runNumber b (n-1) + 1) / 2
  have hk : 1 ≤ k := by unfold k; omega
  have hn' : runNumber b (n-1) + 1 = 2*k := by unfold k; omega
  let f (v : V) : Fin (2*k) :=
    ⟨runNumber b (e.symm v).val, by
      have := run_mono b (show (e.symm v).val ≤ n-1 by omega)
      omega⟩
  have hf (i : Fin n) : (f (e i)).val = runNumber b i.val := by simp [f]
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j, hj, he⟩ := run_onto b (n-1) i.val (by omega)
    refine ⟨e ⟨j, by omega⟩, Fin.ext ?_⟩
    rw [hf]
    exact he
  let s : Signature :=
    { h := k
      levels := hk
      size := fun i => #{v | f v = i}
      positive := fun i => by
        obtain ⟨v, hv⟩ := hs i
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩ }
  have hadj (i j : Fin n) (hij : i < j) : G.Adj (e i) (e j) ↔
      e i ≠ e j ∧ (max (f (e i)) (f (e j))).val % 2 = 1 := by
    have hij' : f (e i) ≤ f (e j) := by
      rw [Fin.le_def, hf, hf]
      exact run_mono b hij.le
    rw [ho.2 i j hij, max_eq_right hij', hf, run_bit ho.1, and_iff_right (e.injective.ne hij.ne)]
  refine ⟨s, f, fun _ => rfl, ?_⟩
  intro u v
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hadj i j hij
  · subst j; simp
  · rw [adj_comm, ne_comm, max_comm]
    exact hadj j i hij

/-- Equivalence of the creation-order and positive-run descriptions for n ≥ 2. -/
theorem signature_iff (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (G.Connected ∧ IsThreshold G) ↔
      ∃ (s : Signature) (cell : V → s.Cell), s.Realizes G cell := by
  constructor
  · rintro ⟨hc, n, e, b, ho⟩
    have he : Fintype.card V = n := by simpa using Fintype.card_congr e.symm
    exact ho.realization hc (by omega)
  · rintro ⟨s, cell, h⟩
    exact ⟨h.connected, h.threshold⟩

/-- Problem 8.4 on the paper's range via the signature, (6.4), and rational pivots. -/
theorem problem_8_4_via_signature [DecidableEq V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (hc : G.Connected) (ht : IsThreshold G) :
    distanceIndex G ≤ (Fintype.card V + 4) / 6 := by
  obtain ⟨s, cell, h⟩ := (signature_iff G hn).mp ⟨hc, ht⟩
  exact h.bound

end ThresholdDistance
