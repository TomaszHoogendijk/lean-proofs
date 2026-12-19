import ThresholdDistance.Reduction

/-!
# Sharpness at every order

At order 6k+2+r we lengthen the last run in Example 6.9(b) by r.
For small orders we use the one-level signature of a complete graph.
-/

noncomputable section
namespace ThresholdDistance
open Finset SimpleGraph

namespace Pivots

private theorem large_tail (l : List ℤ) (hl : ∀ a ∈ l, 3 ≤ a)
    (δ : ℚ) (hd : δ ≤ 2) : count (some δ) l = l.length := by
  induction l generalizing δ with
  | nil => rfl
  | cons a l ih =>
    have ha : (3 : ℚ) ≤ a := by exact_mod_cast hl a List.mem_cons_self
    have hp : 0 < (a : ℚ) - δ := by linarith
    have hnext : 2 / ((a : ℚ) - δ) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    rw [count, gain, next, ite_eq_right hp.ne', ite_eq_left hp,
      ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _ hnext, List.length_cons]

theorem full {m : ℕ} (a : Fin m → ℤ)
    (ha : ∀ i, 1 ≤ a i) (hl : ∀ i, 0 < i.val → 3 ≤ a i) :
    count (some 0) (List.ofFn a) = m := by
  cases m with
  | zero => rfl
  | succ m =>
    have hp : (1 : ℚ) ≤ a 0 := by exact_mod_cast ha 0
    have hd : 0 < (a 0 : ℚ) - 0 := by linarith
    rw [List.ofFn_succ, count, next, gain, ite_eq_right hd.ne', ite_eq_left hd,
      large_tail, List.length_ofFn]
    · intro b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact hl _ (Nat.succ_pos _)
    · exact (div_le_iff₀ hd).mpr (by linarith)

end Pivots

namespace Signature

/-- All 2k runs have length three except the last, of length 5+r. -/
def family (k r : ℕ) (hk : 1 ≤ k) : Signature where
  h := k
  levels := hk
  size i := 3 + if i.val = 2*k-1 then 2+r else 0
  positive i := by omega

theorem family_size (k r : ℕ) (hk : 1 ≤ k) (i : (family k r hk).Cell) :
    (family k r hk).size i = 3 + if i = (family k r hk).last then 2+r else 0 := by
  have hi : i = (family k r hk).last ↔ i.val = 2*k-1 := Fin.ext_iff
  change 3 + (if i.val = 2*k-1 then 2+r else 0) = _
  simp only [hi]

theorem family_order (k r : ℕ) (hk : 1 ≤ k) :
    (family k r hk).order = 6*k+2+r := by
  unfold order
  simp only [family_size, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    Fintype.sum_ite_eq', smul_eq_mul]
  change 2*k*3 + (2+r) = _
  ring

theorem family_full (k r : ℕ) (hk : 1 ≤ k) :
    (family k r hk).dualIndex = 2*k := by
  let s := family k r hk
  have he (i : s.Cell) : s.entry i =
      3 + (if i = s.last then (r : ℤ) else 0) - (if i = s.first then 2 else 0) := by
    have hs : s.size i = 3 + if i = s.last then 2+r else 0 := family_size k r hk i
    rw [entry, hs]
    split_ifs <;> omega
  change s.dualIndex = 2*s.h
  rw [dual_count]
  apply Pivots.full
  · intro i
    rw [he]
    split_ifs <;> omega
  · intro i hi
    have hf : i ≠ s.first := fun h => by rw [h] at hi; exact (lt_irrefl 0) hi
    rw [he, ite_eq_right hf]
    split <;> omega

/-- The extra vertices in the final run preserve all positive directions. -/
theorem family_index (k r : ℕ) (hk : 1 ≤ k) :
    distanceIndex (family k r hk).graph = k+1 := by
  have he := (family k r hk).realizes_graph.reduction
  rw [family_full] at he
  have hh : (family k r hk).h = k := rfl
  omega

/-- Complete graph on n vertices. -/
def complete (n : ℕ) (hn : 2 ≤ n) : Signature where
  h := 1
  levels := le_rfl
  size i := if i.val = 0 then 1 else n-1
  positive i := by split <;> omega

theorem complete_order (n : ℕ) (hn : 2 ≤ n) : (complete n hn).order = n := by
  change (∑ i : Fin 2, if i.val = 0 then 1 else n-1) = n
  rw [Fin.sum_univ_two]
  simp
  omega

theorem complete_dual (n : ℕ) (hn : 2 ≤ n) : (complete n hn).dualIndex = 1 := by
  let s := complete n hn
  have he : List.ofFn s.entry = [-1, ((n-1 : ℕ) : ℤ) - 2] := by
    have ht (a : Fin 2 → ℤ) : List.ofFn a = [a 0, a 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    refine (ht s.entry).trans ?_
    change [(1:ℤ)-2-0, ((n-1 : ℕ) : ℤ)-0-2] = _
    norm_num
  change s.dualIndex = 1
  rw [dual_count, he]
  norm_num [Pivots.count, Pivots.next, Pivots.gain]
  omega

variable {V W : Type*} [Fintype V] [Fintype W]

theorem Realizes.relabel {s : Signature} {G : SimpleGraph V} {cell : V → s.Cell}
    (h : s.Realizes G cell) (e : W ≃ V) : s.Realizes (G.comap e) (cell ∘ e) where
  sizes i := by
    rw [← h.sizes, Finset.card_filter, Finset.card_filter]
    exact e.sum_comp (fun v => if cell v = i then 1 else 0)
  adj u v := by
    rw [comap_adj, h.adj]
    simp [e.injective.eq_iff]

theorem realize_fin (s : Signature) {n : ℕ} (hn : s.order = n) :
    ∃ (G : SimpleGraph (Fin n)) (cell : Fin n → s.Cell), s.Realizes G cell := by
  let e : Fin n ≃ s.Vertex := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, s.realizes_graph.card_eq, hn])
  exact ⟨_, _, s.realizes_graph.relabel e⟩

theorem attaining (n : ℕ) (hn : 2 ≤ n) :
    ∃ s : Signature, s.order = n ∧ (n+4)/6 + (s.h-1) = s.dualIndex := by
  by_cases h : n < 8
  · refine ⟨complete n hn, complete_order n hn, ?_⟩
    rw [complete_dual]
    change (n+4)/6 + (1-1) = 1
    omega
  · let k := (n-2)/6
    let r := (n-2)%6
    have hk : 1 ≤ k := by unfold k; omega
    refine ⟨family k r hk, ?_, ?_⟩
    · rw [family_order]
      unfold k r
      omega
    · rw [family_full]
      change (n+4)/6 + (k-1) = 2*k
      unfold k
      omega

end Signature

/-- A graph attaining the bound exists at every nonzero order. -/
theorem sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ IsThreshold G ∧ distanceIndex G = (n+4)/6 := by
  by_cases h : 2 ≤ n
  · obtain ⟨s, hs, he⟩ := Signature.attaining n h
    obtain ⟨G, cell, hg⟩ := s.realize_fin hs
    exact ⟨G, hg.connected, hg.threshold, Nat.add_right_cancel (hg.reduction.trans he.symm)⟩
  · have he : n = 1 := by omega
    subst n
    let G : SimpleGraph (Fin 1) := ⊥
    have hc : G.Connected := ⟨fun u v => by rw [Subsingleton.elim u v]⟩
    have ht : IsThreshold G :=
      ⟨1, Equiv.refl _, fun _ => false, rfl, fun i j hij => by omega⟩
    have hu := problem_8_4 G hc ht
    rw [Fintype.card_fin] at hu
    exact ⟨G, hc, ht, by omega⟩

/-- The exact maximum, including all residue classes modulo six. -/
theorem maximum (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ IsThreshold G ∧ distanceIndex G = k} ((n+4)/6) := by
  refine ⟨sharp n hn, ?_⟩
  rintro k ⟨G, hc, ht, rfl⟩
  simpa using problem_8_4 G hc ht

end ThresholdDistance
