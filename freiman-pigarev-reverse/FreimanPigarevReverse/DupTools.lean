import FreimanPigarevReverse.Stages

/-!
# Tools for duplicating one coordinate

* `dup_ci`: the conditional independence row of `dup μ i k` for named sets, when the named
  forms include one unit form per coordinate.
* `dup_zero`, `dup_keep`: coordinates other than `k` keep their values on the support.
* `lin_swap`: a swap of two coordinates as a linear map.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}

/-- The conditional independence row of a duplication, for named sets. -/
theorem dup_ci {N : ℕ} {vec : Fin N → Fin K → ℤ} (μ : FinDist (Fin K → G)) {i k : Fin K}
    (hik : i ≠ k) (nm : Fin K → Fin N) (hnm : Injective nm)
    (hu : ∀ c m, vec (nm c) m = if m = c then 1 else 0)
    (C PC ZC PZC : Finset (Fin N)) (hC : ∀ n, n ∈ C ↔ ∃ c, c ≠ i ∧ c ≠ k ∧ nm c = n)
    (h1 : {nm i} ∪ C = PC) (h2 : {nm k} ∪ C = ZC) (h3 : {nm i} ∪ {nm k} ∪ C = PZC) :
    Hs vec (dup μ i k) PC + Hs vec (dup μ i k) ZC - Hs vec (dup μ i k) C
      - Hs vec (dup μ i k) PZC = 0 := by
  classical
  subst h1 h2 h3
  have hval : ∀ c (ω : Fin K → G), val vec (nm c) ω = ω c := fun c ω => evalv_unit _ c (hu c) ω
  apply extM_ci_Hs {nm i} C {nm k}
    (fun n hn m hm => by
      rw [Finset.mem_singleton.1 hn, Finset.mem_singleton.1 hm, hu, if_neg (Ne.symm hik)])
    (fun n hn m hm => by
      rw [Finset.mem_singleton.1 hn, hu, if_neg (fun h => hm (Finset.mem_singleton.2 h))])
    (fun t c => if c = i ∨ c = k then 0 else t (nm c))
    (fun v n => if h : ∃ c, c ≠ i ∧ c ≠ k ∧ nm c = n then v h.choose else 0)
  · intro ω _
    funext c
    simp only [keyX, ovr, Finset.mem_insert, Finset.mem_singleton]
    by_cases hc : c = i ∨ c = k
    · simp [hc]
    · rw [if_neg hc, if_neg hc]
      push_neg at hc
      have hmem : nm c ∈ C := (hC _).2 ⟨c, hc.1, hc.2, rfl⟩
      simp only [tup, hmem, if_true, hval]
  · intro ω _
    funext n
    by_cases hn : n ∈ C
    · obtain ⟨c, hci, hck, rfl⟩ := (hC n).1 hn
      have he : ∃ c', c' ≠ i ∧ c' ≠ k ∧ nm c' = nm c := ⟨c, hci, hck, rfl⟩
      have hch : he.choose = c := hnm he.choose_spec.2.2
      have hnot : ¬ (c = i ∨ c = k) := by
        push_neg
        exact ⟨hci, hck⟩
      simp only [tup, hn, if_true, hval, dif_pos he, hch, keyX, ovr, Finset.mem_insert,
        Finset.mem_singleton, hnot, if_false]
    · have he : ¬ ∃ c, c ≠ i ∧ c ≠ k ∧ nm c = n := fun h => hn ((hC n).2 h)
      simp only [tup, hn, if_false, dif_neg he]
  · exact keyX_ovr i k

/-- On the support of a duplication, every coordinate other than `k` is the coordinate of a
point of the old support. -/
lemma dup_keep {μ : FinDist (Fin K → G)} {i k : Fin K} {ω : Fin K → G}
    (hω : ω ∈ (dup μ i k).s) : ∃ x ∈ μ.s, ∀ c, c ≠ k → ω c = x c := by
  obtain ⟨x, hx, y, _, _, rfl⟩ := extM_mem hω
  refine ⟨x, hx, fun c hc => ?_⟩
  simp [ovr, hc]

lemma dup_zero {μ : FinDist (Fin K → G)} {i k c : Fin K} (hck : c ≠ k)
    (h : ∀ ω ∈ μ.s, ω c = 0) : ∀ ω ∈ (dup μ i k).s, ω c = 0 := by
  intro ω hω
  obtain ⟨x, hx, hxc⟩ := dup_keep hω
  rw [hxc c hck]
  exact h x hx

/-- A swap of coordinates is a linear map. -/
lemma lin_swap (Θ : Fin K → Fin K → ℤ) (a b : Fin K)
    (hΘ : ∀ c m, Θ c m = if m = Equiv.swap a b c then 1 else 0) :
    (lin Θ : (Fin K → G) → Fin K → G) = fun ω => ω ∘ Equiv.swap a b := by
  funext ω c
  exact evalv_unit _ _ (hΘ c) ω

lemma inv_lin_swap {μ : FinDist (Fin K → G)} (Θ : Fin K → Fin K → ℤ) (a b : Fin K)
    (hΘ : ∀ c m, Θ c m = if m = Equiv.swap a b c then 1 else 0)
    (h : Inv μ (fun ω => ω ∘ Equiv.swap a b)) : Inv μ (lin Θ) := by
  rw [lin_swap Θ a b hΘ]
  exact h

end FP
