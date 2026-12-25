import ArithmeticKakeya.Glue

/-!
# The table reduction (Masumoto, MANUSCRIPT.md §1, first basic operation)

For any pair `(A, D)` under `W` there is a table `Θ`, independent of `D` given `W`, with
`Θ(D)` having the joint law of `A` with `(W, D)`. Under `(W, Θ)` the pair `(Θ(D), D)` is a
graph, `H(D | W, Θ) = H(D | W)`, and every section has conditional entropy at most the old one.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KT.FinDist

/-- Tables are real functions; equality of them is decided classically. -/
noncomputable instance decEqRealFun : DecidableEq (ℝ → ℝ) := Classical.decEq _

variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-! ### Point masses, restriction, and kernels -/

def dirac (c : γ) : FinDist γ where
  s := {c}
  p := fun _ => 1
  pos := by simp
  sum_one := by simp

lemma mass_const (μ : FinDist α) (b a : β) :
    μ.mass (fun _ => b) a = if b = a then 1 else 0 := by
  unfold mass
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h)]; exact μ.sum_one
  · rw [Finset.filter_false_of_mem (fun _ _ => h)]; simp

/-- `μ` conditioned on an event of positive probability. -/
def restrict (μ : FinDist α) (E : α → Prop) [DecidablePred E]
    (h : 0 < ∑ x ∈ μ.s.filter E, μ.p x) : FinDist α where
  s := μ.s.filter E
  p x := μ.p x / ∑ x ∈ μ.s.filter E, μ.p x
  pos x hx := div_pos (μ.pos x (Finset.mem_filter.1 hx).1) h
  sum_one := by rw [← Finset.sum_div, div_self h.ne']

lemma restrict_mass (μ : FinDist α) (E : α → Prop) [DecidablePred E]
    (h : 0 < ∑ x ∈ μ.s.filter E, μ.p x) (X : α → β) (b : β) :
    (μ.restrict E h).mass X b =
      (∑ x ∈ μ.s.filter (fun x => E x ∧ X x = b), μ.p x) / ∑ x ∈ μ.s.filter E, μ.p x := by
  unfold mass restrict
  simp only
  rw [Finset.filter_filter, ← Finset.sum_div]

lemma sum_biUnion_prod {α γ : Type*} [DecidableEq α] [DecidableEq γ] (S : Finset α)
    (T : α → Finset γ) (F : α × γ → ℝ) :
    ∑ z ∈ S.biUnion (fun x => (T x).image (Prod.mk x)), F z = ∑ x ∈ S, ∑ c ∈ T x, F (x, c) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (fun c _ c' _ h => (Prod.mk.inj h).2)]
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨c', -, h⟩ := Finset.mem_image.1 hz'
    exact hxy (Prod.mk.inj h).1.symm

/-- Drawing `c` from the kernel `K x` after `x` from `μ`. -/
def bind [DecidableEq α] (μ : FinDist α) (K : α → FinDist γ) : FinDist (α × γ) where
  s := μ.s.biUnion (fun x => (K x).s.image (Prod.mk x))
  p z := μ.p z.1 * (K z.1).p z.2
  pos := by
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_image] at hz
    obtain ⟨x, hx, c, hc, rfl⟩ := hz
    exact mul_pos (μ.pos x hx) ((K x).pos c hc)
  sum_one := by
    rw [sum_biUnion_prod]
    simp only
    rw [Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (K x).sum_one, mul_one]]
    exact μ.sum_one

lemma bind_mass [DecidableEq α] (μ : FinDist α) (K : α → FinDist γ) (Φ : α × γ → β) (e : β) :
    (μ.bind K).mass Φ e = ∑ x ∈ μ.s, μ.p x * (K x).mass (fun c => Φ (x, c)) e := by
  unfold mass
  rw [Finset.sum_filter]
  unfold bind
  simp only
  rw [sum_biUnion_prod]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

lemma bind_mass_pair [DecidableEq α] (μ : FinDist α) (K : α → FinDist γ) (F : α → β)
    (Ψ : γ → δ) (e : β) (c : δ) (κ : FinDist γ) (hK : ∀ x ∈ μ.s, F x = e → K x = κ) :
    (μ.bind K).mass (fun z => (F z.1, Ψ z.2)) (e, c) = μ.mass F e * κ.mass Ψ c := by
  rw [bind_mass]
  unfold mass
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : F x = e
  · rw [if_pos h, hK x hx h]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c'; simp [h]
  · rw [if_neg h]
    rw [Finset.filter_false_of_mem (fun c' _ => by simp [h])]
    simp

lemma bind_mass_pair' [DecidableEq α] (μ : FinDist α) (K : α → FinDist γ) (F : α → β)
    (e : β) (c : γ) (κ : FinDist γ) (hK : ∀ x ∈ μ.s, F x = e → K x = κ) :
    (μ.bind K).mass (fun z => (F z.1, z.2)) (e, c) = μ.mass F e * κ.mass id c :=
  bind_mass_pair μ K F id e c κ hK

lemma bind_mass_fst [DecidableEq α] (μ : FinDist α) (K : α → FinDist γ) (F : α → β) (e : β) :
    (μ.bind K).mass (fun z => F z.1) e = μ.mass F e := by
  rw [bind_mass]
  simp only [mass_const]
  unfold mass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-! ### Products over a list of coordinates -/

section pi

/-- Independent coordinates `τ d ~ Λ d` for `d` in the list (later entries are overwritten
by earlier ones, which does not matter). -/
def piL (Λ : ℝ → FinDist ℝ) : List ℝ → FinDist (ℝ → ℝ)
  | [] => dirac (fun _ => 0)
  | d :: L => ((piL Λ L).bind (fun _ => Λ d)).map (fun z => Function.update z.1 d z.2)

lemma piL_marg (Λ : ℝ → FinDist ℝ) :
    ∀ (L : List ℝ) (d : ℝ), d ∈ L → ∀ a, (piL Λ L).mass (fun τ => τ d) a = (Λ d).mass id a
  | [], d, hd, _ => absurd hd (List.not_mem_nil)
  | d' :: L, d, hd, a => by
    simp only [piL]
    rw [map_mass, bind_mass]
    by_cases h : d = d'
    · subst h
      simp only [Function.update_self]
      rw [← Finset.sum_mul, (piL Λ L).sum_one, one_mul]; rfl
    · simp only [Function.update_of_ne h, mass_const]
      have hL : d ∈ L := by
        rcases List.mem_cons.1 hd with h' | h'
        · exact absurd h' h
        · exact h'
      rw [← piL_marg Λ L d hL a]
      unfold mass
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp

end pi

/-! ### The table -/

section table

variable {ω : Type*} [DecidableEq α] [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)

/-- The law of `A` given `(W, D) = (w, d)` (a point mass where that has probability `0`). -/
def condA (w : ω) (d : ℝ) : FinDist ℝ :=
  if h : 0 < ∑ x ∈ μ.s.filter (fun x => (W x, D x) = (w, d)), μ.p x then
    (μ.restrict (fun x => (W x, D x) = (w, d)) h).map A
  else dirac 0

lemma condA_mass (w : ω) (d : ℝ) (h : 0 < μ.mass (fun x => (W x, D x)) (w, d)) (a : ℝ) :
    (condA μ W A D w d).mass id a =
      μ.mass (fun x => (W x, D x, A x)) (w, d, a) / μ.mass (fun x => (W x, D x)) (w, d) := by
  unfold condA
  rw [dif_pos (show 0 < ∑ x ∈ μ.s.filter (fun x => (W x, D x) = (w, d)), μ.p x from h),
    map_mass, restrict_mass]
  congr 1
  unfold mass
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_filter, id, Prod.mk.injEq]; tauto

/-- The table space: `x` from `μ`, then independent coordinates given `W x`. -/
def tabSpace : FinDist (α × (ℝ → ℝ)) :=
  μ.bind (fun x => piL (condA μ W A D (W x)) (μ.s.image D).toList)

lemma tab_law : SameLaw (tabSpace μ W A D) (fun z => (W z.1, D z.1, z.2 (D z.1)))
    μ (fun x => (W x, D x, A x)) := by
  rintro ⟨w, d, a⟩
  unfold tabSpace
  rw [bind_mass]
  have hxx : ∀ x ∈ μ.s, (piL (condA μ W A D (W x)) (μ.s.image D).toList).mass
      (fun τ => (W x, D x, τ (D x))) (w, d, a) =
      if (W x, D x) = (w, d) then
        μ.mass (fun x => (W x, D x, A x)) (w, d, a) / μ.mass (fun x => (W x, D x)) (w, d)
      else 0 := by
    intro x hx
    split_ifs with h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have e : (piL (condA μ W A D (W x)) (μ.s.image D).toList).mass
          (fun τ => (W x, D x, τ (D x))) (w, d, a) =
          (piL (condA μ W A D (W x)) (μ.s.image D).toList).mass (fun τ => τ (D x)) a := by
        unfold mass
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext τ; simp [h1, h2]
      rw [e, piL_marg _ _ _ (by simp; exact ⟨x, hx, rfl⟩), h1, h2]
      rw [condA_mass μ W A D w d (by rw [← h1, ← h2]; exact μ.mass_pos _ hx)]
    · unfold mass
      rw [Finset.filter_false_of_mem (fun τ _ => by
        intro he; apply h; simp only [Prod.mk.injEq] at he ⊢; exact ⟨he.1, he.2.1⟩)]
      simp
  rw [Finset.sum_congr rfl fun x hx => by rw [hxx x hx]]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  by_cases h2 : μ.mass (fun x => (W x, D x)) (w, d) = 0
  · have hE : μ.s.filter (fun x => (W x, D x) = (w, d)) = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have := μ.mass_pos (fun x => (W x, D x)) (Finset.mem_filter.1 hx).1
      rw [(Finset.mem_filter.1 hx).2, h2] at this; exact lt_irrefl _ this
    have h3 : μ.mass (fun x => (W x, D x, A x)) (w, d, a) = 0 := by
      unfold mass
      rw [Finset.sum_eq_zero]
      intro x hx
      exfalso
      have : x ∈ μ.s.filter (fun x => (W x, D x) = (w, d)) := by
        simp only [Finset.mem_filter, Prod.mk.injEq] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
      rw [hE] at this; simp at this
    rw [h3]; simp
  · have e : ∑ x ∈ μ.s.filter (fun x => (W x, D x) = (w, d)), μ.p x =
        μ.mass (fun x => (W x, D x)) (w, d) := rfl
    rw [e]; field_simp

lemma tab_ci :
    (tabSpace μ W A D).Hc (fun z => D z.1) (fun z => (W z.1, z.2)) = μ.Hc D W := by
  set ν := tabSpace μ W A D
  have ci := ν.H_ci_of_factor (fun z => D z.1) (fun z => z.2) (fun z => W z.1) (by
    intro z hz
    have e1 : ν.mass (fun z => (D z.1, z.2, W z.1)) (D z.1, z.2, W z.1) =
        ν.mass (fun z => ((D z.1, W z.1), z.2)) ((D z.1, W z.1), z.2) :=
      ν.mass_eq_of_det (F := fun t => ((t.1, t.2.2), t.2.1))
        (G := fun t => (t.1.1, t.2, t.1.2)) (fun _ _ => rfl) (fun _ _ => rfl) hz
    have e2 : ν.mass (fun z => (z.2, W z.1)) (z.2, W z.1) =
        ν.mass (fun z => (W z.1, z.2)) (W z.1, z.2) :=
      ν.mass_eq_of_det (F := Prod.swap) (G := Prod.swap) (fun _ _ => rfl) (fun _ _ => rfl) hz
    have hz1 : z.1 ∈ μ.s := by
      simp only [ν, tabSpace, bind, Finset.mem_biUnion, Finset.mem_image] at hz
      obtain ⟨x, hx, c, -, rfl⟩ := hz; exact hx
    rw [e1, e2]
    unfold ν tabSpace
    rw [bind_mass_pair' (κ := piL (condA μ W A D (W z.1)) (μ.s.image D).toList)
        (F := fun x => (D x, W x)) _ _ _ _
        (fun x' hx' h' => by rw [(Prod.mk.inj h').2]),
      bind_mass_pair' (κ := piL (condA μ W A D (W z.1)) (μ.s.image D).toList)
        (F := W) _ _ _ _
        (fun x' hx' h' => by rw [h']),
      bind_mass_fst _ _ W, bind_mass_fst _ _ (fun x => (D x, W x))]
    ring)
  have hW : ν.H (fun z => W z.1) = μ.H W := SameLaw.H_eq (fun e => bind_mass_fst _ _ W e)
  have hDW : ν.H (fun z => (D z.1, W z.1)) = μ.H (fun x => (D x, W x)) :=
    SameLaw.H_eq (fun e => bind_mass_fst _ _ (fun x => (D x, W x)) e)
  have e1 : ν.H (fun z => (D z.1, W z.1, z.2)) = ν.H (fun z => (D z.1, z.2, W z.1)) :=
    ν.H_eq_of_det (X := fun z => (D z.1, W z.1, z.2)) (Y := fun z => (D z.1, z.2, W z.1))
      (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1)) (fun _ _ => rfl)
      (fun _ _ => rfl)
  have e2 : ν.H (fun z => (W z.1, z.2)) = ν.H (fun z => (z.2, W z.1)) :=
    ν.H_eq_of_det (X := fun z => (W z.1, z.2)) (Y := fun z => (z.2, W z.1))
      Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  unfold Hc
  linarith

end table
end KT.FinDist
