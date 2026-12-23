import FreimanPigarevReverse.FinDist

/-!
# Linear forms, gluing on several coordinates, symmetries, and entropy of named sets

Everything is generic in the number `K` of group coordinates of the sample space `Fin K → G`.

* `extM`: add (or overwrite) the coordinates in a set `S` by conditionally independent gluing.
* `Inv μ τ`: the law `μ` is invariant under the map `τ`; invariance passes to push-forwards and
  to self-gluings along an equivariant key.
* `Hs vec μ S`: the joint entropy of the named linear forms in `S`, with the row types
  `cmi` (submodularity), `Hs_eq_of_detV` (mutual determination) and `detV_decode`
  (an edge of a graph with distinct differences is recovered from its difference).
* `lin`, `sameLaw_lin`, `Hs_eq_of_sameLaw`: equalities of laws of tuples of forms, also between
  two different sample spaces.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}

/-! ### Linear forms -/

/-- Evaluate an integer linear form on a point of `G^K`. -/
def evalv (c : Fin K → ℤ) (ω : Fin K → G) : G := ∑ i, c i • ω i

lemma evalv_add (c d : Fin K → ℤ) (ω : Fin K → G) :
    evalv (c + d) ω = evalv c ω + evalv d ω := by
  simp only [evalv, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma evalv_zsmul (k : ℤ) (c : Fin K → ℤ) (ω : Fin K → G) :
    evalv (k • c) ω = k • evalv c ω := by
  simp only [evalv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma evalv_sub (c d : Fin K → ℤ) (ω : Fin K → G) :
    evalv (c - d) ω = evalv c ω - evalv d ω := by
  simp only [evalv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma evalv_zero (ω : Fin K → G) : evalv (0 : Fin K → ℤ) ω = 0 := by
  simp [evalv]

lemma evalv_unit (c : Fin K → ℤ) (k : Fin K) (hc : ∀ i, c i = if i = k then 1 else 0)
    (ω : Fin K → G) : evalv c ω = ω k := by
  unfold evalv
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma evalv_sum {p : ℕ} (f : Fin p → Fin K → ℤ) (ω : Fin K → G) :
    evalv (∑ j, f j) ω = ∑ j, evalv (f j) ω := by
  unfold evalv
  simp only [Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-! ### Overriding a set of coordinates -/

/-- Replace the coordinates in `S` by those of `v`. -/
def ovr (S : Finset (Fin K)) (ω v : Fin K → G) : Fin K → G := fun i => if i ∈ S then v i else ω i

lemma evalv_ovr_out (c : Fin K → ℤ) (S : Finset (Fin K)) (ω v : Fin K → G)
    (hc : ∀ i ∈ S, c i = 0) : evalv c (ovr S ω v) = evalv c ω := by
  unfold evalv ovr
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · simp [h, hc i h]
  · simp [h]

lemma evalv_ovr_in (c : Fin K → ℤ) (S : Finset (Fin K)) (ω v : Fin K → G)
    (hc : ∀ i ∉ S, c i = 0) : evalv c (ovr S ω v) = evalv c (ovr S 0 v) := by
  unfold evalv ovr
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · simp [h]
  · simp [h, hc i h]

/-! ### Gluing on a set of coordinates -/

section extM

variable {β γ δ ε : Type*} [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-- Overwrite the coordinates in `S` by `out y`, where `y` is glued to the old point along
`f = g` (conditionally independent given the key). -/
def extM (μ : FinDist (Fin K → G)) (ν : FinDist β) (f : (Fin K → G) → γ) (g : β → γ)
    (hfg : ∀ c, μ.mass f c = ν.mass g c) (out : β → Fin K → G) (S : Finset (Fin K)) :
    FinDist (Fin K → G) :=
  (glue μ ν f g hfg).map (fun z => ovr S z.1 (out z.2))

variable {μ : FinDist (Fin K → G)} {ν : FinDist β} {f : (Fin K → G) → γ} {g : β → γ}
  {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → Fin K → G} {S : Finset (Fin K)}

lemma extM_mass (X : (Fin K → G) → δ) (d : δ) :
    (extM μ ν f g hfg out S).mass X d =
      (glue μ ν f g hfg).mass (fun z => X (ovr S z.1 (out z.2))) d :=
  map_mass _ _ _ _

lemma extM_H (X : (Fin K → G) → δ) :
    (extM μ ν f g hfg out S).H X = (glue μ ν f g hfg).H (fun z => X (ovr S z.1 (out z.2))) :=
  map_H _ _ _

lemma extM_mem {ω : Fin K → G} (hω : ω ∈ (extM μ ν f g hfg out S).s) :
    ∃ x ∈ μ.s, ∃ y ∈ ν.s, f x = g y ∧ ω = ovr S x (out y) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hω
  exact ⟨z.1, (glue_mem hz).1, z.2, (glue_mem hz).2, glue_key hz, rfl⟩

/-- A random variable that does not read the coordinates in `S` keeps its law. -/
lemma extM_sameLaw_old (X : (Fin K → G) → δ) (hX : ∀ ω v, X (ovr S ω v) = X ω) :
    SameLaw (extM μ ν f g hfg out S) X μ X := by
  intro d
  rw [extM_mass, (glue μ ν f g hfg).mass_congr (X' := fun z => X z.1)
    (fun z _ => hX z.1 (out z.2))]
  exact glue_mass_fst X d

lemma extM_H_old (X : (Fin K → G) → δ) (hX : ∀ ω v, X (ovr S ω v) = X ω) :
    (extM μ ν f g hfg out S).H X = μ.H X :=
  (extM_sameLaw_old X hX).H_eq

/-- The key together with a function of the new coordinates has its law under `ν`. -/
lemma extM_sameLaw_new (hf : ∀ ω v, f (ovr S ω v) = f ω) (ψ : (Fin K → G) → ε)
    (hψ : ∀ ω v, ψ (ovr S ω v) = ψ (ovr S 0 v)) (Ψ : γ × ε → δ) :
    SameLaw (extM μ ν f g hfg out S) (fun ω => Ψ (f ω, ψ ω)) ν
      (fun y => Ψ (g y, ψ (ovr S 0 (out y)))) := by
  intro d
  rw [extM_mass, (glue μ ν f g hfg).mass_congr
    (X' := fun z => Ψ (g z.2, ψ (ovr S 0 (out z.2)))) ?_]
  · exact glue_mass_snd (fun y => Ψ (g y, ψ (ovr S 0 (out y)))) d
  · intro z hz
    rw [hf z.1 (out z.2), hψ z.1 (out z.2), glue_key hz]

/-- The new coordinates are conditionally independent of the old ones given the key. -/
lemma extM_ci (φ : (Fin K → G) → δ) (hφ : ∀ ω v, φ (ovr S ω v) = φ ω)
    (ψ : (Fin K → G) → ε) (hψ : ∀ ω v, ψ (ovr S ω v) = ψ (ovr S 0 v))
    (hf : ∀ ω v, f (ovr S ω v) = f ω) :
    (extM μ ν f g hfg out S).H (fun ω => (φ ω, ψ ω, f ω)) + (extM μ ν f g hfg out S).H f =
      (extM μ ν f g hfg out S).H (fun ω => (φ ω, f ω)) +
        (extM μ ν f g hfg out S).H (fun ω => (ψ ω, f ω)) := by
  rw [extM_H, extM_H, extM_H, extM_H]
  have e1 : (fun z : (Fin K → G) × β => (φ (ovr S z.1 (out z.2)), ψ (ovr S z.1 (out z.2)),
      f (ovr S z.1 (out z.2)))) = fun z => (φ z.1, ψ (ovr S 0 (out z.2)), f z.1) := by
    funext z
    rw [hφ, hψ, hf]
  have e2 : (fun z : (Fin K → G) × β => f (ovr S z.1 (out z.2))) = fun z => f z.1 := by
    funext z
    rw [hf]
  have e3 : (fun z : (Fin K → G) × β => (φ (ovr S z.1 (out z.2)), f (ovr S z.1 (out z.2)))) =
      fun z => (φ z.1, f z.1) := by
    funext z
    rw [hφ, hf]
  have e4 : (fun z : (Fin K → G) × β => (ψ (ovr S z.1 (out z.2)), f (ovr S z.1 (out z.2)))) =
      fun z => (ψ (ovr S 0 (out z.2)), f z.1) := by
    funext z
    rw [hψ, hf]
  rw [e1, e2, e3, e4]
  exact glue_ci φ (fun y => ψ (ovr S 0 (out y)))

end extM

/-! ### Invariance of a law -/

section inv

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The law `μ` is invariant under `τ`. -/
def Inv (μ : FinDist α) (τ : α → α) : Prop := SameLaw μ id μ τ

lemma Inv.sameLaw {μ : FinDist α} {τ : α → α} (h : Inv μ τ) (X : α → β) :
    SameLaw μ X μ (fun x => X (τ x)) :=
  h.comp X

/-- Expectations are invariant. -/
lemma sum_inv {μ : FinDist α} {τ : α → α} (h : Inv μ τ) (F : α → ℝ) :
    ∑ x ∈ μ.s, μ.p x * F (τ x) = ∑ x ∈ μ.s, μ.p x * F x := by
  have e1 := μ.sum_comp τ F
  have e2 := μ.sum_comp id F
  simp only [id] at e2
  rw [e1, e2]
  have h1 : ∑ b ∈ μ.s.image τ, μ.mass τ b * F b =
      ∑ b ∈ μ.s.image τ ∪ μ.s.image id, μ.mass τ b * F b := by
    apply Finset.sum_subset Finset.subset_union_left
    intro b _ hb
    rw [μ.mass_eq_zero τ hb, zero_mul]
  have h2 : ∑ b ∈ μ.s.image id, μ.mass id b * F b =
      ∑ b ∈ μ.s.image τ ∪ μ.s.image id, μ.mass id b * F b := by
    apply Finset.sum_subset Finset.subset_union_right
    intro b _ hb
    rw [μ.mass_eq_zero id hb, zero_mul]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun b _ => by rw [← h b]

/-- Invariance passes to a push-forward by an equivariant map. -/
lemma inv_map {ν : FinDist α} {τ : α → α} (h : Inv ν τ) (M : α → β) (τ' : β → β)
    (hM : ∀ z ∈ ν.s, M (τ z) = τ' (M z)) : Inv (ν.map M) τ' := by
  intro t
  show (ν.map M).mass id t = (ν.map M).mass τ' t
  rw [map_mass, map_mass]
  have h1 : ν.mass (fun x => τ' (M x)) t = ν.mass (fun x => M (τ x)) t :=
    ν.mass_congr (fun z hz => (hM z hz).symm) t
  rw [h1]
  exact (h.sameLaw M) t

lemma glue_self_swap (μ : FinDist α) (f : α → γ) {δ : Type*} [DecidableEq δ] (Ψ : α × α → δ)
    (t : δ) : (glue μ μ f f (fun _ => rfl)).mass (fun z => Ψ (z.2, z.1)) t =
      (glue μ μ f f (fun _ => rfl)).mass Ψ t := by
  rw [glue_mass, glue_mass, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f x = f y
  · by_cases hΨ : Ψ (x, y) = t
    · rw [if_pos ⟨h.symm, hΨ⟩, if_pos ⟨h, hΨ⟩, h, mul_comm (μ.p y)]
    · rw [if_neg (fun c => hΨ c.2), if_neg (fun c => hΨ c.2)]
  · rw [if_neg (fun c => h c.1.symm), if_neg (fun c => h c.1)]

/-- A self-gluing is invariant under exchanging the two factors. -/
lemma glue_swap_inv (μ : FinDist α) (f : α → γ) :
    Inv (glue μ μ f f (fun _ => rfl)) Prod.swap := by
  intro t
  exact (glue_self_swap μ f id t).symm

/-- A self-gluing along an equivariant key inherits the invariance of the factors. -/
lemma inv_glue_self {μ : FinDist α} {τ : α → α} (h : Inv μ τ) (f : α → γ) (Φ : γ → γ)
    (hΦ : Injective Φ) (hf : ∀ x, f (τ x) = Φ (f x)) :
    Inv (glue μ μ f f (fun _ => rfl)) (Prod.map τ τ) := by
  intro t
  show (glue μ μ f f _).mass id t = (glue μ μ f f _).mass (Prod.map τ τ) t
  rw [glue_mass, glue_mass]
  have hm : ∀ x, μ.mass f (f (τ x)) = μ.mass f (f x) := by
    intro x
    have key := sum_inv h (fun y => if f y = Φ (f x) then (1 : ℝ) else 0)
    have e1 : ∀ y, (if f (τ y) = Φ (f x) then (1 : ℝ) else 0) = if f y = f x then 1 else 0 := by
      intro y
      rw [hf y]
      by_cases hy : f y = f x
      · rw [if_pos (by rw [hy]), if_pos hy]
      · rw [if_neg (fun e => hy (hΦ e)), if_neg hy]
    simp only [e1, mul_ite, mul_one, mul_zero] at key
    rw [← Finset.sum_filter, ← Finset.sum_filter] at key
    rw [hf x]
    unfold mass
    rw [← key]
  let W : α × α → ℝ := fun z => if f z.1 = f z.2 ∧ z = t then 1 / μ.mass f (f z.1) else 0
  have hL : ∀ x ∈ μ.s, ∀ y ∈ μ.s,
      (if f x = f y ∧ id (x, y) = t then μ.p x * μ.p y / μ.mass f (f x) else 0) =
        μ.p x * (μ.p y * W (x, y)) := by
    intro x _ y _
    simp only [W, id]
    split_ifs <;> ring
  have hR : ∀ x ∈ μ.s, ∀ y ∈ μ.s,
      (if f x = f y ∧ Prod.map τ τ (x, y) = t then μ.p x * μ.p y / μ.mass f (f x) else 0) =
        μ.p x * (μ.p y * W (τ x, τ y)) := by
    intro x _ y _
    have e1 : f x = f y ↔ f (τ x) = f (τ y) := by
      rw [hf, hf]
      exact hΦ.eq_iff.symm
    simp only [W, Prod.map_apply]
    by_cases hc : f x = f y ∧ (τ x, τ y) = t
    · rw [if_pos hc, if_pos ⟨e1.1 hc.1, hc.2⟩, hm x]
      ring
    · rw [if_neg hc, if_neg (fun h' => hc ⟨e1.2 h'.1, h'.2⟩)]
      ring
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hL x hx y hy,
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hR x hx y hy]
  simp_rw [← Finset.mul_sum]
  have inner : ∀ x, ∑ y ∈ μ.s, μ.p y * W (τ x, τ y) = ∑ y ∈ μ.s, μ.p y * W (τ x, y) :=
    fun x => sum_inv h (fun y => W (τ x, y))
  simp_rw [inner]
  exact (sum_inv h (fun x => ∑ y ∈ μ.s, μ.p y * W (x, y))).symm

/-- An invariant law has an invariant support. -/
lemma Inv.mem {μ : FinDist α} {τ : α → α} (h : Inv μ τ) {x : α} (hx : x ∈ μ.s) : τ x ∈ μ.s := by
  have h1 : 0 < μ.mass τ (τ x) := μ.mass_pos τ hx
  rw [← h (τ x)] at h1
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (μ.mem_image_of_mass_pos id h1)
  rw [← hyx]
  exact hy

end inv

section extInv

variable {γ : Type*} [DecidableEq γ]
variable {μ : FinDist (Fin K → G)} {f : (Fin K → G) → γ} {out : (Fin K → G) → Fin K → G}
  {S : Finset (Fin K)}

/-- A self-extension is invariant under any map that exchanges the two glued points. -/
lemma extM_self_inv (θ : (Fin K → G) → (Fin K → G))
    (hθ : ∀ x ∈ μ.s, ∀ x' ∈ μ.s, f x = f x' → θ (ovr S x (out x')) = ovr S x' (out x)) :
    Inv (extM μ μ f f (fun _ => rfl) out S) θ := by
  apply inv_map (glue_swap_inv μ f)
  intro z hz
  have hk := glue_key hz
  have hm := glue_mem hz
  exact (hθ z.1 hm.1 z.2 hm.2 hk).symm

/-- A self-extension along an equivariant key keeps an invariance of the old law. -/
lemma extM_self_perm {τ : (Fin K → G) → (Fin K → G)} (h : Inv μ τ) (Φ : γ → γ)
    (hΦ : Injective Φ) (hf : ∀ x, f (τ x) = Φ (f x)) (θ : (Fin K → G) → (Fin K → G))
    (hθ : ∀ x x', ovr S (τ x) (out (τ x')) = θ (ovr S x (out x'))) :
    Inv (extM μ μ f f (fun _ => rfl) out S) θ := by
  apply inv_map (inv_glue_self h f Φ hΦ hf)
  intro z _
  exact hθ z.1 z.2

end extInv

/-! ### Duplicating one coordinate -/

section dup

/-- All coordinates except `i` and `k`. -/
def keyX (i k : Fin K) (ω : Fin K → G) : Fin K → G := ovr {i, k} ω 0

/-- Coordinate `k` becomes a copy of coordinate `i`, conditionally independent of it given all
other coordinates. -/
def dup (μ : FinDist (Fin K → G)) (i k : Fin K) : FinDist (Fin K → G) :=
  extM μ μ (keyX i k) (keyX i k) (fun _ => rfl) (fun ω _ => ω i) {k}

lemma keyX_ovr (i k : Fin K) (ω v : Fin K → G) : keyX i k (ovr {k} ω v) = keyX i k ω := by
  funext c
  unfold keyX ovr
  by_cases hc : c ∈ ({i, k} : Finset (Fin K))
  · simp [hc]
  · have hck : c ∉ ({k} : Finset (Fin K)) := by
      intro h
      apply hc
      simp only [Finset.mem_singleton] at h
      simp [h]
    simp [hc, hck]

/-- Exchanging the original and the copy preserves the law. -/
lemma dup_swap (μ : FinDist (Fin K → G)) {i k : Fin K} (hik : i ≠ k) :
    Inv (dup μ i k) (fun ω => ω ∘ Equiv.swap i k) := by
  apply extM_self_inv
  intro x _ x' _ hxx'
  funext c
  simp only [comp_apply, ovr, Finset.mem_singleton]
  by_cases hck : c = k
  · subst hck
    rw [Equiv.swap_apply_right]
    simp [hik]
  · by_cases hci : c = i
    · subst hci
      rw [Equiv.swap_apply_left]
      simp [hck]
    · rw [Equiv.swap_apply_of_ne_of_ne hci hck]
      simp only [hck, if_false]
      have := congrFun hxx' c
      unfold keyX ovr at this
      have hc2 : c ∉ ({i, k} : Finset (Fin K)) := by simp [hci, hck]
      simpa [hc2] using this

/-- Duplicating keeps an invariance under a permutation fixing `i` and `k`. -/
lemma dup_perm {μ : FinDist (Fin K → G)} {i k : Fin K} (π : Equiv.Perm (Fin K))
    (hi : π i = i) (hk : π k = k) (h : Inv μ (fun ω => ω ∘ π)) :
    Inv (dup μ i k) (fun ω => ω ∘ π) := by
  have hmem : ∀ c, π c ∈ ({i, k} : Finset (Fin K)) ↔ c ∈ ({i, k} : Finset (Fin K)) := by
    intro c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h1 | h1)
      · left
        exact π.injective (h1.trans hi.symm)
      · right
        exact π.injective (h1.trans hk.symm)
    · rintro (h1 | h1)
      · left
        rw [h1, hi]
      · right
        rw [h1, hk]
  apply extM_self_perm h (fun ω => ω ∘ π)
  · intro a b hab
    funext c
    have := congrFun hab (π.symm c)
    simpa using this
  · intro x
    funext c
    simp only [keyX, ovr, comp_apply, Pi.zero_apply]
    by_cases hc : c ∈ ({i, k} : Finset (Fin K))
    · rw [if_pos hc, if_pos ((hmem c).2 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc ((hmem c).1 h'))]
  · intro x x'
    funext c
    simp only [ovr, comp_apply, Finset.mem_singleton]
    by_cases hc : c = k
    · subst hc
      rw [hk]
      simp [hi]
    · have : π c ≠ k := fun h' => hc (π.injective (h'.trans hk.symm))
      simp [hc, this]

end dup

/-- Adding a variable does not decrease entropy. -/
lemma H_le_pair {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (μ : FinDist α) (X : α → β)
    (Y : α → γ) : μ.H Y ≤ μ.H (fun x => (X x, Y x)) := by
  rw [μ.H_eq Y, μ.H_eq (fun x => (X x, Y x))]
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (μ.pos x hx).le
  have hp : 0 < μ.mass (fun x => (X x, Y x)) (X x, Y x) := μ.mass_pos (fun x => (X x, Y x)) hx
  apply Real.log_le_log hp
  unfold mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [Finset.mem_filter, Prod.mk.injEq] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩
  · intro y hy _
    exact (μ.pos y (Finset.mem_filter.1 hy).1).le

/-! ### Entropy of named sets of linear forms -/

section named

variable {N : ℕ} (vec : Fin N → Fin K → ℤ)

/-- The value of the named form `n`. -/
def val (n : Fin N) (ω : Fin K → G) : G := evalv (vec n) ω

/-- The tuple of the named forms in `S` (zero outside `S`). -/
def tup (S : Finset (Fin N)) (ω : Fin K → G) : Fin N → G :=
  fun n => if n ∈ S then val vec n ω else 0

/-- Joint entropy of the forms named in `S`. -/
def Hs (μ : FinDist (Fin K → G)) (S : Finset (Fin N)) : ℝ := μ.H (tup vec S)

/-- Restriction of a tuple to a set of names. -/
def restr (S : Finset (Fin N)) (t : Fin N → G) : Fin N → G := fun n => if n ∈ S then t n else 0

variable {vec}

lemma tup_sub {S T : Finset (Fin N)} (h : S ⊆ T) (ω : Fin K → G) :
    tup vec S ω = restr S (tup vec T ω) := by
  funext n
  unfold tup restr
  by_cases hn : n ∈ S
  · simp [hn, h hn]
  · simp [hn]

lemma Hs_empty (μ : FinDist (Fin K → G)) : Hs vec μ ∅ = 0 := by
  unfold Hs
  have : tup vec (∅ : Finset (Fin N)) = fun _ => (0 : Fin N → G) := by
    funext ω n
    simp [tup]
  rw [this, μ.H_const]

lemma Hs_union2 (μ : FinDist (Fin K → G)) (a c : Finset (Fin N)) :
    Hs vec μ (a ∪ c) = μ.H (fun ω => (tup vec a ω, tup vec c ω)) := by
  unfold Hs
  apply μ.H_eq_of_det (fun t => (restr a t, restr c t))
    (fun p n => if n ∈ a then p.1 n else p.2 n)
  · intro ω _
    exact Prod.ext (tup_sub (vec := vec) Finset.subset_union_left ω)
      (tup_sub (vec := vec) Finset.subset_union_right ω)
  · intro ω _
    funext n
    by_cases ha : n ∈ a
    · simp [tup, ha]
    · by_cases hc : n ∈ c
      · simp [tup, ha, hc]
      · simp [tup, ha, hc]

lemma Hs_union3 (μ : FinDist (Fin K → G)) (a b c : Finset (Fin N)) :
    Hs vec μ (a ∪ b ∪ c) = μ.H (fun ω => (tup vec a ω, tup vec b ω, tup vec c ω)) := by
  unfold Hs
  apply μ.H_eq_of_det (fun t => (restr a t, restr b t, restr c t))
    (fun p n => if n ∈ a then p.1 n else if n ∈ b then p.2.1 n else p.2.2 n)
  · intro ω _
    exact Prod.ext (tup_sub (vec := vec) (show a ⊆ a ∪ b ∪ c from fun x hx => by simp [hx]) ω)
      (Prod.ext (tup_sub (vec := vec) (show b ⊆ a ∪ b ∪ c from fun x hx => by simp [hx]) ω)
        (tup_sub (vec := vec) (show c ⊆ a ∪ b ∪ c from fun x hx => by simp [hx]) ω))
  · intro ω _
    funext n
    by_cases ha : n ∈ a
    · simp [tup, ha]
    · by_cases hb : n ∈ b
      · simp [tup, ha, hb]
      · by_cases hc : n ∈ c
        · simp [tup, ha, hb, hc]
        · simp [tup, ha, hb, hc]

/-- Submodularity row: conditional mutual information is nonnegative. -/
theorem cmi (μ : FinDist (Fin K → G)) (a b c ac bc abc : Finset (Fin N))
    (h1 : a ∪ c = ac) (h2 : b ∪ c = bc) (h3 : a ∪ b ∪ c = abc) :
    0 ≤ Hs vec μ ac + Hs vec μ bc - Hs vec μ c - Hs vec μ abc := by
  subst h1 h2 h3
  have hs := μ.H_submod (tup vec a) (tup vec b) (tup vec c)
  rw [Hs_union3 μ a b c, Hs_union2 μ a c, Hs_union2 μ b c]
  unfold Hs
  linarith

/-- Subadditivity. -/
theorem cmi0 (μ : FinDist (Fin K → G)) (a b ab : Finset (Fin N)) (h : a ∪ b = ab) :
    0 ≤ Hs vec μ a + Hs vec μ b - Hs vec μ ab := by
  have := cmi (vec := vec) μ a b ∅ a b ab (by simp) (by simp) (by simp [h])
  rw [Hs_empty] at this
  linarith

/-- Monotonicity. -/
theorem Hs_mono (μ : FinDist (Fin K → G)) (a b : Finset (Fin N)) (h : a ⊆ b) :
    Hs vec μ a ≤ Hs vec μ b := by
  have e : b ∪ a = b := Finset.union_eq_left.2 h
  have h1 := Hs_union2 (vec := vec) μ b a
  rw [e] at h1
  rw [h1]
  exact H_le_pair μ (tup vec b) (tup vec a)

/-! ### Mutual determination -/

variable (vec) in
/-- The linear form `c` is a function of the forms named in `a`, on the support of `μ`. -/
def DetV (μ : FinDist (Fin K → G)) (a : Finset (Fin N)) (c : Fin K → ℤ) : Prop :=
  ∃ F : (Fin N → G) → G, ∀ ω ∈ μ.s, evalv c ω = F (tup vec a ω)

variable {μ : FinDist (Fin K → G)} {a b : Finset (Fin N)}

lemma detV_mem {n : Fin N} (hn : n ∈ a) : DetV vec μ a (vec n) :=
  ⟨fun t => t n, fun ω _ => by simp [tup, hn, val]⟩

lemma detV_add {c d : Fin K → ℤ} (h1 : DetV vec μ a c) (h2 : DetV vec μ a d) :
    DetV vec μ a (c + d) := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨F', hF'⟩ := h2
  exact ⟨fun t => F t + F' t, fun ω hω => by rw [evalv_add, hF ω hω, hF' ω hω]⟩

lemma detV_zsmul (k : ℤ) {c : Fin K → ℤ} (h : DetV vec μ a c) : DetV vec μ a (k • c) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun t => k • F t, fun ω hω => by rw [evalv_zsmul, hF ω hω]⟩

lemma detV_zero : DetV vec μ a (0 : Fin K → ℤ) :=
  ⟨fun _ => 0, fun ω _ => evalv_zero ω⟩

/-- A form that is constant on the support is determined by anything. -/
lemma detV_const {c : Fin K → ℤ} (v : G) (h : ∀ ω ∈ μ.s, evalv c ω = v) : DetV vec μ a c :=
  ⟨fun _ => v, h⟩

/-- Mutually determined sets have equal entropy. -/
theorem Hs_eq_of_detV (h1 : ∀ n ∈ b, DetV vec μ a (vec n)) (h2 : ∀ n ∈ a, DetV vec μ b (vec n)) :
    Hs vec μ a = Hs vec μ b := by
  classical
  choose F hF using h1
  choose F' hF' using h2
  unfold Hs
  apply μ.H_eq_of_det (fun t n => if h : n ∈ b then F n h t else 0)
    (fun t n => if h : n ∈ a then F' n h t else 0)
  · intro ω hω
    funext n
    unfold tup
    by_cases hn : n ∈ b
    · simp only [hn, dif_pos, if_true]
      exact hF n hn ω hω
    · simp [hn]
  · intro ω hω
    funext n
    unfold tup
    by_cases hn : n ∈ a
    · simp only [hn, dif_pos, if_true]
      exact hF' n hn ω hω
    · simp [hn]

/-! ### Graphs with distinct differences -/

/-- In `E`, the difference of an edge determines the edge. -/
def Decodes (E : Finset (G × G)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, e.1 - e.2 = e'.1 - e'.2 → e = e'

variable (vec) in
/-- The pair of named forms `(p, q)` is an edge of `E` on the support. -/
def EdgeIn (E : Finset (G × G)) (μ : FinDist (Fin K → G)) (p q : Fin N) : Prop :=
  ∀ ω ∈ μ.s, (val vec p ω, val vec q ω) ∈ E

lemma detV_decode {E : Finset (G × G)} {p q : Fin N} (hE : Decodes E)
    (he : EdgeIn vec E μ p q) (h : DetV vec μ a (vec p - vec q)) :
    DetV vec μ a (vec p) ∧ DetV vec μ a (vec q) := by
  classical
  obtain ⟨F, hF⟩ := h
  let dec : G → G × G := fun d => if hd : ∃ e ∈ E, e.1 - e.2 = d then hd.choose else 0
  have key : ∀ ω ∈ μ.s, dec (F (tup vec a ω)) = (val vec p ω, val vec q ω) := by
    intro ω hω
    have hmem := he ω hω
    have hdiff : val vec p ω - val vec q ω = F (tup vec a ω) := by
      rw [← hF ω hω, evalv_sub]
      rfl
    have hd : ∃ e ∈ E, e.1 - e.2 = F (tup vec a ω) := ⟨_, hmem, hdiff⟩
    simp only [dec, dif_pos hd]
    exact hE _ hd.choose_spec.1 _ hmem (by rw [hd.choose_spec.2]; exact hdiff.symm)
  refine ⟨⟨fun t => (dec (F t)).1, fun ω hω => ?_⟩, ⟨fun t => (dec (F t)).2, fun ω hω => ?_⟩⟩
  · show evalv (vec p) ω = (dec (F (tup vec a ω))).1
    rw [key ω hω]
    rfl
  · show evalv (vec q) ω = (dec (F (tup vec a ω))).2
    rw [key ω hω]
    rfl

/-! ### Bounds by the size of a range -/

lemma Hs_single (μ : FinDist (Fin K → G)) (n : Fin N) : Hs vec μ {n} = μ.H (val vec n) := by
  unfold Hs
  apply μ.H_eq_of_det (fun t => t n) (fun v m => if m = n then v else 0)
  · intro ω _
    simp [tup]
  · intro ω _
    funext m
    by_cases hm : m = n
    · subst hm
      simp [tup]
    · simp [tup, hm]

/-- A form with values in `A` has entropy at most `log |A|`. -/
theorem Hs_le_log (μ : FinDist (Fin K → G)) (n : Fin N) (A : Finset G)
    (h : ∀ ω ∈ μ.s, val vec n ω ∈ A) : Hs vec μ {n} ≤ Real.log A.card := by
  rw [Hs_single]
  refine (μ.H_le_log_card _).trans ?_
  have hsub : μ.s.image (val vec n) ⊆ A := by
    intro b hb
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hb
    exact h ω hω
  have hpos : (0 : ℝ) < (μ.s.image (val vec n)).card := by
    exact_mod_cast (μ.s_nonempty.image _).card_pos
  apply Real.log_le_log hpos
  exact_mod_cast Finset.card_le_card hsub

/-! ### Transport across a gluing step -/

lemma tup_ovr {S : Finset (Fin N)} {T : Finset (Fin K)} (hS : ∀ n ∈ S, ∀ i ∈ T, vec n i = 0)
    (ω v : Fin K → G) : tup vec S (ovr T ω v) = tup vec S ω := by
  funext n
  unfold tup val
  by_cases hn : n ∈ S
  · simp only [hn, if_true]
    exact evalv_ovr_out _ _ _ _ (hS n hn)
  · simp [hn]

lemma tup_ovr_in {S : Finset (Fin N)} {T : Finset (Fin K)} (hS : ∀ n ∈ S, ∀ i ∉ T, vec n i = 0)
    (ω v : Fin K → G) : tup vec S (ovr T ω v) = tup vec S (ovr T 0 v) := by
  funext n
  unfold tup val
  by_cases hn : n ∈ S
  · simp only [hn, if_true]
    exact evalv_ovr_in _ _ _ _ (hS n hn)
  · simp [hn]

section ext

variable {β γ : Type*} [DecidableEq γ] {ν : FinDist β} {f : (Fin K → G) → γ} {g : β → γ}
  {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → Fin K → G} {T : Finset (Fin K)}

lemma Hs_extM_old {S : Finset (Fin N)} (hS : ∀ n ∈ S, ∀ i ∈ T, vec n i = 0) :
    Hs vec (extM μ ν f g hfg out T) S = Hs vec μ S := by
  unfold Hs
  exact extM_H_old (tup vec S) (tup_ovr hS)

/-- Conditional independence of the new coordinates, for named sets: `P` does not read `T`,
`Z` reads only `T`, and `C` is equivalent to the key on the support. -/
theorem extM_ci_Hs (P C Z : Finset (Fin N)) (hP : ∀ n ∈ P, ∀ i ∈ T, vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ T, vec n i = 0) (F1 : (Fin N → G) → γ) (F2 : γ → (Fin N → G))
    (hF1 : ∀ ω ∈ (extM μ ν f g hfg out T).s, f ω = F1 (tup vec C ω))
    (hF2 : ∀ ω ∈ (extM μ ν f g hfg out T).s, tup vec C ω = F2 (f ω))
    (hf : ∀ ω v, f (ovr T ω v) = f ω) :
    Hs vec (extM μ ν f g hfg out T) (P ∪ C) + Hs vec (extM μ ν f g hfg out T) (Z ∪ C)
      - Hs vec (extM μ ν f g hfg out T) C - Hs vec (extM μ ν f g hfg out T) (P ∪ Z ∪ C) = 0 := by
  set μ' := extM μ ν f g hfg out T with hμ'
  have hci := extM_ci (hfg := hfg) (out := out) (tup vec P) (tup_ovr hP) (tup vec Z)
    (tup_ovr_in hZ) hf
  rw [← hμ'] at hci
  have e1 : Hs vec μ' C = μ'.H f := by
    unfold Hs
    exact μ'.H_eq_of_det F1 F2 hF1 hF2
  have e2 : Hs vec μ' (P ∪ C) = μ'.H (fun ω => (tup vec P ω, f ω)) := by
    rw [Hs_union2]
    exact μ'.H_eq_of_det (fun p => (p.1, F1 p.2)) (fun p => (p.1, F2 p.2))
      (fun ω hω => by rw [hF1 ω hω]) (fun ω hω => by rw [hF2 ω hω])
  have e3 : Hs vec μ' (Z ∪ C) = μ'.H (fun ω => (tup vec Z ω, f ω)) := by
    rw [Hs_union2]
    exact μ'.H_eq_of_det (fun p => (p.1, F1 p.2)) (fun p => (p.1, F2 p.2))
      (fun ω hω => by rw [hF1 ω hω]) (fun ω hω => by rw [hF2 ω hω])
  have e4 : Hs vec μ' (P ∪ Z ∪ C) = μ'.H (fun ω => (tup vec P ω, tup vec Z ω, f ω)) := by
    rw [Hs_union3]
    exact μ'.H_eq_of_det (fun p => (p.1, p.2.1, F1 p.2.2)) (fun p => (p.1, p.2.1, F2 p.2.2))
      (fun ω hω => by rw [hF1 ω hω]) (fun ω hω => by rw [hF2 ω hω])
  rw [e1, e2, e3, e4]
  linarith

end ext

end named

/-! ### Tuples of linear forms and their laws -/

section lin

/-- The tuple of linear forms given by the rows of `M`. -/
def lin {p : ℕ} (M : Fin p → Fin K → ℤ) (ω : Fin K → G) : Fin p → G :=
  fun i => evalv (M i) ω

/-- An integer matrix acting on a tuple. -/
def lapp {p q : ℕ} (T : Fin q → Fin p → ℤ) (x : Fin p → G) : Fin q → G :=
  fun i => ∑ j, T i j • x j

/-- Product of an integer matrix with the rows of `M`. -/
def mmul {p q : ℕ} (T : Fin q → Fin p → ℤ) (M : Fin p → Fin K → ℤ) : Fin q → Fin K → ℤ :=
  fun i => ∑ j, T i j • M j

lemma lin_mmul {p q : ℕ} (T : Fin q → Fin p → ℤ) (M : Fin p → Fin K → ℤ) :
    (lin (mmul T M) : (Fin K → G) → Fin q → G) = fun ω => lapp T (lin M ω) := by
  funext ω i
  simp only [lin, mmul, lapp, evalv_sum, evalv_zsmul]

/-- Composition of linear maps of the sample space. -/
lemma evalv_lin {K' : ℕ} (c : Fin K → ℤ) (Θ : Fin K → Fin K' → ℤ) (ω : Fin K' → G) :
    evalv c (lin Θ ω) = evalv (∑ i, c i • Θ i) ω := by
  rw [evalv_sum]
  unfold evalv lin
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [evalv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

variable {α : Type*} {K' : ℕ} {μ : FinDist (Fin K → G)} {ν : FinDist α}

/-- An equality of laws passes to integer images. -/
theorem sameLaw_mmul {p q : ℕ} {M : Fin p → Fin K → ℤ} {X : α → Fin p → G}
    (h : SameLaw μ (lin M) ν X) (T : Fin q → Fin p → ℤ) {P : Fin q → Fin K → ℤ}
    (hP : P = mmul T M) : SameLaw μ (lin P) ν (fun y => lapp T (X y)) := by
  subst hP
  rw [lin_mmul]
  exact h.comp (lapp T)

/-- An equality of laws between two tuples of forms passes to integer images. -/
theorem sameLaw_lin {μ' : FinDist (Fin K' → G)} {p q : ℕ} {M : Fin p → Fin K → ℤ}
    {M' : Fin p → Fin K' → ℤ} (h : SameLaw μ (lin M) μ' (lin M')) (T : Fin q → Fin p → ℤ)
    {P : Fin q → Fin K → ℤ} {P' : Fin q → Fin K' → ℤ}
    (hP : P = mmul T M) (hP' : P' = mmul T M') : SameLaw μ (lin P) μ' (lin P') := by
  subst hP'
  rw [lin_mmul]
  exact sameLaw_mmul h T hP

variable {N : ℕ} {vec : Fin N → Fin K → ℤ}

/-- The entropy of a named set is the entropy of any tuple that lists it. -/
theorem Hs_eq_H_lin {q : ℕ} (σ : Fin q → Fin N) (S : Finset (Fin N))
    (hS : S = Finset.univ.image σ) :
    Hs vec μ S = μ.H (lin (fun i => vec (σ i))) := by
  classical
  unfold Hs
  have hmem : ∀ n, n ∈ S ↔ ∃ i, σ i = n := by
    intro n
    rw [hS]
    simp
  apply μ.H_eq_of_det (fun t i => t (σ i))
    (fun x n => if h : ∃ i, σ i = n then x h.choose else 0)
  · intro ω _
    funext i
    simp only [lin, tup, val]
    rw [if_pos ((hmem _).2 ⟨i, rfl⟩)]
  · intro ω _
    funext n
    by_cases hn : n ∈ S
    · have he := (hmem n).1 hn
      simp only [tup, val, lin, hn, if_true, dif_pos he]
      rw [he.choose_spec]
    · have he : ¬ ∃ i, σ i = n := fun h => hn ((hmem n).2 h)
      simp only [tup, hn, if_false, dif_neg he]

/-- Named sets listed by tuples with the same law have the same entropy. -/
theorem Hs_eq_of_sameLaw {N' : ℕ} {vec' : Fin N' → Fin K' → ℤ} {μ' : FinDist (Fin K' → G)}
    {q : ℕ} (σ : Fin q → Fin N) (σ' : Fin q → Fin N') (S : Finset (Fin N)) (S' : Finset (Fin N'))
    (h : SameLaw μ (lin (fun i => vec (σ i))) μ' (lin (fun i => vec' (σ' i))))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ') :
    Hs vec μ S = Hs vec' μ' S' := by
  rw [Hs_eq_H_lin σ S hS, Hs_eq_H_lin σ' S' hS']
  exact h.H_eq

end lin

/-! ### Small tools for generated proofs -/

section tools

variable {N : ℕ} {vec : Fin N → Fin K → ℤ}

/-- A list of facts. -/
def AllP {α : Type*} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: l => P x ∧ AllP P l

lemma AllP.mem {α : Type*} {P : α → Prop} : ∀ {l : List α}, AllP P l → ∀ x ∈ l, P x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, h, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact AllP.mem h.2 x hx

lemma forall_mem_of_list {P : Fin N → Prop} (S : Finset (Fin N)) (l : List (Fin N))
    (hS : ∀ n ∈ S, n ∈ l) (h : AllP P l) : ∀ n ∈ S, P n :=
  fun n hn => h.mem n (hS n hn)

variable (vec) in
/-- An integer combination of named forms. -/
def combo : List (ℤ × Fin N) → Fin K → ℤ
  | [] => 0
  | p :: l => p.1 • vec p.2 + combo l

lemma detV_combo {μ : FinDist (Fin K → G)} {a : Finset (Fin N)} :
    ∀ l : List (ℤ × Fin N), AllP (fun p => DetV vec μ a (vec p.2)) l → DetV vec μ a (combo vec l)
  | [], _ => ⟨fun _ => 0, fun ω _ => by simp [combo, evalv]⟩
  | p :: l, h => detV_add (detV_zsmul p.1 h.1) (detV_combo l h.2)

lemma detV_of_combo {μ : FinDist (Fin K → G)} {a : Finset (Fin N)} (l : List (ℤ × Fin N))
    (h : AllP (fun p => DetV vec μ a (vec p.2)) l) (c : Fin K → ℤ) (hc : combo vec l = c) :
    DetV vec μ a c :=
  hc ▸ detV_combo l h

end tools

end FP
