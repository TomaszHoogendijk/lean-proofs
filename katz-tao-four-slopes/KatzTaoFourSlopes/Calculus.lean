import KatzTaoFourSlopes.Construction

/-!
# Entropy of sets of named linear forms

Each certificate variable is an integer linear form `vec n` in the ten coordinates.
`Hs μ S` is the joint entropy of the forms named in `S`.  This file proves the three
kinds of certificate rows in general form: conditional mutual information is nonnegative
(`cmi`), mutually determined sets have equal entropy (`Hs_eq_of_detV`), and the
difference decoder of the original law recovers an edge from its difference
(`detV_decode`).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace KT

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {N : ℕ} (vec : Fin N → Fin 10 → ℤ)

/-- The value of the named linear form `n`. -/
def val (n : Fin N) (ω : Fin 10 → G) : G := evalv (vec n) ω

/-- The tuple of the named forms in `S` (zero outside `S`). -/
def tup (S : Finset (Fin N)) (ω : Fin 10 → G) : Fin N → G :=
  fun n => if n ∈ S then val vec n ω else 0

/-- The list of values of the named forms in `l`. -/
def tupL (l : List (Fin N)) (ω : Fin 10 → G) : List G := l.map (fun n => val vec n ω)

/-- Joint entropy of the forms named in `S`. -/
def Hs (μ : FinDist (Fin 10 → G)) (S : Finset (Fin N)) : ℝ := μ.H (tup vec S)

/-- Restriction of a tuple to a set of names. -/
def restr (S : Finset (Fin N)) (t : Fin N → G) : Fin N → G := fun n => if n ∈ S then t n else 0

variable {vec}

lemma tup_sub {S T : Finset (Fin N)} (h : S ⊆ T) (ω : Fin 10 → G) :
    tup vec S ω = restr S (tup vec T ω) := by
  funext n
  unfold tup restr
  by_cases hn : n ∈ S
  · simp [hn, h hn]
  · simp [hn]

lemma Hs_eq_HL (μ : FinDist (Fin 10 → G)) (S : Finset (Fin N)) (l : List (Fin N))
    (h : ∀ n, n ∈ S ↔ n ∈ l) : Hs vec μ S = μ.H (tupL vec l) := by
  unfold Hs
  apply μ.H_eq_of_det (fun t => l.map t)
    (fun xs n => if n ∈ S then xs.getD (l.idxOf n) 0 else 0)
  · intro ω _
    unfold tupL
    apply List.map_congr_left
    intro n hn
    simp [tup, (h n).2 hn]
  · intro ω _
    funext n
    unfold tup tupL
    by_cases hn : n ∈ S
    · have hl : n ∈ l := (h n).1 hn
      have hlt : l.idxOf n < l.length := List.idxOf_lt_length_iff.2 hl
      simp only [hn, if_true]
      rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
        List.getElem_idxOf]
    · simp [hn]

lemma Hs_empty (μ : FinDist (Fin 10 → G)) : Hs vec μ ∅ = 0 := by
  unfold Hs
  have : tup vec (∅ : Finset (Fin N)) = fun _ => (0 : Fin N → G) := by
    funext ω n
    simp [tup]
  rw [this, μ.H_const]

lemma Hs_union2 (μ : FinDist (Fin 10 → G)) (a c : Finset (Fin N)) :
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

lemma Hs_union3 (μ : FinDist (Fin 10 → G)) (a b c : Finset (Fin N)) :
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

/-- A certificate `CMI` row: conditional mutual information is nonnegative. -/
theorem cmi (μ : FinDist (Fin 10 → G)) (a b c ac bc abc : Finset (Fin N))
    (h1 : a ∪ c = ac) (h2 : b ∪ c = bc) (h3 : a ∪ b ∪ c = abc) :
    0 ≤ Hs vec μ ac + Hs vec μ bc - Hs vec μ c - Hs vec μ abc := by
  subst h1 h2 h3
  have hs := μ.H_submod (tup vec a) (tup vec b) (tup vec c)
  rw [Hs_union3 μ a b c, Hs_union2 μ a c, Hs_union2 μ b c]
  unfold Hs
  linarith

/-- A `CMI` row with empty condition. -/
theorem cmi0 (μ : FinDist (Fin 10 → G)) (a b ab : Finset (Fin N)) (h : a ∪ b = ab) :
    0 ≤ Hs vec μ a + Hs vec μ b - Hs vec μ ab := by
  have := cmi (vec := vec) μ a b ∅ a b ab (by simp) (by simp) (by simp [h])
  rw [Hs_empty] at this
  linarith

/-! ### Mutual determination -/

variable (vec) in
/-- The linear form `c` is a function of the forms named in `a`, on the support of `μ`. -/
def DetV (μ : FinDist (Fin 10 → G)) (a : Finset (Fin N)) (c : Fin 10 → ℤ) : Prop :=
  ∃ F : (Fin N → G) → G, ∀ ω ∈ μ.s, evalv c ω = F (tup vec a ω)

variable {μ : FinDist (Fin 10 → G)} {a b : Finset (Fin N)}

lemma detV_mem {n : Fin N} (hn : n ∈ a) : DetV vec μ a (vec n) :=
  ⟨fun t => t n, fun ω _ => by simp [tup, hn, val]⟩

lemma detV_add {c d : Fin 10 → ℤ} (h1 : DetV vec μ a c) (h2 : DetV vec μ a d) :
    DetV vec μ a (c + d) := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨F', hF'⟩ := h2
  exact ⟨fun t => F t + F' t, fun ω hω => by rw [evalv_add, hF ω hω, hF' ω hω]⟩

lemma detV_zsmul (k : ℤ) {c : Fin 10 → ℤ} (h : DetV vec μ a c) : DetV vec μ a (k • c) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun t => k • F t, fun ω hω => by rw [evalv_zsmul, hF ω hω]⟩

lemma detV_cast {c d : Fin 10 → ℤ} (h : DetV vec μ a c) (e : c = d) : DetV vec μ a d :=
  e ▸ h

/-- A certificate `recover` row: mutually determined sets have equal entropy. -/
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

/-! ### The difference decoder -/

/-- The difference `X - Y` determines the pair `(X, Y)` on the support. -/
def DiffInj (μ0 : FinDist (G × G)) : Prop :=
  ∀ e ∈ μ0.s, ∀ e' ∈ μ0.s, e.1 - e.2 = e'.1 - e'.2 → e = e'

variable (vec) in
/-- The pair of named forms `(p, q)` takes values in the support of the original law. -/
def EdgeOK (μ0 : FinDist (G × G)) (μ : FinDist (Fin 10 → G)) (p q : Fin N) : Prop :=
  ∀ ω ∈ μ.s, (val vec p ω, val vec q ω) ∈ μ0.s

lemma detV_decode {μ0 : FinDist (G × G)} {p q : Fin N} (hdi : DiffInj μ0)
    (he : EdgeOK vec μ0 μ p q) (h : DetV vec μ a (vec p - vec q)) :
    DetV vec μ a (vec p) ∧ DetV vec μ a (vec q) := by
  classical
  obtain ⟨F, hF⟩ := h
  let dec : G → G × G := fun d => if hd : ∃ e ∈ μ0.s, e.1 - e.2 = d then hd.choose else 0
  have key : ∀ ω ∈ μ.s, dec (F (tup vec a ω)) = (val vec p ω, val vec q ω) := by
    intro ω hω
    have hmem := he ω hω
    have hdiff : val vec p ω - val vec q ω = F (tup vec a ω) := by
      rw [← hF ω hω, evalv_sub]
      rfl
    have hd : ∃ e ∈ μ0.s, e.1 - e.2 = F (tup vec a ω) := ⟨_, hmem, hdiff⟩
    simp only [dec, dif_pos hd]
    exact hdi _ hd.choose_spec.1 _ hmem (by rw [hd.choose_spec.2]; exact hdiff.symm)
  refine ⟨⟨fun t => (dec (F t)).1, fun ω hω => ?_⟩, ⟨fun t => (dec (F t)).2, fun ω hω => ?_⟩⟩
  · show evalv (vec p) ω = (dec (F (tup vec a ω))).1
    rw [key ω hω]
    rfl
  · show evalv (vec q) ω = (dec (F (tup vec a ω))).2
    rw [key ω hω]
    rfl

/-! ### Transport across a stage -/

lemma tup_update {S : Finset (Fin N)} {k : Fin 10} (hS : ∀ n ∈ S, vec n k = 0)
    (ω : Fin 10 → G) (v : G) : tup vec S (update ω k v) = tup vec S ω := by
  funext n
  unfold tup val
  by_cases hn : n ∈ S
  · simp only [hn, if_true]
    exact evalv_update _ _ _ _ (hS n hn)
  · simp [hn]

lemma tupL_update {l : List (Fin N)} {k : Fin 10} (hl : ∀ n ∈ l, vec n k = 0)
    (ω : Fin 10 → G) (v : G) : tupL vec l (update ω k v) = tupL vec l ω := by
  unfold tupL
  apply List.map_congr_left
  intro n hn
  exact evalv_update _ _ _ _ (hl n hn)

section ext

variable {β γ : Type*} [DecidableEq γ] {ν : FinDist β} {f : (Fin 10 → G) → γ} {g : β → γ}
  {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → G} {k : Fin 10}

lemma Hs_ext_old {S : Finset (Fin N)} (hS : ∀ n ∈ S, vec n k = 0) :
    Hs vec (ext μ ν f g hfg out k) S = Hs vec μ S := by
  unfold Hs
  exact ext_H_old (tup vec S) (tup_update hS)

lemma tupL_ext_old {l : List (Fin N)} (hl : ∀ n ∈ l, vec n k = 0) :
    SameLaw (ext μ ν f g hfg out k) (tupL vec l) μ (tupL vec l) :=
  ext_sameLaw_old (tupL vec l) (tupL_update hl)

/-- Conditional independence of a new coordinate, in the language of named sets.
`z` names the new coordinate, `C` names a set equivalent to the key. -/
theorem ext_ci_Hs (P C : Finset (Fin N)) (z : Fin N) (hP : ∀ n ∈ P, vec n k = 0)
    (hz : ∀ ω : Fin 10 → G, val vec z ω = ω k) (hzC : z ∉ C) (F1 : (Fin N → G) → γ) (F2 : γ → (Fin N → G))
    (hF1 : ∀ ω, f ω = F1 (tup vec C ω)) (hF2 : ∀ ω, tup vec C ω = F2 (f ω))
    (hf : ∀ ω v, f (update ω k v) = f ω) :
    Hs vec (ext μ ν f g hfg out k) (P ∪ C) + Hs vec (ext μ ν f g hfg out k) ({z} ∪ C)
      - Hs vec (ext μ ν f g hfg out k) C - Hs vec (ext μ ν f g hfg out k) (P ∪ {z} ∪ C) = 0 := by
  set μ' := ext μ ν f g hfg out k with hμ'
  have hci := ext_ci (hfg := hfg) (out := out) (tup vec P) (tup_update hP) hf
  rw [← hμ'] at hci
  have e1 : Hs vec μ' C = μ'.H f := by
    unfold Hs
    exact μ'.H_eq_of_det F1 F2 (fun ω _ => hF1 ω) (fun ω _ => hF2 ω)
  have e2 : Hs vec μ' (P ∪ C) = μ'.H (fun ω => (tup vec P ω, f ω)) := by
    rw [Hs_union2]
    exact μ'.H_eq_of_det (fun p => (p.1, F1 p.2)) (fun p => (p.1, F2 p.2))
      (fun ω _ => by rw [hF1 ω]) (fun ω _ => by rw [hF2 ω])
  have hzt : ∀ ω : Fin 10 → G, tup vec {z} ω = fun n => if n = z then ω k else 0 := by
    intro ω
    funext n
    unfold tup
    by_cases hn : n = z
    · subst hn
      simp [hz]
    · simp [hn]
  have e3 : Hs vec μ' ({z} ∪ C) = μ'.H (fun ω => (ω k, f ω)) := by
    rw [Hs_union2]
    exact μ'.H_eq_of_det (fun p => (p.1 z, F1 p.2))
      (fun p => ((fun n => if n = z then p.1 else 0), F2 p.2))
      (fun ω _ => by rw [hF1 ω, hzt ω]; simp) (fun ω _ => by rw [hF2 ω, hzt ω])
  have e4 : Hs vec μ' (P ∪ {z} ∪ C) = μ'.H (fun ω => (tup vec P ω, ω k, f ω)) := by
    rw [Hs_union3]
    exact μ'.H_eq_of_det (fun p => (p.1, p.2.1 z, F1 p.2.2))
      (fun p => (p.1, (fun n => if n = z then p.2.1 else 0), F2 p.2.2))
      (fun ω _ => by rw [hF1 ω, hzt ω]; simp) (fun ω _ => by rw [hF2 ω, hzt ω])
  rw [e1, e2, e3, e4]
  linarith

end ext

end KT
