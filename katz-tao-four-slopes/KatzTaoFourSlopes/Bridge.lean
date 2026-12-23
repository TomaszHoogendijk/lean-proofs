import KatzTaoFourSlopes.Laws

/-!
# From the final joint law back to the pair, and from entropy to sets

* `Hs_A`, `Hs_V`, `Hs_J`, `Hs_Z`, `Hs_AV`: the five entropies of the certificate target,
  computed on the final joint law, are the entropies of `X`, `Y`, `X + Y`, `X + 2Y` and
  `(X, Y)` under the original pair law. Under difference injectivity `H(X, Y) = H(X - Y)`.
* `card_bound_of_entropy`: an entropy inequality for all difference-injective finitely
  supported pairs gives the cardinality inequality for every finite graph `E ⊆ A × B`,
  through the uniform law on one chosen edge per difference.
* `max_bound_of_card`: the weighted cardinality inequality gives the `max` form.
-/

open Finset Function Real

noncomputable section

set_option linter.unusedSectionVars false

namespace KT

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### The five target entropies -/

section target

variable (μ0 : FinDist (G × G))

lemma H_lapp2 (T : Fin 1 → Fin 2 → ℤ) :
    μ0.H (fun e => lapp T ![e.1, e.2]) = μ0.H (fun e => T 0 0 • e.1 + T 0 1 • e.2) :=
  μ0.H_eq_of_det (fun x => x 0) (fun g _ => g)
    (fun e _ => by simp [lapp, Fin.sum_univ_two])
    (fun e _ => by
      funext i
      fin_cases i
      simp [lapp, Fin.sum_univ_two])

theorem Hs_A : Hs vec (stZ7 μ0) {nA} = μ0.H Prod.fst := by
  rw [Hs_eq_H_lin (μ := stZ7 μ0) ![nA] {nA} (by decide),
    (sameLaw_mmul (F_AU μ0) ![![1, 0]] (P := fun i => vec (![nA] i)) (by decide)).H_eq, H_lapp2]
  exact μ0.H_congr (fun e _ => by simp)

theorem Hs_V : Hs vec (stZ7 μ0) {nV} = μ0.H Prod.snd := by
  rw [Hs_eq_H_lin (μ := stZ7 μ0) ![nV] {nV} (by decide),
    (sameLaw_mmul (F_AV μ0) ![![0, 1]] (P := fun i => vec (![nV] i)) (by decide)).H_eq, H_lapp2]
  exact μ0.H_congr (fun e _ => by simp)

theorem Hs_J : Hs vec (stZ7 μ0) {nJ} = μ0.H (fun e => e.1 + e.2) := by
  rw [Hs_eq_H_lin (μ := stZ7 μ0) ![nJ] {nJ} (by decide),
    (sameLaw_mmul (F_AU μ0) ![![1, 1]] (P := fun i => vec (![nJ] i)) (by decide)).H_eq, H_lapp2]
  exact μ0.H_congr (fun e _ => by simp)

theorem Hs_Z : Hs vec (stZ7 μ0) {nZ} = μ0.H (fun e => e.1 + 2 • e.2) := by
  rw [Hs_eq_H_lin (μ := stZ7 μ0) ![nZ] {nZ} (by decide),
    (sameLaw_mmul (F_AV μ0) ![![1, 2]] (P := fun i => vec (![nZ] i)) (by decide)).H_eq, H_lapp2]
  exact μ0.H_congr (fun e _ => by simp [two_zsmul, two_nsmul])

theorem Hs_AV : Hs vec (stZ7 μ0) {nA, nV} = μ0.H (fun e => e) := by
  rw [Hs_eq_H_lin (μ := stZ7 μ0) ![nA, nV] {nA, nV} (by decide),
    (sameLaw_mmul (F_AV μ0) ![![1, 0], ![0, 1]] (P := fun i => vec (![nA, nV] i))
      (by decide)).H_eq]
  exact μ0.H_eq_of_det (fun x => (x 0, x 1)) (fun e => ![e.1, e.2])
    (fun e _ => by simp [lapp, Fin.sum_univ_two])
    (fun e _ => by
      funext i
      fin_cases i <;> simp [lapp, Fin.sum_univ_two])

/-- Under difference injectivity the pair and its difference have the same entropy. -/
theorem H_pair_eq_diff (hdi : DiffInj μ0) : μ0.H (fun e => e) = μ0.H (fun e => e.1 - e.2) := by
  classical
  refine μ0.H_eq_of_det (fun e => e.1 - e.2)
    (fun d => if h : ∃ e ∈ μ0.s, e.1 - e.2 = d then h.choose else 0) (fun e _ => rfl) ?_
  intro e he
  have h : ∃ e' ∈ μ0.s, e'.1 - e'.2 = e.1 - e.2 := ⟨e, he, rfl⟩
  simp only [dif_pos h]
  exact hdi _ he _ h.choose_spec.1 h.choose_spec.2.symm

end target

/-! ### Partial sum and difference sets -/

/-- `A -_E B = {a - b : (a, b) ∈ E}`. -/
def graphDiff (E : Finset (G × G)) : Finset G := E.image (fun p => p.1 - p.2)

/-- `A +_E B = {a + b : (a, b) ∈ E}`. -/
def graphSum (E : Finset (G × G)) : Finset G := E.image (fun p => p.1 + p.2)

/-- `A +_E 2B = {a + 2b : (a, b) ∈ E}`. -/
def graphSum2 (E : Finset (G × G)) : Finset G := E.image (fun p => p.1 + 2 • p.2)

/-! ### One edge per difference -/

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

lemma reps_diffInj :
    ∀ e ∈ reps E, ∀ e' ∈ reps E, e.1 - e.2 = e'.1 - e'.2 → e = e' := by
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

/-! ### From entropy to cardinalities -/

lemma log_card_mono {s t : Finset G} (hs : s.Nonempty) (h : s ⊆ t) :
    Real.log s.card ≤ Real.log t.card :=
  Real.log_le_log (by exact_mod_cast hs.card_pos) (by exact_mod_cast Finset.card_le_card h)

/-- An entropy inequality for every difference-injective finitely supported pair gives the
cardinality inequality for every finite graph. -/
theorem card_bound_of_entropy {x y s t d : ℕ} (hd : 0 < d)
    (hent : ∀ μ0 : FinDist (G × G), DiffInj μ0 →
      (d : ℝ) * μ0.H (fun e => e.1 - e.2) ≤ (x : ℝ) * μ0.H Prod.fst + (y : ℝ) * μ0.H Prod.snd
        + (s : ℝ) * μ0.H (fun e => e.1 + e.2) + (t : ℝ) * μ0.H (fun e => e.1 + 2 • e.2))
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ^ d ≤ (A.card : ℝ) ^ x * (B.card : ℝ) ^ y
      * ((graphSum E).card : ℝ) ^ s * ((graphSum2 E).card : ℝ) ^ t := by
  rcases E.eq_empty_or_nonempty with h0 | hne
  · subst h0
    simp only [graphDiff, Finset.image_empty, Finset.card_empty, Nat.cast_zero,
      zero_pow hd.ne']
    positivity
  have hDne : (graphDiff E).Nonempty := hne.image _
  have hRne : (reps E).Nonempty := hDne.image _
  set μ := uniform (reps E) hRne with hμ
  have hdi : DiffInj μ := reps_diffInj E
  have h := hent μ hdi
  have hRE : ∀ e ∈ μ.s, e ∈ A ×ˢ B := fun e he => hE (reps_sub E he)
  -- the difference: uniform and injective
  have hD : μ.H (fun e => e.1 - e.2) = Real.log (graphDiff E).card := by
    rw [μ.H_uniform _ (fun e he e' he' h => reps_diffInj E e he e' he' h) (fun _ _ => rfl)]
    simp only [hμ, uniform, reps_card]
  -- the four other entropies are at most the logarithms of the supports
  have hsA : μ.s.image Prod.fst ⊆ A := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    exact (Finset.mem_product.1 (hRE e he)).1
  have hsB : μ.s.image Prod.snd ⊆ B := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
    exact (Finset.mem_product.1 (hRE e he)).2
  have hsS : μ.s.image (fun e => e.1 + e.2) ⊆ graphSum E :=
    Finset.image_subset_image (reps_sub E)
  have hsT : μ.s.image (fun e => e.1 + 2 • e.2) ⊆ graphSum2 E :=
    Finset.image_subset_image (reps_sub E)
  have hA := (μ.H_le_log_card Prod.fst).trans (log_card_mono (hRne.image _) hsA)
  have hB := (μ.H_le_log_card Prod.snd).trans (log_card_mono (hRne.image _) hsB)
  have hS := (μ.H_le_log_card _).trans (log_card_mono (hRne.image _) hsS)
  have hT := (μ.H_le_log_card _).trans (log_card_mono (hRne.image _) hsT)
  have key : (d : ℝ) * Real.log (graphDiff E).card ≤ (x : ℝ) * Real.log A.card
      + (y : ℝ) * Real.log B.card + (s : ℝ) * Real.log (graphSum E).card
      + (t : ℝ) * Real.log (graphSum2 E).card := by
    rw [← hD]
    have := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg x)
    have := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg y)
    have := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg s)
    have := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg t)
    linarith
  -- exponentiate
  have pD : (0 : ℝ) < (graphDiff E).card := by exact_mod_cast hDne.card_pos
  have pA : (0 : ℝ) < A.card := by
    exact_mod_cast ((hRne.image Prod.fst).mono hsA).card_pos
  have pB : (0 : ℝ) < B.card := by
    exact_mod_cast ((hRne.image Prod.snd).mono hsB).card_pos
  have pS : (0 : ℝ) < (graphSum E).card := by exact_mod_cast (hne.image _).card_pos
  have pT : (0 : ℝ) < (graphSum2 E).card := by exact_mod_cast (hne.image _).card_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow]
  exact key

/-- The weighted cardinality inequality gives the `max` form. -/
theorem max_bound_of_card {x y s t d : ℕ} (hd : 0 < d) {D a b u v : ℝ} (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : D ^ d ≤ a ^ x * b ^ y * u ^ s * v ^ t) :
    D ≤ (max a (max b (max u v))) ^ (((x + y + s + t : ℕ) : ℝ) / d) := by
  set M := max a (max b (max u v)) with hM
  have hM0 : 0 ≤ M := le_trans ha (le_max_left _ _)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have huM : u ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hvM : v ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have h2 : D ^ d ≤ M ^ (x + y + s + t) := by
    calc D ^ d ≤ a ^ x * b ^ y * u ^ s * v ^ t := h
      _ ≤ M ^ x * M ^ y * M ^ s * M ^ t := by gcongr
      _ = M ^ (x + y + s + t) := by rw [pow_add, pow_add, pow_add]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc D = (D ^ d) ^ ((d : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hD hd.ne').symm
    _ ≤ (M ^ (x + y + s + t)) ^ ((d : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
    _ = M ^ (((x + y + s + t : ℕ) : ℝ) / d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, div_eq_mul_inv]

end KT
