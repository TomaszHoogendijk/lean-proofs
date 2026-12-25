import ArithmeticKakeya.CertFinal
import ArithmeticKakeya.Statement

/-!
# The arithmetic Kakeya bound with exponent 1.6722837

`slopes` is a fixed finite set of rational slopes, all in `(-1, 0]`. Three forms of the result:

* `entropy_bound`: `H(X - Y) ≤ 1.6722837 · max_{r ∈ slopes} H(X + rY)` for every finitely
  supported joint law of real `X, Y`;
* `real_bound`: for every finite set `E` of pairs of reals, the number of differences `x - y` is at
  most `(max_{r ∈ slopes} #{x + ry})^1.6722837`;
* `integer_bound`: the same for finite sets of integer pairs and a finite set of integer directions,
  none of them parallel to `(1, -1)`.

The set of slopes does not depend on the law or on the set of pairs. `real_theorem` and
`integer_theorem` prove the two statements of `Statement.lean`.
-/

open Finset

noncomputable section

namespace AK
open KT KT.FinDist

/-- The finite set of slopes `(M + 1 + t)⁻¹ - 1`, where `t` runs over the rationals of height at
most `M = Mcert`. -/
def slopes : Finset ℚ := (Qset Mcert).image (fun t => 1 / (Mcert + 1 + t) - 1)

lemma slopes_den_pos {t : ℚ} (ht' : t ∈ Qset Mcert) : (0 : ℚ) < Mcert + 1 + t := by
  have h1 : |(t : ℝ)| ≤ Mcert := (abs_le_ht t).trans (by exact_mod_cast mem_Qset.1 ht')
  have h2 := neg_abs_le (t : ℝ)
  have h3 : (0 : ℝ) < (Mcert : ℝ) + 1 + t := by linarith
  exact_mod_cast h3

/-- No slope is `-1`: the difference `X - Y` itself is not among the projections. -/
theorem neg_one_notMem_slopes : (-1 : ℚ) ∉ slopes := by
  intro h
  obtain ⟨t, ht', h⟩ := Finset.mem_image.1 h
  have := one_div_pos.2 (slopes_den_pos ht')
  linarith

/-- **Entropy form.** -/
theorem entropy_bound {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ r ∈ slopes, μ.H (fun x => X x + (r : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤ 1.6722837 * m := by
  have h := kakeya_cert μ X Y m fun t ht' => hm _ (Finset.mem_image_of_mem _ ht')
  norm_num at h ⊢
  exact h

/-- The uniform law on a nonempty finite set. -/
def unif {α : Type} (s : Finset α) (hs : s.Nonempty) : FinDist α where
  s := s
  p := fun _ => 1 / (s.card : ℝ)
  pos := fun _ _ => by
    have : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    positivity
  sum_one := by
    have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- **Real pairs.** For every finite set `E` of pairs of reals, the number of differences is at most
the exponent `1.6722837` of the largest projection `{x + ry : (x, y) ∈ E}`, `r ∈ slopes`. -/
theorem real_bound (E : Finset (ℝ × ℝ)) :
    ((E.image fun p => p.1 - p.2).card : ℝ) ≤
      ((slopes.sup fun r => (E.image fun p => p.1 + (r : ℝ) * p.2).card : ℕ) : ℝ)
        ^ (1.6722837 : ℝ) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- one pair for each difference
  obtain ⟨S, hSE, hinj, himg⟩ : ∃ S ⊆ E, Set.InjOn (fun p : ℝ × ℝ => p.1 - p.2) S ∧
      S.image (fun p => p.1 - p.2) = E.image (fun p => p.1 - p.2) := by
    obtain ⟨S, hS, hi, he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn E
      (E.image fun p => p.1 - p.2) (f := fun p : ℝ × ℝ => p.1 - p.2) (by
        intro d hd
        simpa using hd)
    exact ⟨S, hS, hi, he⟩
  have hSne : S.Nonempty := by
    rw [← Finset.image_nonempty (f := fun p : ℝ × ℝ => p.1 - p.2), himg]
    exact hne.image _
  set N : ℕ := slopes.sup fun r => (E.image fun p => p.1 + (r : ℝ) * p.2).card with hN
  set μ := unif S hSne
  have hcard : S.card = (E.image fun p => p.1 - p.2).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hD : μ.H (fun p => p.1 - p.2) = Real.log (E.image fun p => p.1 - p.2).card := by
    rw [μ.H_uniform _ (fun e he e' he' h => hinj he he' h) (fun _ _ => rfl), ← hcard]
    rfl
  have hcap : ∀ r ∈ slopes, μ.H (fun p => p.1 + (r : ℝ) * p.2) ≤ Real.log N := by
    intro r hr
    refine (μ.H_le_log_card _).trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (hSne.image _).card_pos
    · have h1 : (S.image fun p => p.1 + (r : ℝ) * p.2).card ≤ N :=
        (Finset.card_le_card (Finset.image_subset_image hSE)).trans
          (Finset.le_sup (f := fun r : ℚ => (E.image fun p => p.1 + (r : ℝ) * p.2).card) hr)
      exact_mod_cast h1
  have key := entropy_bound μ (fun p => p.1) (fun p => p.2) (Real.log N) hcap
  rw [hD] at key
  have hDpos : (0 : ℝ) < (E.image fun p => p.1 - p.2).card := by
    exact_mod_cast (hne.image _).card_pos
  have hslne : slopes.Nonempty := by
    refine Finset.Nonempty.image ⟨0, mem_Qset.2 ?_⟩ _
    simp only [ht, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    have : 0 < Mcert := by rw [Mcert_def]; exact Q_pos 28214 0
    omega
  have hNpos : (0 : ℝ) < N := by
    obtain ⟨r, hr⟩ := hslne
    have h1 : 0 < (E.image fun p => p.1 + (r : ℝ) * p.2).card := (hne.image _).card_pos
    exact_mod_cast h1.trans_le
      (Finset.le_sup (f := fun r : ℚ => (E.image fun p => p.1 + (r : ℝ) * p.2).card) hr)
  rw [← Real.log_le_log_iff hDpos (Real.rpow_pos_of_pos hNpos _), Real.log_rpow hNpos]
  exact key

/-- The integer direction `(q, a)` of a slope `a / q`. -/
def dir (r : ℚ) : ℤ × ℤ := (r.den, r.num)

/-- The directions `(q, a)` of the slopes `a / q`. -/
def directions : Finset (ℤ × ℤ) := slopes.image dir

/-- No direction is parallel to `(1, -1)`. -/
theorem directions_sum_ne_zero : ∀ v ∈ directions, v.1 + v.2 ≠ 0 := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hv
  intro h
  refine neg_one_notMem_slopes ?_
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have h' : (r.den : ℚ) + r.num = 0 := by
    have : ((r.den : ℤ) + r.num : ℤ) = 0 := h
    exact_mod_cast this
  have : r = -1 := by
    rw [← Rat.num_div_den r, div_eq_iff hd]; linarith
  rwa [this] at hr

/-- **Integer pairs.** For every finite set `G` of integer pairs, the number of differences
`g₁ - g₂` is at most the exponent `1.6722837` of the largest projection `{v₁g₁ + v₂g₂}`, `v` in the
fixed finite set `directions`. -/
theorem integer_bound (G : Finset (ℤ × ℤ)) :
    ((G.image fun g => g.1 - g.2).card : ℝ) ≤
      ((directions.sup fun v => (G.image fun g => v.1 * g.1 + v.2 * g.2).card : ℕ) : ℝ)
        ^ (1.6722837 : ℝ) := by
  classical
  let ι : ℤ × ℤ → ℝ × ℝ := fun g => (g.1, g.2)
  have h := real_bound (G.image ι)
  have e1 : ((G.image ι).image fun p => p.1 - p.2).card = (G.image fun g => g.1 - g.2).card := by
    have : ((G.image ι).image fun p => p.1 - p.2) =
        (G.image fun g => g.1 - g.2).image (fun z : ℤ => (z : ℝ)) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun g _ => ?_
      simp [ι]
    rw [this, Finset.card_image_of_injective _ Int.cast_injective]
  have e2 : ∀ r : ℚ, ((G.image ι).image fun p => p.1 + (r : ℝ) * p.2).card =
      (G.image fun g => (dir r).1 * g.1 + (dir r).2 * g.2).card := by
    intro r
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have : ((G.image ι).image fun p => p.1 + (r : ℝ) * p.2) =
        (G.image fun g => (dir r).1 * g.1 + (dir r).2 * g.2).image
          (fun z : ℤ => (z : ℝ) / r.den) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun g _ => ?_
      simp only [ι, Function.comp, dir]
      push_cast
      rw [Rat.cast_def]
      field_simp
    rw [this, Finset.card_image_of_injective]
    intro a b hab
    have := (div_left_inj₀ hd).1 hab
    exact_mod_cast this
  have e3 : (slopes.sup fun r => ((G.image ι).image fun p => p.1 + (r : ℝ) * p.2).card) =
      directions.sup fun v => (G.image fun g => v.1 * g.1 + v.2 * g.2).card := by
    unfold directions
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun r _ => e2 r
  rw [e1, e3] at h
  exact h

/-- The statement for real pairs, `RealStatement`. -/
theorem real_theorem : RealStatement := ⟨slopes, neg_one_notMem_slopes, real_bound⟩

/-- The statement for integer pairs, `IntegerStatement`. -/
theorem integer_theorem : IntegerStatement :=
  ⟨directions, directions_sum_ne_zero, integer_bound⟩

end AK
