import Mathlib

/-!
# Linear maps that separate finitely many points, and a hash into a prime field

* `exists_sep`: over an infinite field, a linear functional nonzero on finitely many nonzero
  vectors.
* `exists_hash`: for a finite set `S` of reals there is a prime `p0` and a map
  `ψ : ℝ → ZMod p0`, injective on `S`, such that for every rational `t` of small
  denominator `ψ a + t̄ ψ d` is a function of `a + t d` on `S × S`.
-/

namespace AK

lemma exists_sep {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (Z : Finset V) (hZ : ∀ z ∈ Z, z ≠ 0) : ∃ g : V →ₗ[K] K, ∀ z ∈ Z, g z ≠ 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert z Z hz ih =>
    obtain ⟨g, hg⟩ := ih (fun w hw => hZ w (Finset.mem_insert_of_mem hw))
    have hz0 : z ≠ 0 := hZ z (Finset.mem_insert_self z Z)
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual K V, f z ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz0 ((Module.forall_dual_apply_eq_zero_iff K z).1 h)
    set bad : Finset K := insert 0 ((insert z Z).image (fun w => -g w / f w)) with hbad
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    refine ⟨g + c • f, fun w hw => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    intro h0
    rcases eq_or_ne (f w) 0 with hfw | hfw
    · rw [hfw, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hf hfw
      · exact hg w hw' h0
    · apply hc
      rw [hbad]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨w, hw, ?_⟩)
      rw [div_eq_iff hfw]
      linear_combination (-1 : K) * h0

/-- A `ℚ`-linear functional on `ℝ`, integer valued and injective on a finite set. -/
lemma exists_int_sep (S : Finset ℝ) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, (∀ v ∈ S, (g v).den = 1) ∧ Set.InjOn g S := by
  classical
  set Z : Finset ℝ := ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2) with hZ
  obtain ⟨g, hg⟩ := exists_sep (K := ℚ) Z (by
    intro z hz
    simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hz
    exact sub_ne_zero.2 hp)
  set M : ℕ := ∏ v ∈ S, (g v).den with hM
  have hM0 : (M : ℚ) ≠ 0 := by
    rw [hM]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun v _ => by exact_mod_cast (g v).den_nz
  refine ⟨(M : ℚ) • g, fun v hv => ?_, fun v hv v' hv' h => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨c, hc⟩ : (g v).den ∣ M := Finset.dvd_prod_of_mem _ hv
    have : (M : ℚ) * g v = ((c * (g v).num : ℤ) : ℚ) := by
      rw [hc]; push_cast
      rw [← Rat.mul_den_eq_num]; ring
    rw [this]; rfl
  · by_contra hne
    simp only [LinearMap.smul_apply, smul_eq_mul] at h
    have h' : g (v - v') = 0 := by
      rw [map_sub, mul_left_cancel₀ hM0 h, sub_self]
    exact hg (v - v') (by
      simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(v, v'), ⟨⟨hv, hv'⟩, hne⟩, rfl⟩) h'

/-- The hash into a prime field. -/
lemma exists_hash (S : Finset ℝ) (P : ℕ) :
    ∃ (p0 : ℕ) (_ : p0.Prime) (ψ : ℝ → ZMod p0), P < p0 ∧ Set.InjOn ψ S ∧
      ∀ t : ℚ, t.den ≤ P → ∃ φ : ℝ → ZMod p0, ∀ a ∈ S, ∀ d ∈ S,
        φ (a + (t : ℝ) * d) = ψ a + ((t.num : ZMod p0) * ((t.den : ℕ) : ZMod p0)⁻¹) * ψ d := by
  classical
  obtain ⟨g, hgi, hinj⟩ := exists_int_sep S
  set B : ℕ := S.sup (fun v => (g v).num.natAbs) with hB
  obtain ⟨p0, hp0le, hp0⟩ := Nat.exists_infinite_primes (2 * B + P + 1)
  haveI := Fact.mk hp0
  have hnum : ∀ v ∈ S, g v = ((g v).num : ℚ) := fun v hv =>
    (Rat.den_eq_one_iff (g v)).1 (hgi v hv) |>.symm
  refine ⟨p0, hp0, fun z => ((g z).num : ZMod p0), by omega, ?_, ?_⟩
  · intro v hv v' hv' h
    simp only at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have hb : ∀ w ∈ S, (g w).num.natAbs ≤ B := fun w hw => Finset.le_sup (f := fun v => (g v).num.natAbs) hw
    have h1 := hb v hv
    have h2 := hb v' hv'
    have hlt : |(g v').num - (g v).num| < (p0 : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h hlt
    apply hinj hv hv'
    rw [hnum v hv, hnum v' hv']
    exact_mod_cast (by omega : (g v).num = (g v').num)
  · intro t ht
    have hden : ((t.den : ℕ) : ZMod p0) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd t.den_pos hd
      omega
    refine ⟨fun z => ((t.den : ℕ) : ZMod p0)⁻¹ * ((((t.den : ℚ) * g z).num : ℤ) : ZMod p0),
      fun a ha d hd => ?_⟩
    have e1 : g (a + (t : ℝ) * d) = g a + t * g d := by
      rw [map_add, ← Rat.smul_def, map_smul, smul_eq_mul]
    have e2 : (t.den : ℚ) * g (a + (t : ℝ) * d) =
        ((t.den * (g a).num + t.num * (g d).num : ℤ) : ℚ) := by
      have ht' : ((t.num : ℤ) : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
      rw [e1, hnum a ha, hnum d hd]; push_cast
      rw [ht']; simp only [Rat.num_intCast]; ring
    simp only
    rw [e2, Rat.num_intCast]
    push_cast
    field_simp
