import ArithmeticKakeya.PartA
import ArithmeticKakeya.Check2
import ArithmeticKakeya.Step2

/-!
# Phase 2 (Part I §§5–8, finite rule): the twelve steps from level 45 to level 93
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

/-- The phase-2 claims with the coefficients of a numeric state. -/
def C2 (n : ℕ) (s : St2) : Prop :=
  Claims2 n s.a s.d s.z1 s.z2 s.zb s.V1.f s.V1.g s.V2.f s.V2.g s.V2.r

lemma EF_cast (s : St2) (m0 h z db dw ρ q iR iT : ℚ) :
    ((EFq s m0 h z db dw ρ q iR iT : ℚ) : ℝ) =
      EF s.a s.d s.z1 s.z2 s.zb m0 h z db dw ρ q iR iT := by
  simp only [EFq, EF, ExF]
  push_cast
  ring

@[push_cast] lemma c_A0 (s : St2) : ((cA0 s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 1 0 0 0 0 0 0 0 0 := by
  rw [cA0, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Ah (s : St2) : ((cAh s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 1 0 0 0 0 0 0 0 := by
  rw [cAh, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Az (s : St2) : ((cAz s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 1 0 0 0 0 0 0 := by
  rw [cAz, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Ab (s : St2) : ((cAb s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 1 0 0 0 0 0 := by
  rw [cAb, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Aw (s : St2) : ((cAw s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 0 1 0 0 0 0 := by
  rw [cAw, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Ar (s : St2) : ((cAr s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 1 0 0 0 := by
  rw [cAr, EF_cast]; push_cast; rfl
@[push_cast] lemma c_Aq (s : St2) : ((cAq s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 1 0 0 := by
  rw [cAq, EF_cast]; push_cast; rfl
@[push_cast] lemma c_AR (s : St2) : ((cAR s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 1 0 := by
  rw [cAR, EF_cast]; push_cast; rfl
@[push_cast] lemma c_AT (s : St2) : ((cAT s : ℚ) : ℝ) = EF s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 0 1 := by
  rw [cAT, EF_cast]; push_cast; rfl

theorem c2_step (n : ℕ) (s : St2) (hc : chk2 s = true) (h : C2 n s) : C2 (n + 4) (step2 s) := by
  simp only [chk2, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩,
    h26⟩ := hc
  have q : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h => by exact_mod_cast h
  have ql : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  have r0 := ql h0; have r1 := ql h1; have r2 := q h2; have r3 := ql h3
  have r4 := q h4; have r5 := ql h5; have r6 := ql h6; have r7 := ql h7; have r8 := ql h8
  have r9 := ql h9; have r10 := ql h10; have r11 := q h11; have r12 := ql h12
  have r13 := q h13; have r14 := ql h14; have r15 := ql h15; have r16 := ql h16
  have r17 := ql h17; have r18 := ql h18; have r19 := ql h19; have r20 := ql h20
  have r21 := ql h21; have r22 := ql h22; have r23 := ql h23; have r24 := ql h24
  have r25 := ql h25; have r26 := ql h26
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  push_cast at r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26
  have hAz0 : cAz s ≠ 0 := ne_of_gt h4
  have e1 : Z1 s * cAz s = -cA0 s := by rw [Z1, div_mul_cancel₀ _ hAz0]
  have e2 : Z2 s * cAz s = cAh s := by rw [Z2, div_mul_cancel₀ _ hAz0]
  have e3 : tau s * cAz s = cAr s := by rw [tau, div_mul_cancel₀ _ hAz0]
  have f1 := congrArg (fun x : ℚ => (x : ℝ)) e1
  have f2 := congrArg (fun x : ℚ => (x : ℝ)) e2
  have f3 := congrArg (fun x : ℚ => (x : ℝ)) e3
  push_cast at f1 f2 f3
  exact claims2_step h ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ f1 f2 f3 r10 r11 r12 r13 r14
    r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26

/-- The seed of phase 2 at level 45: Part A at stage 44, its claim (B), and claim (C) from
stage 43. -/
theorem c2_seed : C2 45 seed2 := by
  have hc := chk_state 43 (by norm_num)
  obtain ⟨-, -, h0, h1, -⟩ := claims_state 43 (by norm_num)
  obtain ⟨hO, hOb, h0', h1', h2'⟩ := claims_state 44 (by norm_num)
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hk1⟩, -⟩, hC⟩, hE⟩, hD⟩, hB⟩, -⟩, hBD⟩, hd⟩, ha⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  have q : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h => by exact_mod_cast h
  have ql : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  have rk0 := q hk0; have rk1 := q hk1; have rC := ql hC; have rE := ql hE
  have rD := ql hD; have rB := ql hB; have rBD := ql hBD; have rd := ql hd; have ra := ql ha
  have r6 := ql seedC_ok
  push_cast at rk0 rk1 rC rE rD rB rBD rd ra r6
  have hCC := claimC_step_partA h0 h1 rk0 rk1 rC rE rD rB rBD rd ra r6
  have k0 := q seed_k0
  push_cast at k0
  have hBB := claimB_step_partA h0' k0
  have e1 : ((seed2.z1 : ℚ) : ℝ) = (3 + 2 * ((state 44).V0.f : ℝ) + (state 44).V0.g) /
      ((state 44).V0.f - (state 44).V0.g - 1) := by simp only [seed2]; push_cast; ring
  have e2 : ((seed2.z2 : ℚ) : ℝ) = (3 + 2 * ((state 44).V0.g : ℝ)) /
      ((state 44).V0.f - (state 44).V0.g - 1) := by simp only [seed2]; push_cast; ring
  have e3 : ((seed2.zb : ℚ) : ℝ) = (1 + ((state 44).V0.g : ℝ)) /
      ((state 44).V0.f - (state 44).V0.g - 1) := by simp only [seed2]; push_cast; ring
  refine ⟨Out.mono hO (by norm_num), Obs.mono hOb (by norm_num), ?_,
    ClaimC.mono hCC (by norm_num), Row1.mono h1' (by norm_num), Row2.mono h2' (by norm_num)⟩
  rw [e1, e2, e3]
  exact hBB

theorem c2_state : ∀ k, k ≤ 12 → C2 (45 + 4 * k) (state2 k)
  | 0, _ => c2_seed
  | k + 1, hk => by
    have := c2_step (45 + 4 * k) (state2 k) (chk2_state k (by omega)) (c2_state k (by omega))
    rwa [show 45 + 4 * k + 4 = 45 + 4 * (k + 1) by ring] at this

/-- **Phase-2 output** at level 93. -/
theorem partB_out : Out 93 (state2 12).a (state2 12).d := (c2_state 12 le_rfl).1

theorem partB_ratio : (((state2 12).a : ℝ) - 1) / (state2 12).d < 1672398086 / 10 ^ 9 := by
  have := (Rat.cast_lt (K := ℝ)).2 final_ratio2
  push_cast at this; exact this

end AK
