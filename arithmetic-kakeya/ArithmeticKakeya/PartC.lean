import ArithmeticKakeya.PartB
import ArithmeticKakeya.Check3
import ArithmeticKakeya.Step3

/-!
# Phase 3 (Part I §§5–8 with the homogeneous rules (16, 6)): twelve steps, level 45 to 93
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

lemma EF3_cast (s : St2) (m0 h z db dw ρ q iR iT : ℚ) :
    ((EFq3 s m0 h z db dw ρ q iR iT : ℚ) : ℝ) =
      EF3 s.a s.d s.z1 s.z2 s.zb m0 h z db dw ρ q iR iT := by
  simp only [EFq3, homKq, homLq, homK, homL, EF3, ExF]
  push_cast
  ring

@[push_cast] lemma e_A0 (s : St2) : ((dA0 s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 1 0 0 0 0 0 0 0 0 := by
  rw [dA0, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Ah (s : St2) : ((dAh s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 1 0 0 0 0 0 0 0 := by
  rw [dAh, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Az (s : St2) : ((dAz s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 1 0 0 0 0 0 0 := by
  rw [dAz, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Ab (s : St2) : ((dAb s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 1 0 0 0 0 0 := by
  rw [dAb, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Aw (s : St2) : ((dAw s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 1 0 0 0 0 := by
  rw [dAw, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Ar (s : St2) : ((dAr s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 1 0 0 0 := by
  rw [dAr, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_Aq (s : St2) : ((dAq s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 1 0 0 := by
  rw [dAq, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_AR (s : St2) : ((dAR s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 1 0 := by
  rw [dAR, EF3_cast]; push_cast; rfl
@[push_cast] lemma e_AT (s : St2) : ((dAT s : ℚ) : ℝ) = EF3 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 0 1 := by
  rw [dAT, EF3_cast]; push_cast; rfl

@[push_cast] lemma homK_cast (a d : ℚ) (n : ℕ) :
    ((homKq a d n : ℚ) : ℝ) = homK (a : ℝ) d n := by
  simp only [homKq, homK]; push_cast; ring
@[push_cast] lemma homL_cast (a d : ℚ) (n : ℕ) :
    ((homLq a d n : ℚ) : ℝ) = homL (a : ℝ) d n := by
  simp only [homLq, homL]; push_cast; ring

theorem c3_step (n : ℕ) (s : St2) (hc : chk3 s = true) (h : C2 n s) : C2 (n + 4) (step3 s) := by
  simp only [chk3, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩ := hc
  have q : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h => by exact_mod_cast h
  have ql : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  have r0 := ql h0
  have r1 := ql h1
  have r2 := q h2
  have r3 := ql h3
  have r4 := q h4
  have r5 := ql h5
  have r6 := ql h6
  have r7 := ql h7
  have r8 := ql h8
  have r9 := ql h9
  have r10 := q h10
  have r11 := ql h11
  have r12 := ql h12
  have r13 := ql h13
  have r14 := ql h14
  have r15 := q h15
  have r16 := ql h16
  have r17 := q h17
  have r18 := ql h18
  have r19 := ql h19
  have r20 := ql h20
  have r21 := ql h21
  have r22 := ql h22
  have r23 := ql h23
  have r24 := ql h24
  have r25 := ql h25
  have r26 := ql h26
  have r27 := ql h27
  have r28 := ql h28
  have r29 := ql h29
  have r30 := ql h30
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  push_cast at r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
  have hAz0 : dAz s ≠ 0 := ne_of_gt h4
  have e1 : Y1 s * dAz s = -dA0 s := by rw [Y1, div_mul_cancel₀ _ hAz0]
  have e2 : Y2 s * dAz s = dAh s := by rw [Y2, div_mul_cancel₀ _ hAz0]
  have e3 : tau3 s * dAz s = dAr s := by rw [tau3, div_mul_cancel₀ _ hAz0]
  have f1 := congrArg (fun x : ℚ => (x : ℝ)) e1
  have f2 := congrArg (fun x : ℚ => (x : ℝ)) e2
  have f3 := congrArg (fun x : ℚ => (x : ℝ)) e3
  push_cast at f1 f2 f3
  exact claims3_step h ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ f1 f2 f3 r14
    r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30

theorem c3_state : ∀ k, k ≤ 12 → C2 (45 + 4 * k) (state3 k)
  | 0, _ => c2_seed
  | k + 1, hk => by
    have := c3_step (45 + 4 * k) (state3 k) (chk3_state k (by omega)) (c3_state k (by omega))
    rwa [show 45 + 4 * k + 4 = 45 + 4 * (k + 1) by ring] at this

/-- **Phase-3 output** at level 93. -/
theorem partC_out : Out 93 (state3 12).a (state3 12).d := (c3_state 12 le_rfl).1

theorem partC_ratio : (((state3 12).a : ℝ) - 1) / (state3 12).d < 1672366707 / 10 ^ 9 := by
  have := (Rat.cast_lt (K := ℝ)).2 final_ratio3
  push_cast at this; exact this

end AK
