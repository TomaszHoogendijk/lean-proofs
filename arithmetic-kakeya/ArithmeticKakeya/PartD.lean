import ArithmeticKakeya.PartB
import ArithmeticKakeya.PartC
import ArithmeticKakeya.Check4
import ArithmeticKakeya.Step4

/-!
# Phase 4 (Part I §§5–8 with the fixed nested rules (N7)): twelve steps, level 48 to 96
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

lemma EF4_cast (s : St2) (m0 h z db dw ρ q iR iT : ℚ) :
    ((EFq4 s m0 h z db dw ρ q iR iT : ℚ) : ℝ) =
      EF4 s.a s.d s.z1 s.z2 s.zb m0 h z db dw ρ q iR iT := by
  simp only [EFq4, EF4, ExF]
  push_cast
  ring

@[push_cast] lemma e4_A0 (s : St2) : ((dA04 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 1 0 0 0 0 0 0 0 0 := by
  rw [dA04, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Ah (s : St2) : ((dAh4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 1 0 0 0 0 0 0 0 := by
  rw [dAh4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Az (s : St2) : ((dAz4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 1 0 0 0 0 0 0 := by
  rw [dAz4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Ab (s : St2) : ((dAb4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 1 0 0 0 0 0 := by
  rw [dAb4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Aw (s : St2) : ((dAw4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 1 0 0 0 0 := by
  rw [dAw4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Ar (s : St2) : ((dAr4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 1 0 0 0 := by
  rw [dAr4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_Aq (s : St2) : ((dAq4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 1 0 0 := by
  rw [dAq4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_AR (s : St2) : ((dAR4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 1 0 := by
  rw [dAR4, EF4_cast]; push_cast; rfl
@[push_cast] lemma e4_AT (s : St2) : ((dAT4 s : ℚ) : ℝ) = EF4 s.a s.d s.z1 s.z2 s.zb 0 0 0 0 0 0 0 0 1 := by
  rw [dAT4, EF4_cast]; push_cast; rfl

theorem c4_step (n : ℕ) (hn : 48 ≤ n) (s : St2) (hc : chk4 s = true) (h : C2 n s) : C2 (n + 4) (step4 s) := by
  simp only [chk4, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩ := hc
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
  have r10 := ql h10
  have r11 := q h11
  have r12 := ql h12
  have r13 := q h13
  have r14 := ql h14
  have r15 := ql h15
  have r16 := ql h16
  have r17 := ql h17
  have r18 := ql h18
  have r19 := ql h19
  have r20 := ql h20
  have r21 := ql h21
  have r22 := ql h22
  have r23 := ql h23
  have r24 := ql h24
  have r25 := ql h25
  have r26 := ql h26
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  push_cast at r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26
  have hAz0 : dAz4 s ≠ 0 := ne_of_gt h4
  have e1 : Y14 s * dAz4 s = -dA04 s := by rw [Y14, div_mul_cancel₀ _ hAz0]
  have e2 : Y24 s * dAz4 s = dAh4 s := by rw [Y24, div_mul_cancel₀ _ hAz0]
  have e3 : tau4 s * dAz4 s = dAr4 s := by rw [tau4, div_mul_cancel₀ _ hAz0]
  have f1 := congrArg (fun x : ℚ => (x : ℝ)) e1
  have f2 := congrArg (fun x : ℚ => (x : ℝ)) e2
  have f3 := congrArg (fun x : ℚ => (x : ℝ)) e3
  push_cast at f1 f2 f3
  exact claims4_step hn h ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ f1 f2 f3 r10
    r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26

lemma C2.mono {n n' : ℕ} {s : St2} (h : C2 n s) (hn : n ≤ n') : C2 n' s := by
  obtain ⟨hO, hOb, hB, hC, h1, h2⟩ := h
  exact ⟨hO.mono hn, hOb.mono hn, hB.mono hn, hC.mono hn, h1.mono hn, h2.mono hn⟩

theorem c4_state : ∀ k, k ≤ 12 → C2 (48 + 4 * k) (state4 k)
  | 0, _ => C2.mono c2_seed (by norm_num)
  | k + 1, hk => by
    have := c4_step (48 + 4 * k) (by omega) (state4 k) (chk4_state k (by omega))
      (c4_state k (by omega))
    rwa [show 48 + 4 * k + 4 = 48 + 4 * (k + 1) by ring] at this

/-- **Phase-4 output** at level 96. -/
theorem partD_out : Out 96 (state4 12).a (state4 12).d := (c4_state 12 le_rfl).1

lemma ratio_cast {a d : ℚ} (h : (a - 1) / d < 167236638 / 10 ^ 8) :
    ((a : ℝ) - 1) / d < 167236638 / 10 ^ 8 := by
  have := (Rat.cast_lt (K := ℝ)).2 h
  push_cast at this; exact this

theorem partD_ratio : (((state4 12).a : ℝ) - 1) / (state4 12).d < 167236638 / 10 ^ 8 :=
  ratio_cast final_ratio4

end AK
