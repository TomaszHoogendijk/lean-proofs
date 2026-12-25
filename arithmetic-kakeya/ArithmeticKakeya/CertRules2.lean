import ArithmeticKakeya.CertRules

/-!
# The certificate's double instruction and its six inherited inputs
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace AK
open KT KT.FinDist

attribute [local irreducible] Q

/-! ### double -/

def YstarQ (a f z1 z2 zb M h d : ℚ) : ℚ :=
  (M + (z1 * M - z2 * h - zb * d) - a * (3 * h - 2 * M + d) - f * d) / (1 - a)
def qDQ (a f z1 z2 zb an bn cn M h d : ℚ) : ℚ :=
  (h - bn * h + cn * M - YstarQ a f z1 z2 zb M h d) / (1 - an)
def A0Q (M B h q : ℚ) : ℚ := 3 * M + 2 * B - 2 * h - 2 * q
def A1Q (M B h q : ℚ) : ℚ := (38 * M + 18 * B - 24 * h - 18 * q) / 10
def T0Q (l c0 ak bk ck M h d : ℚ) : ℚ :=
  l * (3 * h - 2 * M) + (1 - l) * (h - bk * h + ck * M) + c0 * d - M
def DbEq (a f z1 z2 zb an bn cn l c0 ak bk ck : ℚ) (N : ℕ) (M h d : ℚ) : ℚ :=
  (1 - (1 - l) * (1 - ak) / (2 / 5)) * A0Q M (M - d) h (qDQ a f z1 z2 zb an bn cn M h d) +
    (1 - l) * (1 - ak) / (2 / 5) * A1Q M (M - d) h (qDQ a f z1 z2 zb an bn cn M h d) +
    2 * (49 / 50) ^ N * M - T0Q l c0 ak bk ck M h d

lemma DbEq_cast (a f z1 z2 zb an bn cn l c0 ak bk ck : ℚ) (N : ℕ) (M h d : ℚ) :
    ((DbEq a f z1 z2 zb an bn cn l c0 ak bk ck N M h d : ℚ) : ℝ) =
      DbE (a : ℝ) f z1 z2 zb an bn cn l c0 ak bk ck N M h d := by
  simp only [DbEq, DbE, YstarQ, Ystar, qDQ, qD, A0Q, A0D, A1Q, A1D, T0Q, T0D]
  push_cast; ring

/-- The chain length of the certificate. -/
def NCh : ℕ := 1400

attribute [local irreducible] NCh

def okDb (a f z1 z2 zb an bn cn l c0 ak bk ck a' f' : ℚ) : Prop :=
  0 ≤ a ∧ a < 1 ∧ an < 1 ∧ 0 ≤ 1 - an - cn ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ ak ∧ ak ≤ 1 ∧
    0 ≤ 1 - ak - ck ∧ (1 - l) * (1 - ak) / (2 / 5) ≤ 49 / 50 ∧
    0 < DbEq a f z1 z2 zb an bn cn l c0 ak bk ck NCh 1 0 0 ∧
    a' * DbEq a f z1 z2 zb an bn cn l c0 ak bk ck NCh 1 0 0 ≤
      -DbEq a f z1 z2 zb an bn cn l c0 ak bk ck NCh 0 1 0 ∧
    f' * DbEq a f z1 z2 zb an bn cn l c0 ak bk ck NCh 1 0 0 ≤
      -DbEq a f z1 z2 zb an bn cn l c0 ak bk ck NCh 0 0 1
instance (a f z1 z2 zb an bn cn l c0 ak bk ck a' f' : ℚ) :
    Decidable (okDb a f z1 z2 zb an bn cn l c0 ak bk ck a' f') := by unfold okDb; infer_instance

lemma sound_double {n kn kk : ℕ} (hn : 48 ≤ n) {a f z1 z2 zb l c0 a' f' : ℚ}
    (hD : DC n (a : ℝ) f) (hZ : ZC n (z1 : ℝ) z2 zb) (hzb : (0 : ℝ) ≤ zb) (hDt : DC n (l : ℝ) c0)
    (hk1 : okC kn) (hk2 : okC kk)
    (hok : okDb a f z1 z2 zb (KC kn / LC kn) (1 / LC kn) (1 / LC kn) l c0 (KC kk / LC kk)
      (1 / LC kk) (1 / LC kk) a' f') :
    DC (n + (2 * NCh + 9)) (a' : ℝ) f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hok
  have r1 := ql h1; have r2 := qlt h2; have r3 := qlt h3; have r4 := ql h4; have r5 := ql h5
  have r6 := ql h6; have r7 := ql h7; have r8 := ql h8; have r9 := ql h9; have r10 := ql h10
  have r11 := qlt h11; have r12 := ql h12; have r13 := ql h13
  simp only [DbEq_cast, Rat.cast_mul, Rat.cast_neg] at r11 r12 r13
  push_cast at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  exact @dc_double n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NCh hD hZ hDt (@srC kn n hk1 hn) (@srC kk n hk2 hn)
    r1 r2 r3 r4 hzb r5 r6 r7 r8 r9 r10 r11 r12 r13

/-! ### the inherited inputs (step 12 of Part II, and the seed row 0) -/

def oZ1 : ℚ := 339026961701202826176691515953/50000000000000000000000000000
def oZ2 : ℚ := 1585124175294672346332981740067/500000000000000000000000000000
def oZ3 : ℚ := 780042012462468660807381768183/500000000000000000000000000000
def oJ1 : ℚ := 17676391165022222388216207361687/29061402303847937575735763973487
def oJ2 : ℚ := 500000000000000000000000000000/29061402303847937575735763973487
def oD1 : ℚ := 13706270917559698560395302587909/22921906664994790213414884493505
def oD2 : ℚ := 0
def oA1 : ℚ := 4784381332998958042682976898701/200000000000000000000000000000
def oA2 : ℚ := 13706270917559698560395302587909/1000000000000000000000000000000
def oV1 : ℚ := 87932422304458172057211632568797/143610012218655225956864738045609
def oV2 : ℚ := 1000000000000000000000000000000/143610012218655225956864738045609
def oV3 : ℚ := 2445214555322564466461650580556/143610012218655225956864738045609
def oL1 : ℚ := 11624541002122960540090583065505/19108044605421902516566878403007
def oL2 : ℚ := 1000000000000000000000000000000/57324133816265707549700635209021

open AK.Num in
theorem old_eqs : (state4 12).a = oA1 ∧ (state4 12).d = oA2 ∧ (state4 12).z1 = oZ1 ∧
    (state4 12).z2 = oZ2 ∧ (state4 12).zb = oZ3 ∧ (state4 12).V1.f = 1 / oJ2 ∧
    (state4 12).V1.g = oJ1 / oJ2 - 1 ∧ (state4 12).V2.f = 1 / oV2 ∧
    (state4 12).V2.g = oV1 / oV2 - 1 ∧ (state4 12).V2.r = oV3 / oV2 ∧
    f44 = 1 / oL2 ∧ g44 = oL1 / oL2 - 1 := by
  decide +kernel

theorem old_tau : (5 / 2 : ℚ) ≤ Num.tau4 (Num.state4 11) := by decide +kernel


open AK.Num

/-- (S1) at the end of the step 12, from the checked step `11 → 12`. -/
theorem zc_of_chk (n : ℕ) (hn : 48 ≤ n) (s : St2) (hc : chk4 s = true) (ht : (5 / 2 : ℚ) ≤ tau4 s)
    (h : C2 n s) : ZC (n + 4) ((step4 s).z1 : ℝ) (step4 s).z2 (step4 s).zb := by
  simp only [chk4, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩ := hc
  have r0 := ql h0
  have r1 := ql h1
  have r2 := qlt h2
  have r3 := ql h3
  have r4 := qlt h4
  have r5 := ql h5
  have r6 := ql h6
  have r7 := ql h7
  have r8 := ql h8
  have r9 := ql h9
  have r19 := ql h19
  have r20 := ql h20
  have r21 := ql h21
  have rt := ql ht
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r19 r20 r21 rt
  have hAz0 : dAz4 s ≠ 0 := ne_of_gt h4
  have e3 : tau4 s * dAz4 s = dAr4 s := by rw [tau4, div_mul_cancel₀ _ hAz0]
  have f3 := congrArg (fun x : ℚ => (x : ℝ)) e3
  push_cast at f3
  obtain ⟨hO, hOb, hB, hC, -, -⟩ := h
  exact @zc_step4 n hn _ _ _ _ _ _ _ _ _ hO hB hC ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ f3 rt
    r19 r20 r21

lemma c2_96 : C2 96 (state4 12) := c4_state 12 le_rfl
lemma c2_92 : C2 92 (state4 11) := c4_state 11 (by norm_num)

theorem oldZ_sem : ZC 96 (oZ1 : ℝ) oZ2 oZ3 := by
  have h := zc_of_chk 92 (by norm_num) (state4 11) (chk4_state 11 (by norm_num)) old_tau c2_92
  have e : step4 (state4 11) = state4 12 := rfl
  rw [e, old_eqs.2.2.1, old_eqs.2.2.2.1, old_eqs.2.2.2.2.1] at h
  exact h

theorem oldA_sem : Obs 96 (oA1 : ℝ) oA2 ∧ ClaimC 96 (oA1 : ℝ) oA2 := by
  obtain ⟨hO, hOb, hB, hC, -, -⟩ := c2_96
  rw [old_eqs.1, old_eqs.2.1] at hOb hC
  exact ⟨hOb, hC⟩

theorem oldD_sem : DC 96 (oD1 : ℝ) oD2 := by
  obtain ⟨hO, -⟩ := c2_96
  rw [old_eqs.1, old_eqs.2.1] at hO
  have h1 : (0 : ℚ) < oA1 - 1 := by decide +kernel
  have h2 : oD1 * (oA1 - 1) ≤ oA2 := by decide +kernel
  have r1 := qlt h1; have r2 := ql h2
  push_cast at r1 r2
  have := @DC.of_out 96 _ (@Out.toP 96 _ _ _ hO r1 r2)
  have e : ((oD2 : ℚ) : ℝ) = 0 := by simp [oD2]
  rw [e]; assumption

theorem oldJ_sem : Row1 96 (1 / (oJ2 : ℝ)) ((oJ1 : ℝ) / oJ2 - 1) := by
  obtain ⟨-, -, -, -, h1, -⟩ := c2_96
  rw [old_eqs.2.2.2.2.2.1, old_eqs.2.2.2.2.2.2.1] at h1
  have e1 : ((1 / oJ2 : ℚ) : ℝ) = 1 / (oJ2 : ℝ) := by push_cast; ring
  have e2 : ((oJ1 / oJ2 - 1 : ℚ) : ℝ) = (oJ1 : ℝ) / oJ2 - 1 := by push_cast; ring
  rw [e1, e2] at h1; assumption

theorem oldV_sem : Row2 96 (1 / (oV2 : ℝ)) ((oV1 : ℝ) / oV2 - 1) ((oV3 : ℝ) / oV2) := by
  obtain ⟨-, -, -, -, -, h2⟩ := c2_96
  rw [old_eqs.2.2.2.2.2.2.2.1, old_eqs.2.2.2.2.2.2.2.2.1, old_eqs.2.2.2.2.2.2.2.2.2.1] at h2
  have e1 : ((1 / oV2 : ℚ) : ℝ) = 1 / (oV2 : ℝ) := by push_cast; ring
  have e2 : ((oV1 / oV2 - 1 : ℚ) : ℝ) = (oV1 : ℝ) / oV2 - 1 := by push_cast; ring
  have e3 : ((oV3 / oV2 : ℚ) : ℝ) = (oV3 : ℝ) / oV2 := by push_cast; ring
  rw [e1, e2, e3] at h2; assumption

theorem oldL_sem : Row0 96 (1 / (oL2 : ℝ)) ((oL1 : ℝ) / oL2 - 1) := by
  have h : Row0 44 (f44 : ℝ) (g44 : ℝ) := row0_44
  rw [old_eqs.2.2.2.2.2.2.2.2.2.2.1, old_eqs.2.2.2.2.2.2.2.2.2.2.2] at h
  have e1 : ((1 / oL2 : ℚ) : ℝ) = 1 / (oL2 : ℝ) := by push_cast; ring
  have e2 : ((oL1 / oL2 - 1 : ℚ) : ℝ) = (oL1 : ℝ) / oL2 - 1 := by push_cast; ring
  rw [e1, e2] at h
  exact @Row0.mono 44 96 _ _ h (by norm_num)

end AK
