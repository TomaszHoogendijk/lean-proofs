import ArithmeticKakeya.CertRules2

/-!
# The certificate interpreter

A certificate step (`Stp`) names an instruction kind, up to four earlier steps as inputs, up to
two sample counts, a level, and up to three rational outputs. `Stp.sem` is the claim the step
stands for at its level (the coordinates of the certificate file `scripts/certificate-568.json`):

* `Z (z1, z2, zb)` : `ZC n z1 z2 zb ∧ 0 ≤ zb`
* `J (j, i)` : `Row1 n (1/i) (j/i - 1)`,  `L (l, c)` : `Row0 n (1/c) (l/c - 1)`
* `V (t, f, r)` : `Row2 n (1/f) (t/f - 1) (r/f)`,  `D (a, f)` : `DC n a f`
* `A (a, d)` : `Obs n a d ∧ ClaimC n a d`,  `p` : `Out n 2 p`.

`stepB c i` checks step `i` of the list `c` with exact rational arithmetic; `cert_sound` shows
that if every step passes, every step's claim holds.
-/

namespace AK
open AK.Num

attribute [local irreducible] Q

inductive Ty | Z | J | L | V | D | A | P
  deriving DecidableEq

inductive Kd
  | oZ | oJ | oD | oA | oV | oL | obs | beta | r0 | r1 | r2 | cross | shift | retain | double
  deriving DecidableEq

def Kd.ty : Kd → Ty
  | .oZ => .Z | .oJ => .J | .oD => .D | .oA => .A | .oV => .V | .oL => .L
  | .obs => .A | .beta => .P | .r0 => .L | .r1 => .J | .r2 => .V
  | .cross => .D | .shift => .Z | .retain => .Z | .double => .D

structure Stp where
  kd : Kd
  i1 : ℕ
  i2 : ℕ
  i3 : ℕ
  i4 : ℕ
  k1 : ℕ
  k2 : ℕ
  lev : ℕ
  o1 : ℚ
  o2 : ℚ
  o3 : ℚ

def semT : Ty → ℕ → ℚ → ℚ → ℚ → Prop
  | .Z, n, a, b, c => ZC n (a : ℝ) b c ∧ (0 : ℝ) ≤ c
  | .J, n, a, b, _ => Row1 n (1 / (b : ℝ)) ((a : ℝ) / b - 1)
  | .L, n, a, b, _ => Row0 n (1 / (b : ℝ)) ((a : ℝ) / b - 1)
  | .V, n, a, b, c => Row2 n (1 / (b : ℝ)) ((a : ℝ) / b - 1) ((c : ℝ) / b)
  | .D, n, a, b, _ => DC n (a : ℝ) b
  | .A, n, a, b, _ => Obs n (a : ℝ) b ∧ ClaimC n (a : ℝ) b
  | .P, n, a, _, _ => Out n 2 (a : ℝ)

def Stp.sem (s : Stp) : Prop := semT s.kd.ty s.lev s.o1 s.o2 s.o3

def dflt : Stp := ⟨.oZ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def G (c : List Stp) (j : ℕ) : Stp := c.getD j dflt

/-! Sample constants with the round-44 values written as literals (`old_eqs`), so that the
kernel does not recompute round 44 at every step. -/

def fL : ℚ := 1 / oL2
def gL : ℚ := oL1 / oL2 - 1
def KCq (k : ℕ) : ℚ := if k = 16 then d16.Ks else if k = 6 then d6.Ks else Kb fL gL k
def LCq (k : ℕ) : ℚ := if k = 16 then d16.Ls else if k = 6 then d6.Ls else Lb fL gL k
def okCq (k : ℕ) : Prop :=
  k = 16 ∨ k = 6 ∨ (k ≠ 16 ∧ k ≠ 6 ∧ 2 ≤ k ∧ k ≤ 268 ∧ 1 ≤ Kb fL gL k ∧ 2 * Kb fL gL k ≤ Lb fL gL k)
instance (k : ℕ) : Decidable (okCq k) := by unfold okCq; infer_instance

lemma f44_eq : f44 = fL := old_eqs.2.2.2.2.2.2.2.2.2.2.1
lemma g44_eq : g44 = gL := old_eqs.2.2.2.2.2.2.2.2.2.2.2
lemma KCq_eq (k : ℕ) : KCq k = KC k := by simp only [KCq, KC, KB, f44_eq, g44_eq]
lemma LCq_eq (k : ℕ) : LCq k = LC k := by simp only [LCq, LC, LB, f44_eq, g44_eq]
lemma okCq_iff {k : ℕ} (h : okCq k) : okC k := by
  simpa only [okCq, okC, KB, LB, f44_eq, g44_eq] using h

def DLT : ℕ := 2 * 1400 + 9

def stepB (c : List Stp) (i : ℕ) : Bool :=
  match (G c i).kd with
  | .oZ => decide ((G c i).o1 = oZ1 ∧ (G c i).o2 = oZ2 ∧ (G c i).o3 = oZ3 ∧ 96 ≤ (G c i).lev ∧
      0 ≤ (G c i).o3)
  | .oJ => decide ((G c i).o1 = oJ1 ∧ (G c i).o2 = oJ2 ∧ 96 ≤ (G c i).lev)
  | .oD => decide ((G c i).o1 = oD1 ∧ (G c i).o2 = oD2 ∧ 96 ≤ (G c i).lev)
  | .oA => decide ((G c i).o1 = oA1 ∧ (G c i).o2 = oA2 ∧ 96 ≤ (G c i).lev)
  | .oV => decide ((G c i).o1 = oV1 ∧ (G c i).o2 = oV2 ∧ (G c i).o3 = oV3 ∧ 96 ≤ (G c i).lev)
  | .oL => decide ((G c i).o1 = oL1 ∧ (G c i).o2 = oL2 ∧ 96 ≤ (G c i).lev)
  | .obs => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c (G c i).i1).kd.ty = .Z ∧
      (G c (G c i).i2).kd.ty = .J ∧ 52 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 4 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 4 ≤ (G c i).lev ∧
      okObs (G c (G c i).i1).o1 (G c (G c i).i1).o2 (G c (G c i).i2).o1 (G c (G c i).i2).o2
        (G c i).o1 (G c i).o2)
  | .beta => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c (G c i).i1).kd.ty = .Z ∧
      (G c (G c i).i2).kd.ty = .J ∧ 52 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 4 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 4 ≤ (G c i).lev ∧
      okBeta (G c (G c i).i1).o1 (G c (G c i).i1).o2 (G c (G c i).i2).o1 (G c (G c i).i2).o2
        (G c i).o1)
  | .r0 => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧
      (G c (G c i).i1).kd.ty = .A ∧ (G c (G c i).i2).kd.ty = .L ∧ (G c (G c i).i3).kd.ty = .L ∧
      1 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 1 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 1 ≤ (G c i).lev ∧ (G c (G c i).i3).lev + 1 ≤ (G c i).lev ∧
      okR0 (G c (G c i).i1).o1 (G c (G c i).i1).o2 (G c (G c i).i2).o1 (G c (G c i).i2).o2
        (G c (G c i).i3).o1 (G c (G c i).i3).o2 (G c i).o1 (G c i).o2)
  | .r1 => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧
      (G c (G c i).i1).kd.ty = .A ∧ (G c (G c i).i2).kd.ty = .J ∧ (G c (G c i).i3).kd.ty = .V ∧
      1 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 1 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 1 ≤ (G c i).lev ∧ (G c (G c i).i3).lev + 1 ≤ (G c i).lev ∧
      okR1 (G c (G c i).i1).o1 (G c (G c i).i1).o2
        (1 / (G c (G c i).i2).o2) ((G c (G c i).i2).o1 / (G c (G c i).i2).o2 - 1)
        (1 / (G c (G c i).i3).o2) ((G c (G c i).i3).o1 / (G c (G c i).i3).o2 - 1)
        ((G c (G c i).i3).o3 / (G c (G c i).i3).o2) (G c i).o1 (G c i).o2)
  | .r2 => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧ (G c i).i4 < i ∧
      (G c (G c i).i1).kd.ty = .A ∧ (G c (G c i).i2).kd.ty = .V ∧ (G c (G c i).i3).kd.ty = .J ∧
      (G c (G c i).i4).kd.ty = .V ∧
      1 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 1 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 1 ≤ (G c i).lev ∧ (G c (G c i).i3).lev + 1 ≤ (G c i).lev ∧
      (G c (G c i).i4).lev + 1 ≤ (G c i).lev ∧
      okR2 (G c (G c i).i1).o1 (G c (G c i).i1).o2
        (1 / (G c (G c i).i3).o2) ((G c (G c i).i3).o1 / (G c (G c i).i3).o2 - 1)
        (1 / (G c (G c i).i2).o2) ((G c (G c i).i2).o1 / (G c (G c i).i2).o2 - 1)
        ((G c (G c i).i2).o3 / (G c (G c i).i2).o2)
        (1 / (G c (G c i).i4).o2) ((G c (G c i).i4).o1 / (G c (G c i).i4).o2 - 1)
        ((G c (G c i).i4).o3 / (G c (G c i).i4).o2) (G c i).o1 (G c i).o2 (G c i).o3)
  | .cross => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧
      (G c (G c i).i1).kd.ty = .D ∧ (G c (G c i).i2).kd.ty = .Z ∧
      52 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 4 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 4 ≤ (G c i).lev ∧ okCq (G c i).k1 ∧
      okCr (G c (G c i).i1).o1 (G c (G c i).i1).o2
        (G c (G c i).i2).o1 (G c (G c i).i2).o2 (G c (G c i).i2).o3
        (KCq (G c i).k1 / LCq (G c i).k1) (1 / LCq (G c i).k1) (1 / LCq (G c i).k1)
        (G c i).o1 (G c i).o2)
  | .shift => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧
      (G c (G c i).i1).kd.ty = .A ∧ (G c (G c i).i2).kd.ty = .P ∧ (G c (G c i).i3).kd.ty = .D ∧
      52 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 4 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 4 ≤ (G c i).lev ∧ (G c (G c i).i3).lev + 4 ≤ (G c i).lev ∧
      okCq (G c i).k1 ∧
      okSh (G c (G c i).i1).o1 (G c (G c i).i1).o2 0 (G c (G c i).i2).o1
        (KCq (G c i).k1 / LCq (G c i).k1) (1 / LCq (G c i).k1) (1 / LCq (G c i).k1)
        (G c (G c i).i3).o1 (G c (G c i).i3).o2 (G c i).o1 (G c i).o2 (G c i).o3)
  | .retain => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧ (G c i).i4 < i ∧
      (G c (G c i).i1).kd.ty = .Z ∧ (G c (G c i).i2).kd.ty = .L ∧ (G c (G c i).i3).kd.ty = .P ∧
      (G c (G c i).i4).kd.ty = .D ∧
      56 ≤ (G c i).lev ∧ (G c (G c i).i1).lev + 8 ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + 8 ≤ (G c i).lev ∧ (G c (G c i).i3).lev + 8 ≤ (G c i).lev ∧
      (G c (G c i).i4).lev + 8 ≤ (G c i).lev ∧ okCq (G c i).k1 ∧
      okRet (G c (G c i).i1).o1 (G c (G c i).i1).o2 (G c (G c i).i2).o1 (G c (G c i).i2).o2
        (G c (G c i).i3).o1
        (KCq (G c i).k1 / LCq (G c i).k1) (1 / LCq (G c i).k1) (1 / LCq (G c i).k1)
        (G c (G c i).i4).o1 (G c (G c i).i4).o2 (G c i).o1 (G c i).o2 (G c i).o3)
  | .double => decide ((G c i).i1 < i ∧ (G c i).i2 < i ∧ (G c i).i3 < i ∧
      (G c (G c i).i1).kd.ty = .D ∧ (G c (G c i).i2).kd.ty = .Z ∧ (G c (G c i).i3).kd.ty = .D ∧
      48 + DLT ≤ (G c i).lev ∧ (G c (G c i).i1).lev + DLT ≤ (G c i).lev ∧
      (G c (G c i).i2).lev + DLT ≤ (G c i).lev ∧ (G c (G c i).i3).lev + DLT ≤ (G c i).lev ∧
      okCq (G c i).k1 ∧ okCq (G c i).k2 ∧
      okDb (G c (G c i).i1).o1 (G c (G c i).i1).o2
        (G c (G c i).i2).o1 (G c (G c i).i2).o2 (G c (G c i).i2).o3
        (KCq (G c i).k1 / LCq (G c i).k1) (1 / LCq (G c i).k1) (1 / LCq (G c i).k1)
        (G c (G c i).i3).o1 (G c (G c i).i3).o2
        (KCq (G c i).k2 / LCq (G c i).k2) (1 / LCq (G c i).k2) (1 / LCq (G c i).k2)
        (G c i).o1 (G c i).o2)

/-- Checks steps `a, a+1, …, a+k-1`. -/
def rangeB (c : List Stp) (a k : ℕ) : Bool := (List.range' a k).all (stepB c)

end AK
