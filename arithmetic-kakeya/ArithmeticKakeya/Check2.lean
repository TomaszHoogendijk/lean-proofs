import ArithmeticKakeya.Check
import ArithmeticKakeya.PairAlg

/-!
# Phase-2 numerics (Part I §§5–8, finite rule (40, 15)), checked exactly

The state is `(a, d, z₁, z₂, z_b, V₁, V₂)`; the coefficients of `z` come from the linear form
`ExF` of the two-copy step, solved for `z`.
-/

namespace AK.Num

structure St2 where
  a : ℚ
  d : ℚ
  z1 : ℚ
  z2 : ℚ
  zb : ℚ
  V1 : Row
  V2 : Row

/-- `ExF` at the state, with the sample rules (40 samples outer, 15 for the pair). -/
def EFq (s : St2) (m0 h z db dw ρ q iR iT : ℚ) : ℚ :=
  AK.ExF s.a s.d s.z1 s.z2 s.zb (2 / 41) (1 / 820) 0 (1 / 8) (1 / 120) 0 m0 h z db dw ρ q iR iT

def cA0 (s : St2) : ℚ := EFq s 1 0 0 0 0 0 0 0 0
def cAh (s : St2) : ℚ := EFq s 0 1 0 0 0 0 0 0 0
def cAz (s : St2) : ℚ := EFq s 0 0 1 0 0 0 0 0 0
def cAb (s : St2) : ℚ := EFq s 0 0 0 1 0 0 0 0 0
def cAw (s : St2) : ℚ := EFq s 0 0 0 0 1 0 0 0 0
def cAr (s : St2) : ℚ := EFq s 0 0 0 0 0 1 0 0 0
def cAq (s : St2) : ℚ := EFq s 0 0 0 0 0 0 1 0 0
def cAR (s : St2) : ℚ := EFq s 0 0 0 0 0 0 0 1 0
def cAT (s : St2) : ℚ := EFq s 0 0 0 0 0 0 0 0 1

def Z1 (s : St2) : ℚ := -cA0 s / cAz s
def Z2 (s : St2) : ℚ := cAh s / cAz s
def tau (s : St2) : ℚ := cAr s / cAz s

/-- One phase-2 step with outward rounding. -/
def step2 (s : St2) : St2 :=
  let Ds := s.V1.f; let E := s.V1.g; let k1 := Ds - E - 1
  { a := up (1 + (1 + Ds + 2 * E + Ds * Z1 s) / k1)
    d := dn (1 + (Ds * Z2 s + 3 * E + 2) / k1)
    z1 := up (Z1 s), z2 := dn (Z2 s), zb := dn (cAb s / cAz s)
    V1 := rnd (Cop s.V1 s.a s.d (A1 s.V2)) false
    V2 := rnd (Cop s.V2 s.a s.d (Bop s.V2 s.V1)) true }

def chk2 (s : St2) : Bool :=
  let t := step2 s
  let a := s.a; let d := s.d
  let Ds := s.V1.f; let E := s.V1.g
  let f2 := s.V2.f; let g2 := s.V2.g; let r2 := s.V2.r
  let k1 := Ds - E - 1; let k2 := f2 - g2 - 1
  let w1 := f2 / (1 + f2)
  let wB := Ds * w1 / (k1 + w1)
  decide (0 ≤ d) && decide (0 ≤ a - 1 - d) && decide (0 < a - 1) && decide (0 ≤ s.zb) &&
  decide (0 < cAz s) && decide (0 ≤ cAb s) && decide (0 ≤ cAw s) && decide (0 ≤ cAq s) &&
  decide (0 ≤ cAR s) && decide (0 ≤ cAT s) &&
  decide (0 ≤ E) && decide (0 < k1) && decide (0 ≤ Ds) && decide (0 < k2) && decide (0 ≤ f2) &&
  decide (1 + Ds + 2 * E + Ds * Z1 s ≤ (t.a - 1) * k1) &&
  decide (t.d * k1 ≤ k1 + (Ds * Z2 s + 3 * E + 2)) &&
  decide (Ds - E ≤ Ds * tau s) && decide (6 * k1 + 1 ≤ Ds * tau s) &&
  decide (-cA0 s ≤ t.z1 * cAz s) && decide (t.z2 * cAz s ≤ cAh s) &&
  decide (t.zb * cAz s ≤ cAb s) &&
  -- row 1
  decide ((w1 * (Ds * a) + k1 * (r2 / (1 + f2))) / (w1 + k1) ≤ t.V1.f) &&
  decide (t.V1.g ≤ (w1 * (Ds * d + E) + k1 * (-(f2 - g2) / (1 + f2))) / (w1 + k1)) &&
  -- row 2
  decide ((wB * (f2 * a) + k2 * 0) / (wB + k2) ≤ t.V2.f) &&
  decide (t.V2.g ≤ (wB * (f2 * d + g2) +
      k2 * ((k1 * (-(f2 - g2) / (1 + f2)) + w1 * E) / (k1 + w1))) / (wB + k2)) &&
  decide ((wB * r2 + k2 * ((k1 * (r2 / (1 + f2)) + w1 * Ds) / (k1 + w1))) / (wB + k2) ≤ t.V2.r)

/-- The seed: Part A's state 44, with the claim (B) of its row 0. -/
def seed2 : St2 :=
  let s := state 44; let B := s.V0.f; let C := s.V0.g; let k0 := B - C - 1
  ⟨s.a, s.d, (3 + 2 * B + C) / k0, (3 + 2 * C) / k0, (1 + C) / k0, s.V1, s.V2⟩

def state2 : ℕ → St2
  | 0 => seed2
  | n + 1 => step2 (state2 n)

def allChk2 : ℕ → St2 → Bool
  | 0, _ => true
  | n + 1, s => chk2 s && allChk2 n (step2 s)

theorem allChk2_12 : allChk2 12 seed2 = true := by decide +kernel

/-- The extra condition for claim (C) at the seed (round 43 of Part A). -/
theorem seedC_ok : (6 * ((state 43).V1.f - (state 43).V1.g - 1) + 1) *
    ((state 43).V0.f - (state 43).V0.g - 1) ≤ (state 43).V1.f * (state 43).V0.f := by
  decide +kernel

theorem seed_k0 : 0 < (state 44).V0.f - (state 44).V0.g - 1 := by decide +kernel

theorem final_ratio2 : ((state2 12).a - 1) / (state2 12).d < 1672398086 / 10 ^ 9 := by
  decide +kernel

theorem final_ratio2_exact : ((state2 12).a - 1) / (state2 12).d =
    22914135043401094804065438150949 / 13701364070269028343822560051558 := by
  decide +kernel

lemma state2_eq (n : ℕ) : state2 n = step2^[n] seed2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

lemma allChk2_spec : ∀ (N : ℕ) (s : St2), allChk2 N s = true → ∀ n < N, chk2 (step2^[n] s) = true
  | 0, _, _, n, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, s, h, n, hn => by
    simp only [allChk2, Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n => rw [Function.iterate_succ_apply]; exact allChk2_spec N (step2 s) h.2 n (by omega)

theorem chk2_state (n : ℕ) (hn : n < 12) : chk2 (state2 n) = true := by
  rw [state2_eq]; exact allChk2_spec 12 seed2 allChk2_12 n hn

end AK.Num
