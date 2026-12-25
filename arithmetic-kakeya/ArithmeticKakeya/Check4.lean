import ArithmeticKakeya.Check
import ArithmeticKakeya.PairAlg
import ArithmeticKakeya.Check2
import ArithmeticKakeya.Check3
import ArithmeticKakeya.CheckN

/-!
# Phase-4 numerics (Part I §§5–8 with the fixed nested rules (N7)), checked exactly

The state is `(a, d, z₁, z₂, z_b, V₁, V₂)`; the coefficients of `z` come from the linear form
`ExF` of the two-copy step, solved for `z`.
-/

namespace AK.Num


/-- `ExF` at the state, with the two fixed nested rules (N7). -/
def EFq4 (s : St2) (m0 h z db dw ρ q iR iT : ℚ) : ℚ :=
  AK.ExF s.a s.d s.z1 s.z2 s.zb (d16.Ks / d16.Ls) (1 / d16.Ls) (1 / d16.Ls)
    (d6.Ks / d6.Ls) (1 / d6.Ls) (1 / d6.Ls) m0 h z db dw ρ q iR iT

def dA04 (s : St2) : ℚ := EFq4 s 1 0 0 0 0 0 0 0 0
def dAh4 (s : St2) : ℚ := EFq4 s 0 1 0 0 0 0 0 0 0
def dAz4 (s : St2) : ℚ := EFq4 s 0 0 1 0 0 0 0 0 0
def dAb4 (s : St2) : ℚ := EFq4 s 0 0 0 1 0 0 0 0 0
def dAw4 (s : St2) : ℚ := EFq4 s 0 0 0 0 1 0 0 0 0
def dAr4 (s : St2) : ℚ := EFq4 s 0 0 0 0 0 1 0 0 0
def dAq4 (s : St2) : ℚ := EFq4 s 0 0 0 0 0 0 1 0 0
def dAR4 (s : St2) : ℚ := EFq4 s 0 0 0 0 0 0 0 1 0
def dAT4 (s : St2) : ℚ := EFq4 s 0 0 0 0 0 0 0 0 1

def Y14 (s : St2) : ℚ := -dA04 s / dAz4 s
def Y24 (s : St2) : ℚ := dAh4 s / dAz4 s
def tau4 (s : St2) : ℚ := dAr4 s / dAz4 s

/-- One phase-4 step with outward rounding. -/
def step4 (s : St2) : St2 :=
  let Ds := s.V1.f; let E := s.V1.g; let k1 := Ds - E - 1
  { a := up (1 + (1 + Ds + 2 * E + Ds * Y14 s) / k1)
    d := dn (1 + (Ds * Y24 s + 3 * E + 2) / k1)
    z1 := up (Y14 s), z2 := dn (Y24 s), zb := dn (dAb4 s / dAz4 s)
    V1 := rnd (Cop s.V1 s.a s.d (A1 s.V2)) false
    V2 := rnd (Cop s.V2 s.a s.d (Bop s.V2 s.V1)) true }

def chk4 (s : St2) : Bool :=
  let t := step4 s
  let a := s.a; let d := s.d
  let Ds := s.V1.f; let E := s.V1.g
  let f2 := s.V2.f; let g2 := s.V2.g; let r2 := s.V2.r
  let k1 := Ds - E - 1; let k2 := f2 - g2 - 1
  let w1 := f2 / (1 + f2)
  let wB := Ds * w1 / (k1 + w1)
  decide (0 ≤ d) && decide (0 ≤ a - 1 - d) && decide (0 < a - 1) && decide (0 ≤ s.zb) &&
  decide (0 < dAz4 s) && decide (0 ≤ dAb4 s) && decide (0 ≤ dAw4 s) && decide (0 ≤ dAq4 s) &&
  decide (0 ≤ dAR4 s) && decide (0 ≤ dAT4 s) &&
  decide (0 ≤ E) && decide (0 < k1) && decide (0 ≤ Ds) && decide (0 < k2) && decide (0 ≤ f2) &&
  decide (1 + Ds + 2 * E + Ds * Y14 s ≤ (t.a - 1) * k1) &&
  decide (t.d * k1 ≤ k1 + (Ds * Y24 s + 3 * E + 2)) &&
  decide (Ds - E ≤ Ds * tau4 s) && decide (6 * k1 + 1 ≤ Ds * tau4 s) &&
  decide (-dA04 s ≤ t.z1 * dAz4 s) && decide (t.z2 * dAz4 s ≤ dAh4 s) &&
  decide (t.zb * dAz4 s ≤ dAb4 s) &&
  -- row 1
  decide ((w1 * (Ds * a) + k1 * (r2 / (1 + f2))) / (w1 + k1) ≤ t.V1.f) &&
  decide (t.V1.g ≤ (w1 * (Ds * d + E) + k1 * (-(f2 - g2) / (1 + f2))) / (w1 + k1)) &&
  -- row 2
  decide ((wB * (f2 * a) + k2 * 0) / (wB + k2) ≤ t.V2.f) &&
  decide (t.V2.g ≤ (wB * (f2 * d + g2) +
      k2 * ((k1 * (-(f2 - g2) / (1 + f2)) + w1 * E) / (k1 + w1))) / (wB + k2)) &&
  decide ((wB * r2 + k2 * ((k1 * (r2 / (1 + f2)) + w1 * Ds) / (k1 + w1))) / (wB + k2) ≤ t.V2.r)

def state4 : ℕ → St2
  | 0 => seed2
  | n + 1 => step4 (state4 n)

def allChk4 : ℕ → St2 → Bool
  | 0, _ => true
  | n + 1, s => chk4 s && allChk4 n (step4 s)

theorem allChk4_12 : allChk4 12 seed2 = true := by decide +kernel


def ratio4 : ℚ := ((state4 12).a - 1) / (state4 12).d

lemma state4_eq (n : ℕ) : state4 n = step4^[n] seed2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

lemma allChk4_spec : ∀ (N : ℕ) (s : St2), allChk4 N s = true → ∀ n < N, chk4 (step4^[n] s) = true
  | 0, _, _, n, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, s, h, n, hn => by
    simp only [allChk4, Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n => rw [Function.iterate_succ_apply]; exact allChk4_spec N (step4 s) h.2 n (by omega)

theorem chk4_state (n : ℕ) (hn : n < 12) : chk4 (state4 n) = true := by
  rw [state4_eq]; exact allChk4_spec 12 seed2 allChk4_12 n hn

theorem ratio4_exact : ratio4 =
    22921906664994790213414884493505 / 13706270917559698560395302587909 := by
  decide +kernel

theorem final_ratio4 : ((state4 12).a - 1) / (state4 12).d < 167236638 / 10 ^ 8 := by
  have h := ratio4_exact
  unfold ratio4 at h
  rw [h]; norm_num

end AK.Num
