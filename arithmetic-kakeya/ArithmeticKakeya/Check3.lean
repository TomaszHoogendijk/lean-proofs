import ArithmeticKakeya.Check
import ArithmeticKakeya.PairAlg
import ArithmeticKakeya.Check2

/-!
# Phase-3 numerics (Part I §§5–8 with the homogeneous rules (16, 6)), checked exactly

The state is `(a, d, z₁, z₂, z_b, V₁, V₂)`; the coefficients of `z` come from the linear form
`ExF` of the two-copy step, solved for `z`.
-/

namespace AK.Num


/-- Rule (15) constants in `ℚ`. -/
def homKq (a d : ℚ) (n : ℕ) : ℚ := (n : ℚ) - 2 + (a - 1) / (a - 1 - d)
def homLq (a d : ℚ) (n : ℕ) : ℚ := (n : ℚ) * (n - 1) / 2 + n * (a - 1) / (a - 1 - d)

/-- `ExF` at the state, with the homogeneous rules (16 samples outer, 6 for the pair). -/
def EFq3 (s : St2) (m0 h z db dw ρ q iR iT : ℚ) : ℚ :=
  AK.ExF s.a s.d s.z1 s.z2 s.zb (homKq s.a s.d 16 / homLq s.a s.d 16) (1 / homLq s.a s.d 16)
    (1 / homLq s.a s.d 16) (homKq s.a s.d 6 / homLq s.a s.d 6) (1 / homLq s.a s.d 6)
    (1 / homLq s.a s.d 6) m0 h z db dw ρ q iR iT

def dA0 (s : St2) : ℚ := EFq3 s 1 0 0 0 0 0 0 0 0
def dAh (s : St2) : ℚ := EFq3 s 0 1 0 0 0 0 0 0 0
def dAz (s : St2) : ℚ := EFq3 s 0 0 1 0 0 0 0 0 0
def dAb (s : St2) : ℚ := EFq3 s 0 0 0 1 0 0 0 0 0
def dAw (s : St2) : ℚ := EFq3 s 0 0 0 0 1 0 0 0 0
def dAr (s : St2) : ℚ := EFq3 s 0 0 0 0 0 1 0 0 0
def dAq (s : St2) : ℚ := EFq3 s 0 0 0 0 0 0 1 0 0
def dAR (s : St2) : ℚ := EFq3 s 0 0 0 0 0 0 0 1 0
def dAT (s : St2) : ℚ := EFq3 s 0 0 0 0 0 0 0 0 1

def Y1 (s : St2) : ℚ := -dA0 s / dAz s
def Y2 (s : St2) : ℚ := dAh s / dAz s
def tau3 (s : St2) : ℚ := dAr s / dAz s

/-- One phase-3 step with outward rounding. -/
def step3 (s : St2) : St2 :=
  let Ds := s.V1.f; let E := s.V1.g; let k1 := Ds - E - 1
  { a := up (1 + (1 + Ds + 2 * E + Ds * Y1 s) / k1)
    d := dn (1 + (Ds * Y2 s + 3 * E + 2) / k1)
    z1 := up (Y1 s), z2 := dn (Y2 s), zb := dn (dAb s / dAz s)
    V1 := rnd (Cop s.V1 s.a s.d (A1 s.V2)) false
    V2 := rnd (Cop s.V2 s.a s.d (Bop s.V2 s.V1)) true }

def chk3 (s : St2) : Bool :=
  let t := step3 s
  let a := s.a; let d := s.d
  let Ds := s.V1.f; let E := s.V1.g
  let f2 := s.V2.f; let g2 := s.V2.g; let r2 := s.V2.r
  let k1 := Ds - E - 1; let k2 := f2 - g2 - 1
  let w1 := f2 / (1 + f2)
  let wB := Ds * w1 / (k1 + w1)
  decide (0 ≤ d) && decide (0 ≤ a - 1 - d) && decide (0 < a - 1) && decide (0 ≤ s.zb) &&
  decide (0 < dAz s) && decide (0 ≤ dAb s) && decide (0 ≤ dAw s) && decide (0 ≤ dAq s) &&
  decide (0 ≤ dAR s) && decide (0 ≤ dAT s) &&
  decide (d < a - 1) && decide (a - 1 ≤ 2 * d) &&
  decide (homKq a d 6 / homLq a d 6 ≤ 1) &&
  decide (homKq a d 6 / homLq a d 6 + 1 / homLq a d 6 ≤ 1) &&
  decide (0 ≤ E) && decide (0 < k1) && decide (0 ≤ Ds) && decide (0 < k2) && decide (0 ≤ f2) &&
  decide (1 + Ds + 2 * E + Ds * Y1 s ≤ (t.a - 1) * k1) &&
  decide (t.d * k1 ≤ k1 + (Ds * Y2 s + 3 * E + 2)) &&
  decide (Ds - E ≤ Ds * tau3 s) && decide (6 * k1 + 1 ≤ Ds * tau3 s) &&
  decide (-dA0 s ≤ t.z1 * dAz s) && decide (t.z2 * dAz s ≤ dAh s) &&
  decide (t.zb * dAz s ≤ dAb s) &&
  -- row 1
  decide ((w1 * (Ds * a) + k1 * (r2 / (1 + f2))) / (w1 + k1) ≤ t.V1.f) &&
  decide (t.V1.g ≤ (w1 * (Ds * d + E) + k1 * (-(f2 - g2) / (1 + f2))) / (w1 + k1)) &&
  -- row 2
  decide ((wB * (f2 * a) + k2 * 0) / (wB + k2) ≤ t.V2.f) &&
  decide (t.V2.g ≤ (wB * (f2 * d + g2) +
      k2 * ((k1 * (-(f2 - g2) / (1 + f2)) + w1 * E) / (k1 + w1))) / (wB + k2)) &&
  decide ((wB * r2 + k2 * ((k1 * (r2 / (1 + f2)) + w1 * Ds) / (k1 + w1))) / (wB + k2) ≤ t.V2.r)

def state3 : ℕ → St2
  | 0 => seed2
  | n + 1 => step3 (state3 n)

def allChk3 : ℕ → St2 → Bool
  | 0, _ => true
  | n + 1, s => chk3 s && allChk3 n (step3 s)

theorem allChk3_12 : allChk3 12 seed2 = true := by decide +kernel

theorem final_ratio3 : ((state3 12).a - 1) / (state3 12).d < 1672366707 / 10 ^ 9 := by
  decide +kernel

theorem final_ratio3_exact : ((state3 12).a - 1) / (state3 12).d =
    192621364456481817136431748101 / 115178904039022173459960220292 := by
  decide +kernel

lemma state3_eq (n : ℕ) : state3 n = step3^[n] seed2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

lemma allChk3_spec : ∀ (N : ℕ) (s : St2), allChk3 N s = true → ∀ n < N, chk3 (step3^[n] s) = true
  | 0, _, _, n, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, s, h, n, hn => by
    simp only [allChk3, Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n => rw [Function.iterate_succ_apply]; exact allChk3_spec N (step3 s) h.2 n (by omega)

theorem chk3_state (n : ℕ) (hn : n < 12) : chk3 (state3 n) = true := by
  rw [state3_eq]; exact allChk3_spec 12 seed2 allChk3_12 n hn

end AK.Num
