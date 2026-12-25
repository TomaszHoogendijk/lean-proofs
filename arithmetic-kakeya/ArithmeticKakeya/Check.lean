import ArithmeticKakeya.Numerics

/-!
# The per-round numerical conditions, checked exactly for the 53 rounds
-/

namespace AK.Num

/-- All conditions used by one round `s → step s`. -/
def chk (s : St) : Bool :=
  let t := step s
  let a := s.a; let d := s.d
  let B := s.V0.f; let C := s.V0.g; let Ds := s.V1.f; let E := s.V1.g
  let f2 := s.V2.f; let g2 := s.V2.g; let r2 := s.V2.r
  let k0 := B - C - 1; let k1 := Ds - E - 1; let k2 := f2 - g2 - 1
  let w0 := B / (1 + B); let w1 := f2 / (1 + f2)
  let wB := Ds * w1 / (k1 + w1)
  decide (0 < k0) && decide (0 < k1) && decide (0 < k2) && decide (0 ≤ C) && decide (0 ≤ E) &&
  decide (0 ≤ Ds) && decide (0 ≤ B) && decide (0 ≤ f2) &&
  decide ((k1 + 1) * k0 ≤ B * Ds) &&
  decide (t.d * (k1 * k0) ≤ k1 * k0 + (Ds * (3 + 2 * C) + (3 * E + 2) * k0)) &&
  decide ((1 + Ds + 2 * E) * k0 + Ds * (3 + 2 * B + C) ≤ (t.a - 1) * (k1 * k0)) &&
  -- row 0
  decide ((w0 * (B * a) + k0 * 0) / (w0 + k0) ≤ t.V0.f) &&
  decide (t.V0.g ≤ (w0 * (B * d + C) + k0 * (-(B - C) / (1 + B))) / (w0 + k0)) &&
  -- row 1
  decide ((w1 * (Ds * a) + k1 * (r2 / (1 + f2))) / (w1 + k1) ≤ t.V1.f) &&
  decide (t.V1.g ≤ (w1 * (Ds * d + E) + k1 * (-(f2 - g2) / (1 + f2))) / (w1 + k1)) &&
  -- row 2
  decide ((wB * (f2 * a) + k2 * 0) / (wB + k2) ≤ t.V2.f) &&
  decide (t.V2.g ≤ (wB * (f2 * d + g2) +
      k2 * ((k1 * (-(f2 - g2) / (1 + f2)) + w1 * E) / (k1 + w1))) / (wB + k2)) &&
  decide ((wB * r2 + k2 * ((k1 * (r2 / (1 + f2)) + w1 * Ds) / (k1 + w1))) / (wB + k2) ≤ t.V2.r)

def allChk : ℕ → St → Bool
  | 0, _ => true
  | n + 1, s => chk s && allChk n (step s)

theorem allChk_53 : allChk 53 init = true := by decide +kernel

theorem final_ratio : ((state 53).a - 1) / (state 53).d < 16724426310857480 / 10 ^ 16 := by
  decide +kernel

lemma state_eq (n : ℕ) : state n = step^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

lemma allChk_spec : ∀ (N : ℕ) (s : St), allChk N s = true → ∀ n < N, chk (step^[n] s) = true
  | 0, _, _, n, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, s, h, n, hn => by
    simp only [allChk, Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n => rw [Function.iterate_succ_apply]; exact allChk_spec N (step s) h.2 n (by omega)

theorem chk_state (n : ℕ) (hn : n < 53) : chk (state n) = true := by
  rw [state_eq]; exact allChk_spec 53 init allChk_53 n hn

end AK.Num
