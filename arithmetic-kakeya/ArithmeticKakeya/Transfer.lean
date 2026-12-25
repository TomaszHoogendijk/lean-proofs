import ArithmeticKakeya.Glue
import ArithmeticKakeya.CornerFacts

/-!
# The transfer to the outer side (Masumoto, MANUSCRIPT.md §4, (10)–(11))
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section transfer
variable {γ ω : Type*} [DecidableEq ω] (ν : FinDist γ) (W : γ → ω) (X Y No : γ → ℝ)

/-- (11): with `U = Y + N_o`, `H(X + sY | U) ≤ J - H₀ + u - Δ` and the new inner points
`-X + s N_o` have the same conditional entropy. -/
theorem transfer {φo : ℝ × ω → ℝ} (hφo : ∀ x ∈ ν.s, X x = φo (Y x, W x))
    (hM : ν.Hc No (fun x => (W x, Y x)) = ν.Hc No (fun x => (W x, X x)))
    {m J : ℝ} (s : ℚ) (hs0 : s ≠ 0) (hcap : ν.Hc (Pt X Y s) W ≤ m)
    (hJ : ν.Ic X (fun x => No x - X x / (s : ℝ)) W ≤ J) :
    ν.Hc (Pt (fun x => -X x) No s) (fun x => (W x, Y x + No x)) ≤
      J - (ν.Hc Y W - m) + ν.Hc No W - ν.Ic No (fun x => Y x + No x) W := by
  set U := fun x => Y x + No x with hU
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  -- H(U, N_o) = H(Y, N_o)
  have e1 : ν.Hc (fun x => (U x, No x)) W = ν.Hc (fun x => (Y x, No x)) W :=
    ν.Hc_congr_of_det W (fun p => (p.1.1 + p.1.2, p.1.2)) (fun p => (p.1.1 - p.1.2, p.1.2))
      (fun _ _ => rfl) (fun x _ => by simp [hU])
  have e2 := ν.Hc_chain Y No W
  have e3 := ν.Hc_chain U No W
  -- Δ = H(N_o) - H(N_o | U)
  have eΔ : ν.Ic No U W = ν.Hc No W - ν.Hc No (fun x => (W x, U x)) := ν.Ic_eq No U W
  have e3' : ν.Hc (fun x => (U x, No x)) W = ν.Hc U W + ν.Hc No (fun x => (W x, U x)) := e3
  -- H(X + sY | U) via the pair (X + sY, N_o - X/s)
  have e4 := ν.Hc_cond_pair (Pt X Y s) W U
  have e5 : ν.Hc (fun x => (U x, Pt X Y s x)) W ≤
      ν.Hc (fun x => (Pt X Y s x, No x - X x / (s : ℝ))) W :=
    ν.Hc_le_of_det W (fun p => (p.1.1 / (s : ℝ) + p.1.2, p.1.1)) (fun x _ => by
      simp only [hU, Pt, Prod.mk.injEq, and_true]; field_simp; ring)
  have e6 := ν.Hc_pair_le (Pt X Y s) (fun x => No x - X x / (s : ℝ)) W
  have e7 : ν.Ic X (fun x => No x - X x / (s : ℝ)) W =
      ν.Hc (fun x => No x - X x / (s : ℝ)) W -
        ν.Hc (fun x => No x - X x / (s : ℝ)) (fun x => (W x, X x)) := by
    rw [Ic_comm, Ic_eq]
  have e8 : ν.Hc (fun x => No x - X x / (s : ℝ)) (fun x => (W x, X x)) =
      ν.Hc No (fun x => (W x, X x)) :=
    ν.Hc_congr_of_det _ (fun p => p.1 - p.2.2 / (s : ℝ)) (fun p => p.1 + p.2.2 / (s : ℝ))
      (fun _ _ => rfl) (fun _ _ => by ring)
  -- chain for (Y, N_o) uses H(N_o | W, Y) = H(N_o | W, X)
  have e2' : ν.Hc (fun x => (Y x, No x)) W = ν.Hc Y W + ν.Hc No (fun x => (W x, Y x)) := e2
  -- the new inner points
  have e9 : ν.Hc (Pt (fun x => -X x) No s) (fun x => (W x, U x)) =
      ν.Hc (Pt X Y s) (fun x => (W x, U x)) :=
    ν.Hc_congr_of_det _ (fun p => (s : ℝ) * p.2.2 - p.1) (fun p => (s : ℝ) * p.2.2 - p.1)
      (fun x _ => by simp only [Pt, hU]; ring) (fun x _ => by simp only [Pt, hU]; ring)
  rw [e9]
  linarith

end transfer
end AK
