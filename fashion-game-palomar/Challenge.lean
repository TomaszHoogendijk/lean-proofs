module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Fashion
open Finset
variable {m s k r δ d c : ℕ}

abbrev Matrix (m k : ℕ) := Fin m → Fin k → ℕ

abbrev Profile (m s k : ℕ) := Fin m × Fin s → Fin k
def counts (p : Profile m s k) : Matrix m k :=
  fun j i => ∑ y : Fin s, if p (j,y) = i then 1 else 0
/-- Count neighbors with the same action, grouped by the other part. -/
def defect (p : Profile m s k) (v : Fin m × Fin s) :=
  ∑ j ∈ univ.erase v.1, counts p j (p v)
def Feasible (m s k d : ℕ) := ∃ p : Profile m s k, ∀ v, defect p v ≤ d

def Accept (k r s δ : ℕ) : Prop :=
  let c := (δ+r-1)/r
  k*δ+(k-2)*c < s ∨ (k*δ+(k-2)*c = s ∧ c ∣ δ)

def Optimal (m s k d : ℕ) := Feasible m s k d ∧ ∀ t, Feasible m s k t → d ≤ t

instance decAccept (k r s : ℕ) : DecidablePred (Accept k r s) :=
  fun _ => by unfold Accept; dsimp only; infer_instance

/-- Zero is the unconditional baseline of findGreatest. -/
def saving (k r s : ℕ) := Nat.findGreatest (Accept k r s) (r*s)

/-- Goto–Sano's liked neighbors for a rebel. -/
def likes (p : Profile m s k) (v : Fin m × Fin s) :=
  ∑ j ∈ univ.erase v.1, ∑ y : Fin s, if p (j,y) = p v then 0 else 1

def payoff (p : Profile m s k) (v : Fin m × Fin s) : ℤ :=
  (likes p v : ℤ) - (defect p v : ℤ)

def utilityValue (m s d : ℕ) : ℤ := (((m-1)*s : ℕ) : ℤ) - 2*(d : ℤ)

/-- A profile guarantees u for everyone, and every profile gives someone at most u. -/
def MaxMin (m s k : ℕ) (u : ℤ) : Prop :=
  (∃ p : Profile m s k, ∀ v, u ≤ payoff p v) ∧ (∀ p : Profile m s k, ∃ v, payoff p v ≤ u)

def threeDefect (m s : ℕ) : ℕ :=
  if m ≤ 3 then 0
  else if m % 3 = 0 then (m/3-1)*s
  else if m % 3 = 1 then m/3*s - saving 3 (m/3) s
  else m/3*s

end Fashion

open Fashion

namespace FashionRegistry

/-- The optimal worst defect and the corresponding max-min utility for three actions. -/
theorem three_actions {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    Optimal m s 3 (threeDefect m s) ∧
    MaxMin m s 3 (utilityValue m s (threeDefect m s)) := by
  sorry

/-- The exact feasibility test for positive savings when two parts short of a full block. -/
theorem saving_iff {m s k r δ d : ℕ} (hk : 3 ≤ k) (hm : m+2 = k*(r+1))
    (hs : 0 < s) (hr : 0 < r) (hδ : 0 < δ) (hd : d+δ = r*s) :
    Feasible m s k d ↔ Accept k r s δ := by
  sorry

end FashionRegistry
