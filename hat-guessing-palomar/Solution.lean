module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Lattice.Nat
public import HatGuessing.Lower
public import HatGuessing.Upper

/-!
# The proper hat guessing number of $K_n - e$ is $2n - 2$

Solution module for `Challenge.lean`. The definitions and the theorem statement are identical to
the Challenge. The value of `properHatGuessingNumber_completeGraphMinusEdge.answer` is
`fun n => 2 * n - 2`, and the proof combines `HatMatching.lower` (a winning strategy with
$2n - 2$ colours) and `HatMatching.upper` (no winning strategy with more colours).
-/

@[expose] public section

namespace Arxiv.ProperHatGuessing

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- The complete graph on `n` vertices minus the edge between vertices $0$ and $1$. Two distinct
vertices are adjacent unless their labels add up to $1$. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a.val + b.val ≠ 1

/-- The unknown value. The paper shows that it is $2n - 3$ or $2n - 2$. -/
def properHatGuessingNumber_completeGraphMinusEdge.answer : ℕ → ℕ := fun n => 2 * n - 2

/-- **Problem 7.4.** What is the proper hat guessing number of $K_n - e$, the complete graph minus
an edge? The paper shows that it is either $2n - 3$ or $2n - 2$. -/
theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) =
      properHatGuessingNumber_completeGraphMinusEdge.answer n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have adj : ∀ u v, (completeGraphMinusEdge (k+2)).Adj u v ↔
      u ≠ v ∧ u.val + v.val ≠ 1 := by
    intro u v
    rw [completeGraphMinusEdge, SimpleGraph.fromRel_adj]
    simp only [Nat.add_comm v.val u.val, or_self]
  let W : Set ℕ := {q | ∃ s : Strategy (completeGraphMinusEdge (k+2)) q, s.IsWinning}
  have greatest : IsGreatest W (2*k + 2) := by
    constructor
    · exact HatMatching.lower adj (by omega)
    · rintro q ⟨s, win⟩
      exact HatMatching.upper adj s win
  have bounded : BddAbove W := ⟨_, greatest.2⟩
  change sSup W = 2 * (k+2) - 2
  rw [show 2 * (k+2) - 2 = 2*k + 2 by omega]
  exact le_antisymm (csSup_le ⟨_, greatest.1⟩ greatest.2) (le_csSup bounded greatest.1)

end Arxiv.ProperHatGuessing

#print axioms Arxiv.ProperHatGuessing.properHatGuessingNumber_completeGraphMinusEdge
