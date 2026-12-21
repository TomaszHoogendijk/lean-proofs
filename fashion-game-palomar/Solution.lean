module

public import Fashion

@[expose] public section

open Fashion

namespace FashionRegistry

/-- The optimal worst defect and the corresponding max-min utility for three actions. -/
theorem three_actions {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    Optimal m s 3 (threeDefect m s) ∧
    MaxMin m s 3 (utilityValue m s (threeDefect m s)) := by
  exact Fashion.three_actions hm hs

/-- The exact feasibility test for positive savings when two parts short of a full block. -/
theorem saving_iff {m s k r δ d : ℕ} (hk : 3 ≤ k) (hm : m+2 = k*(r+1))
    (hs : 0 < s) (hr : 0 < r) (hδ : 0 < δ) (hd : d+δ = r*s) :
    Feasible m s k d ↔ Accept k r s δ := by
  exact Fashion.saving_iff hk hm hs hr hδ hd

end FashionRegistry
