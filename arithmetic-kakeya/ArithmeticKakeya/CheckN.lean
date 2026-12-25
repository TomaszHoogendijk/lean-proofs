import ArithmeticKakeya.NRule
import ArithmeticKakeya.Numerics

/-!
# Part II §5: the two nested calculations, checked exactly

`n = 16` with sample counts `35, 64, …, 268` and `n = 6` with `15, 25, 34, 40, 44`, both from
Part A's state 44 (row 0). The constants `K*`, `L*` are those of the table in Part II §5.
-/

namespace AK

def N16 : List ℕ := [35, 64, 92, 118, 141, 163, 183, 200, 216, 230, 241, 251, 258, 264, 268]
def N6 : List ℕ := [15, 25, 34, 40, 44]

def d16 : NData :=
  { f := (Num.state 44).V0.f, g := (Num.state 44).V0.g, m := 15,
    N := fun k => N16.getD (k - 1) 0,
    Ks := 16479106535526439619521718383997 / 10 ^ 30,
    Ls := 159495632211098554202618600291749 / 10 ^ 30 }

def d6 : NData :=
  { f := (Num.state 44).V0.f, g := (Num.state 44).V0.g, m := 5,
    N := fun k => N6.getD (k - 1) 0,
    Ks := 6461196433484479883984100698885 / 10 ^ 30,
    Ls := 29503512834469135860708521657871 / 10 ^ 30 }

theorem d16_ok : d16.ok := by decide +kernel
theorem d6_ok : d6.ok := by decide +kernel

end AK
