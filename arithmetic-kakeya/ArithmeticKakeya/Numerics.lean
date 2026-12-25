import Mathlib

/-!
# Part A numerics: Masumoto's ordinary recursion (MANUSCRIPT.md §§3–5, eqs. (7), (14)–(16)),
written from the text, with outward rounding at scale `10^30`.
-/

namespace AK.Num

/-- A row `(f, g, r, z)`. -/
structure Row where
  f : ℚ
  g : ℚ
  r : ℚ
  z : ℚ
deriving DecidableEq

/-- The state `(a, d, V₀, V₁, V₂)`. -/
structure St where
  a : ℚ
  d : ℚ
  V0 : Row
  V1 : Row
  V2 : Row

def S : ℤ := 10 ^ 30
def up (x : ℚ) : ℚ := ((⌊(S : ℚ) * x⌋ + 1 : ℤ) : ℚ) / S
def dn (x : ℚ) : ℚ := ((⌊(S : ℚ) * x⌋ : ℤ) : ℚ) / S

def k (V : Row) : ℚ := V.f - V.g - 1

/-- (14): `C(V; w, M')`, with `W = (w, M'_μ, M'_u, M'_μ', M'_m)`. -/
def Cop (V : Row) (a d : ℚ) (W : ℚ × ℚ × ℚ × ℚ × ℚ) : Row :=
  let w := W.1; let kv := k V
  { f := (w * (V.f * a) + kv * W.2.1) / (w + kv)
    g := (w * (V.f * d + V.g) + kv * W.2.2.1) / (w + kv)
    r := (w * V.r + kv * W.2.2.2.1) / (w + kv)
    z := (w * V.z + kv * W.2.2.2.2) / (w + kv) }

def A0 (V : Row) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  (V.f / (1 + V.f), 0, -(V.f - V.g) / (1 + V.f), 0, V.z / (1 + V.f))
def A1 (V : Row) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  (V.f / (1 + V.f), V.r / (1 + V.f), -(V.f - V.g) / (1 + V.f), 0, V.z / (1 + V.f))
/-- (15). -/
def Dop (k1 Ds E w0 j0 y0 r0 z0 : ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  ((k1 * w0 + j0 * Ds) / (k1 + j0), 0, (k1 * y0 + j0 * E) / (k1 + j0),
    (k1 * r0 + j0 * Ds) / (k1 + j0), k1 * z0 / (k1 + j0))
def Bop (V V1 : Row) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  Dop (k V1) V1.f V1.g 0 (V.f / (1 + V.f)) (-(V.f - V.g) / (1 + V.f)) (V.r / (1 + V.f))
    (V.z / (1 + V.f))

/-- Coefficients of `z̄ = zm m - zh h` and `ȳ = ym m - yh h` in (7). -/
def zm (s : St) : ℚ := (3 + 2 * s.V0.f + s.V0.g) / k s.V0
def zh (s : St) : ℚ := (3 + 2 * s.V0.g) / k s.V0
def ym (s : St) : ℚ := ((1 + s.V1.f + s.V1.z) + s.V1.f * zm s + 2 * s.V1.g) / k s.V1
def yh (s : St) : ℚ := (s.V1.f * zh s + 3 * s.V1.g + 2) / k s.V1

def rnd (V : Row) (rr : Bool) : Row :=
  { f := up V.f, g := dn V.g, r := if rr then up V.r else V.r, z := V.z }

/-- One ordinary round (16) with outward rounding. -/
def step (s : St) : St :=
  { a := up (1 + ym s), d := dn (1 + yh s),
    V0 := rnd (Cop s.V0 s.a s.d (A0 s.V0)) false,
    V1 := rnd (Cop s.V1 s.a s.d (A1 s.V2)) false,
    V2 := rnd (Cop s.V2 s.a s.d (Bop s.V2 s.V1)) true }

def init : St := ⟨5, 1, ⟨4, 1, 0, 0⟩, ⟨4, 1, 0, 0⟩, ⟨4, 1, 0, 0⟩⟩

def state : ℕ → St
  | 0 => init
  | n + 1 => step (state n)

theorem state53_a : (state 53).a * 10 ^ 30 = 23842152328323996830525575215325 := by decide +kernel
end AK.Num
