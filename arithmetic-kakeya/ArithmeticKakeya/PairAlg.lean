import Mathlib

/-!
# The affine form of (I) (Part I §8): (E) after substituting (F)–(H)

Variables: `m₀, h, z, d_b, d_w, ρ, q, i_R, i_T`; parameters: the state `a, d, z₁, z₂, z_b` and the
outer and inner sample rules `(a_n, b_n, c_n)`, `(a_k, b_k, c_k)`.
-/

namespace AK

def ExF {K : Type*} [Field K] (a d z1 z2 zb an bn cn ak bk ck m0 h z db dw ρ q iR iT : K) : K :=
  let p := d / (a - 1); let v := 1 - p
  let xb := m0 - db; let xw := m0 - dw
  let u := 2 * h - xb - z; let m := 2 * m0 - ρ - z; let S := a * m - d * u; let σ := h - xw
  let Ts := S - m - 5 * q - iR
  let y0 := u + σ; let q0 := u - q + Ts
  let e0 := an * Ts - bn * y0 + cn * q0
  let T := p * u + σ - m0 + v * (q - Ts + e0) + iT
  let H := u - T; let M := S - T; let Bp := m - T + q
  let I0 := M + Bp - H
  (H - I0 + (ak * I0 - bk * H + ck * M)) - (z1 * M - z2 * H - zb * (M - Bp))

/-- `ExF` is linear in its nine variables. -/
lemma ExF_lin {K : Type*} [Field K] (a d z1 z2 zb an bn cn ak bk ck m0 h z db dw ρ q iR iT : K) :
    ExF a d z1 z2 zb an bn cn ak bk ck m0 h z db dw ρ q iR iT =
      ExF a d z1 z2 zb an bn cn ak bk ck 1 0 0 0 0 0 0 0 0 * m0 +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 1 0 0 0 0 0 0 0 * h +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 1 0 0 0 0 0 0 * z +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 1 0 0 0 0 0 * db +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 1 0 0 0 0 * dw +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 1 0 0 0 * ρ +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 1 0 0 * q +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 0 1 0 * iR +
      ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 0 0 1 * iT := by
  simp only [ExF]
  ring

end AK
