import ArithmeticKakeya.Heights
import Mathlib

/-!
# Heights and linear identities used in the corner (Masumoto, MANUSCRIPT.md §2, (5))
-/

namespace AK

lemma ht_frac (x : ℚ) (N M : ℤ) (hM : M ≠ 0) (hx : x = N / M) (B : ℕ)
    (hN : |N| ≤ (B : ℤ)) (hMB : |M| ≤ (B : ℤ)) : ht x ≤ B := by
  rcases lt_or_gt_of_ne hM with h | h
  · refine ht_le_of_eq x (-N) (-M) (by omega) (by rw [hx]; push_cast; rw [neg_div_neg_eq]) B
      (by rw [Int.natAbs_neg]; have := abs_le.1 hN; omega)
      (by rw [Int.natAbs_neg]; have := abs_le.1 hMB; omega)
  · exact ht_le_of_eq x N M h hx B (by have := abs_le.1 hN; omega)
      (by have := abs_le.1 hMB; omega)

lemma abs_num_le (x : ℚ) : |x.num| ≤ (ht x : ℤ) := by
  have := num_natAbs_le x
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

lemma den_le (x : ℚ) : (x.den : ℤ) ≤ (ht x : ℤ) := by exact_mod_cast den_le_ht x

lemma abs_den_le (x : ℚ) : |(x.den : ℤ)| ≤ (ht x : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact den_le x

lemma ht_add_le {x y : ℚ} {X Y : ℕ} (hx : ht x ≤ X) (hy : ht y ≤ Y) : ht (x + y) ≤ 2 * X * Y := by
  have := ht_add x y
  calc ht (x + y) ≤ 2 * (ht x * ht y) := this
    _ ≤ 2 * (X * Y) := by gcongr
    _ = 2 * X * Y := by ring

/-- `r = c + (c - w) s` has height at most `3 C P²`. -/
lemma ht_rstar {c w s : ℚ} {C P : ℕ} (hc : ht c ≤ C) (hw : ht w ≤ P) (hs : ht s ≤ P) :
    ht (c + (c - w) * s) ≤ 3 * C * P ^ 2 := by
  have e : c + (c - w) * s = ((c.num * (s.den + s.num) * w.den - w.num * s.num * c.den : ℤ) : ℚ) /
      ((c.den * w.den * s.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den c, ← Rat.num_div_den w, ← Rat.num_div_den s]
    have := c.den_pos; have := w.den_pos; have := s.den_pos
    push_cast
    field_simp
    ring
  have hC := abs_num_le c; have hC' := abs_den_le c
  have hW := abs_num_le w; have hW' := abs_den_le w
  have hS := abs_num_le s; have hS' := abs_den_le s
  have hc1 : (ht c : ℤ) ≤ C := by exact_mod_cast hc
  have hw1 : (ht w : ℤ) ≤ P := by exact_mod_cast hw
  have hs1 : (ht s : ℤ) ≤ P := by exact_mod_cast hs
  refine ht_frac _ _ _ (by have := c.den_pos; have := w.den_pos; have := s.den_pos; positivity) e _
    ?_ ?_
  · push_cast
    calc |c.num * (s.den + s.num) * w.den - w.num * s.num * c.den|
        ≤ |c.num| * (|(s.den : ℤ)| + |s.num|) * |(w.den : ℤ)| + |w.num| * |s.num| * |(c.den : ℤ)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          gcongr
          exact abs_add_le _ _
      _ ≤ C * (P + P) * P + P * P * C := by gcongr <;> omega
      _ = 3 * C * P ^ 2 := by ring
  · push_cast
    rw [abs_mul, abs_mul]
    have : |(c.den : ℤ)| * |(w.den : ℤ)| * |(s.den : ℤ)| ≤ C * P * P := by gcongr <;> omega
    nlinarith [abs_nonneg (c.den : ℤ), show (0 : ℤ) ≤ C from by positivity,
      show (0 : ℤ) ≤ P from by positivity]

/-- `λ = l (1 + 1/s)` has height at most `2 L P`. -/
lemma ht_lam {l s : ℚ} {L P : ℕ} (hl : ht l ≤ L) (hs : ht s ≤ P) (hs0 : s ≠ 0) :
    ht (l * (1 + 1 / s)) ≤ 2 * L * P := by
  have hn : s.num ≠ 0 := Rat.num_ne_zero.2 hs0
  have e : l * (1 + 1 / s) = ((l.num * (s.num + s.den) : ℤ) : ℚ) / ((l.den * s.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den l, ← Rat.num_div_den s]
    have := l.den_pos; have := s.den_pos
    have : (s.num : ℚ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  have hL := abs_num_le l; have hL' := abs_den_le l
  have hS := abs_num_le s; have hS' := abs_den_le s
  have hl1 : (ht l : ℤ) ≤ L := by exact_mod_cast hl
  have hs1 : (ht s : ℤ) ≤ P := by exact_mod_cast hs
  refine ht_frac _ _ _ (mul_ne_zero (by have := l.den_pos; omega) hn) e _ ?_ ?_
  · rw [abs_mul]
    calc |l.num| * |s.num + s.den| ≤ L * (P + P) := by
          gcongr
          · omega
          · exact (abs_add_le _ _).trans (by omega)
      _ = 2 * L * P := by push_cast; ring
  · rw [abs_mul]
    calc |(l.den : ℤ)| * |s.num| ≤ L * P := by gcongr <;> omega
      _ ≤ 2 * L * P := by push_cast; nlinarith [show (0 : ℤ) ≤ L * P from by positivity]

lemma ht_tsol_aux (a1 a2 a3 a4 q1 q2 q3 q4 : ℤ) (h1 : 0 < q1) (h2 : 0 < q2) (h3 : 0 < q3)
    (h4 : 0 < q4) (P Λ : ℕ) (b1 : |a1| ≤ P) (b2 : |a2| ≤ P) (b3 : |a3| ≤ P) (b4 : |a4| ≤ Λ)
    (c1 : q1 ≤ P) (c2 : q2 ≤ P) (c3 : q3 ≤ P) (c4 : q4 ≤ Λ)
    (hden : (a2 : ℚ) / q2 - a3 / q3 - a4 / q4 ≠ 0) :
    ht (((a1 : ℚ) / q1 * ((a2 : ℚ) / q2 - a3 / q3) - (a4 : ℚ) / q4 * (a3 / q3)) /
      ((a2 : ℚ) / q2 - a3 / q3 - a4 / q4)) ≤ 3 * P ^ 3 * Λ := by
  have hq1 : (q1 : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have hq2 : (q2 : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
  have hq3 : (q3 : ℚ) ≠ 0 := by exact_mod_cast h3.ne'
  have hq4 : (q4 : ℚ) ≠ 0 := by exact_mod_cast h4.ne'
  have hM : q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3) ≠ 0 := by
    intro h
    apply hden
    have h' : ((q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3) : ℤ) : ℚ) = 0 := by
      exact_mod_cast h
    push_cast at h'
    have h'' := (mul_eq_zero.1 h').resolve_left hq1
    field_simp
    linarith
  refine ht_frac _ (a1 * (a2 * q3 - a3 * q2) * q4 - a4 * a3 * q1 * q2)
    (q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3)) hM ?_ _ ?_ ?_
  · have hM' : ((q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3) : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hM
    rw [div_eq_div_iff hden hM']
    push_cast
    field_simp
  · have hP : (0 : ℤ) ≤ P := by positivity
    have hL : (0 : ℤ) ≤ Λ := by positivity
    calc |a1 * (a2 * q3 - a3 * q2) * q4 - a4 * a3 * q1 * q2|
        ≤ |a1| * (|a2| * |q3| + |a3| * |q2|) * |q4| + |a4| * |a3| * |q1| * |q2| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ P * (P * P + P * P) * Λ + Λ * P * P * P := by
          rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3, abs_of_pos h4]
          gcongr
      _ = ((3 * P ^ 3 * Λ : ℕ) : ℤ) := by push_cast; ring
  · have hP : (0 : ℤ) ≤ P := by positivity
    have hL : (0 : ℤ) ≤ Λ := by positivity
    calc |q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3)|
        ≤ |q1| * (|a2| * |q3| * |q4| + |a3| * |q2| * |q4| + |a4| * |q2| * |q3|) := by
          rw [abs_mul]
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          · refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
          · rw [abs_mul, abs_mul]
      _ ≤ P * (P * P * Λ + P * P * Λ + Λ * P * P) := by
          rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3, abs_of_pos h4]
          gcongr
      _ = ((3 * P ^ 3 * Λ : ℕ) : ℤ) := by push_cast; ring

/-- `t = (w (g - b) - λ b) / (g - b - λ)` has height at most `3 P³ Λ`. -/
lemma ht_tsol {w g b lam : ℚ} {P Λ : ℕ} (hw : ht w ≤ P) (hg : ht g ≤ P) (hb : ht b ≤ P)
    (hl : ht lam ≤ Λ) (hden : g - b - lam ≠ 0) :
    ht ((w * (g - b) - lam * b) / (g - b - lam)) ≤ 3 * P ^ 3 * Λ := by
  have e1 := Rat.num_div_den w; have e2 := Rat.num_div_den g
  have e3 := Rat.num_div_den b; have e4 := Rat.num_div_den lam
  have f1 := abs_num_le w; have f2 := abs_num_le g; have f3 := abs_num_le b
  have f4 := abs_num_le lam
  have g1 := den_le w; have g2 := den_le g; have g3 := den_le b; have g4 := den_le lam
  have hw' : (ht w : ℤ) ≤ P := by exact_mod_cast hw
  have hg' : (ht g : ℤ) ≤ P := by exact_mod_cast hg
  have hb' : (ht b : ℤ) ≤ P := by exact_mod_cast hb
  have hl' : (ht lam : ℤ) ≤ Λ := by exact_mod_cast hl
  have := ht_tsol_aux w.num g.num b.num lam.num w.den g.den b.den lam.den
    (by exact_mod_cast w.den_pos) (by exact_mod_cast g.den_pos) (by exact_mod_cast b.den_pos)
    (by exact_mod_cast lam.den_pos) P Λ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by push_cast; rw [e2, e3, e4]; exact hden)
  push_cast at this
  rwa [e1, e2, e3, e4] at this

end AK

namespace AK

lemma ht_lA {t κ : ℚ} {K : ℕ} (ht0 : t ≠ 0) (hκ0 : κ ≠ 0) (htK : ht t ≤ K) (hκK : ht κ ≤ K) :
    ht ((t - 1) / (κ * t)) ≤ 2 * K ^ 2 := by
  have hn : t.num ≠ 0 := Rat.num_ne_zero.2 ht0
  have hk : κ.num ≠ 0 := Rat.num_ne_zero.2 hκ0
  have e : (t - 1) / (κ * t) = ((κ.den * (t.num - t.den) : ℤ) : ℚ) / ((κ.num * t.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den t, ← Rat.num_div_den κ]
    have := t.den_pos; have := κ.den_pos
    have : (t.num : ℚ) ≠ 0 := by exact_mod_cast hn
    have : (κ.num : ℚ) ≠ 0 := by exact_mod_cast hk
    push_cast
    field_simp
  have hT := abs_num_le t; have hT' := abs_den_le t
  have hK := abs_num_le κ; have hK' := abs_den_le κ
  have h1 : (ht t : ℤ) ≤ K := by exact_mod_cast htK
  have h2 : (ht κ : ℤ) ≤ K := by exact_mod_cast hκK
  have hK0 : (0 : ℤ) ≤ K := by positivity
  refine ht_frac _ _ _ (mul_ne_zero hk hn) e _ ?_ ?_
  · rw [abs_mul]
    calc |(κ.den : ℤ)| * |t.num - t.den| ≤ K * (K + K) := by
          gcongr
          · omega
          · exact (abs_sub _ _).trans (by omega)
      _ = ((2 * K ^ 2 : ℕ) : ℤ) := by push_cast; ring
  · rw [abs_mul]
    calc |κ.num| * |t.num| ≤ K * K := by gcongr <;> omega
      _ ≤ ((2 * K ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith

lemma ht_lD {t κ : ℚ} {K : ℕ} (htK : ht t ≤ K) (hκK : ht κ ≤ K) :
    ht (-t / κ) ≤ 2 * K ^ 2 := by
  have := ht_div (-t) κ
  rw [ht_neg] at this
  calc ht (-t / κ) ≤ ht t * ht κ := this
    _ ≤ K * K := by gcongr
    _ ≤ 2 * K ^ 2 := by nlinarith

end AK
