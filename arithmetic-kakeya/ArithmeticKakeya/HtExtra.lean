import ArithmeticKakeya.CornerAlg

/-!
# The solved time `t = (w(g-b) - λb)/(g-b-λ)` with separate height bounds
-/

namespace AK

lemma ht_tsol4_aux (a1 a2 a3 a4 q1 q2 q3 q4 : ℤ) (h1 : 0 < q1) (h2 : 0 < q2) (h3 : 0 < q3)
    (h4 : 0 < q4) (P1 P2 P3 P4 : ℕ) (b1 : |a1| ≤ P1) (b2 : |a2| ≤ P2) (b3 : |a3| ≤ P3)
    (b4 : |a4| ≤ P4) (c1 : q1 ≤ P1) (c2 : q2 ≤ P2) (c3 : q3 ≤ P3) (c4 : q4 ≤ P4)
    (hden : (a2 : ℚ) / q2 - a3 / q3 - a4 / q4 ≠ 0) :
    ht (((a1 : ℚ) / q1 * ((a2 : ℚ) / q2 - a3 / q3) - (a4 : ℚ) / q4 * (a3 / q3)) /
      ((a2 : ℚ) / q2 - a3 / q3 - a4 / q4)) ≤ 3 * P1 * P2 * P3 * P4 := by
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
  have z1 : (0 : ℤ) ≤ P1 := by positivity
  have z2 : (0 : ℤ) ≤ P2 := by positivity
  have z3 : (0 : ℤ) ≤ P3 := by positivity
  have z4 : (0 : ℤ) ≤ P4 := by positivity
  refine ht_frac _ (a1 * (a2 * q3 - a3 * q2) * q4 - a4 * a3 * q1 * q2)
    (q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3)) hM ?_ _ ?_ ?_
  · have hM' : ((q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3) : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hM
    rw [div_eq_div_iff hden hM']
    push_cast
    field_simp
  · calc |a1 * (a2 * q3 - a3 * q2) * q4 - a4 * a3 * q1 * q2|
        ≤ |a1| * (|a2| * |q3| + |a3| * |q2|) * |q4| + |a4| * |a3| * |q1| * |q2| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ P1 * (P2 * P3 + P3 * P2) * P4 + P4 * P3 * P1 * P2 := by
          rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3, abs_of_pos h4]
          gcongr
      _ = ((3 * P1 * P2 * P3 * P4 : ℕ) : ℤ) := by push_cast; ring
  · calc |q1 * (a2 * q3 * q4 - a3 * q2 * q4 - a4 * q2 * q3)|
        ≤ |q1| * (|a2| * |q3| * |q4| + |a3| * |q2| * |q4| + |a4| * |q2| * |q3|) := by
          rw [abs_mul]
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          · refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
          · rw [abs_mul, abs_mul]
      _ ≤ P1 * (P2 * P3 * P4 + P3 * P2 * P4 + P4 * P2 * P3) := by
          rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3, abs_of_pos h4]
          gcongr
      _ = ((3 * P1 * P2 * P3 * P4 : ℕ) : ℤ) := by push_cast; ring

/-- `ht t ≤ 3 ht(w) ht(g) ht(b) ht(λ)`. -/
lemma ht_tsol4 {w g b lam : ℚ} {P1 P2 P3 P4 : ℕ} (hw : ht w ≤ P1) (hg : ht g ≤ P2)
    (hb : ht b ≤ P3) (hl : ht lam ≤ P4) (hden : g - b - lam ≠ 0) :
    ht ((w * (g - b) - lam * b) / (g - b - lam)) ≤ 3 * P1 * P2 * P3 * P4 := by
  have e1 := Rat.num_div_den w; have e2 := Rat.num_div_den g
  have e3 := Rat.num_div_den b; have e4 := Rat.num_div_den lam
  have f1 := abs_num_le w; have f2 := abs_num_le g; have f3 := abs_num_le b
  have f4 := abs_num_le lam
  have g1 := den_le w; have g2 := den_le g; have g3 := den_le b; have g4 := den_le lam
  have hw' : (ht w : ℤ) ≤ P1 := by exact_mod_cast hw
  have hg' : (ht g : ℤ) ≤ P2 := by exact_mod_cast hg
  have hb' : (ht b : ℤ) ≤ P3 := by exact_mod_cast hb
  have hl' : (ht lam : ℤ) ≤ P4 := by exact_mod_cast hl
  have := ht_tsol4_aux w.num g.num b.num lam.num w.den g.den b.den lam.den
    (by exact_mod_cast w.den_pos) (by exact_mod_cast g.den_pos) (by exact_mod_cast b.den_pos)
    (by exact_mod_cast lam.den_pos) P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by push_cast; rw [e2, e3, e4]; exact hden)
  push_cast at this
  rwa [e1, e2, e3, e4] at this

end AK
