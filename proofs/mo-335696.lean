import OMAStatements.S_mo_335696

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x1 y1 x2 y2 x3 y3 hab hl1 hl2 hl3 hc1 hc2 hc3
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  rcases hab with ha | hb
  · have hy12 : y1 ≠ y2 := by
      intro hy
      have hx : x1 = x2 := mul_left_cancel₀ ha (by rw [hy] at hl1; linarith)
      exact h12 hx hy
    have hy13 : y1 ≠ y3 := by
      intro hy
      have hx : x1 = x3 := mul_left_cancel₀ ha (by rw [hy] at hl1; linarith)
      exact h13 hx hy
    have hy23 : y2 ≠ y3 := by
      intro hy
      have hx : x2 = x3 := mul_left_cancel₀ ha (by rw [hy] at hl2; linarith)
      exact h23 hx hy
    have hq : ∀ x y : ℝ, a * x + b * y = c → x ^ 2 + y ^ 2 = r ^ 2 →
        (a ^ 2 + b ^ 2) * y ^ 2 - 2 * b * c * y + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      intro x y hl hc
      linear_combination a ^ 2 * hc + (b * y - a * x - c) * hl
    have hq1 := hq x1 y1 hl1 hc1
    have hq2 := hq x2 y2 hl2 hc2
    have hq3 := hq x3 y3 hl3 hc3
    have hd12 : (y1 - y2) * ((a ^ 2 + b ^ 2) * (y1 + y2) - 2 * b * c) = 0 := by linear_combination hq1 - hq2
    have hd13 : (y1 - y3) * ((a ^ 2 + b ^ 2) * (y1 + y3) - 2 * b * c) = 0 := by linear_combination hq1 - hq3
    have hs12 : (a ^ 2 + b ^ 2) * (y1 + y2) - 2 * b * c = 0 :=
      (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hy12)
    have hs13 : (a ^ 2 + b ^ 2) * (y1 + y3) - 2 * b * c = 0 :=
      (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hy13)
    have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hdiff : (a ^ 2 + b ^ 2) * (y2 - y3) = 0 := by linarith
    exact hy23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hab2))
  · have hx12 : x1 ≠ x2 := by
      intro hx
      have hy : y1 = y2 := mul_left_cancel₀ hb (by rw [hx] at hl1; linarith)
      exact h12 hx hy
    have hx13 : x1 ≠ x3 := by
      intro hx
      have hy : y1 = y3 := mul_left_cancel₀ hb (by rw [hx] at hl1; linarith)
      exact h13 hx hy
    have hx23 : x2 ≠ x3 := by
      intro hx
      have hy : y2 = y3 := mul_left_cancel₀ hb (by rw [hx] at hl2; linarith)
      exact h23 hx hy
    have hq : ∀ x y : ℝ, a * x + b * y = c → x ^ 2 + y ^ 2 = r ^ 2 →
        (a ^ 2 + b ^ 2) * x ^ 2 - 2 * a * c * x + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      intro x y hl hc
      linear_combination b ^ 2 * hc + (a * x - b * y - c) * hl
    have hq1 := hq x1 y1 hl1 hc1
    have hq2 := hq x2 y2 hl2 hc2
    have hq3 := hq x3 y3 hl3 hc3
    have hd12 : (x1 - x2) * ((a ^ 2 + b ^ 2) * (x1 + x2) - 2 * a * c) = 0 := by linear_combination hq1 - hq2
    have hd13 : (x1 - x3) * ((a ^ 2 + b ^ 2) * (x1 + x3) - 2 * a * c) = 0 := by linear_combination hq1 - hq3
    have hs12 : (a ^ 2 + b ^ 2) * (x1 + x2) - 2 * a * c = 0 :=
      (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hx12)
    have hs13 : (a ^ 2 + b ^ 2) * (x1 + x3) - 2 * a * c = 0 :=
      (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hx13)
    have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hdiff : (a ^ 2 + b ^ 2) * (x2 - x3) = 0 := by linarith
    exact hx23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hab2))
