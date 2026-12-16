import OMAStatements.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  refine Finset.sum_le_sum fun i _ => ?_
  have ha1 : a i ≤ 1 := by linarith [hb i, hab i]
  have hb1 : b i ≤ 1 := by linarith [ha i, hab i]
  have hc2 : 0 ≤ c i * c i := mul_nonneg (hc i) (hc i)
  have hcac : c i * a i * c i = (c i * c i) * a i := by ring
  have hcbc : c i * b i * c i = (c i * c i) * b i := by ring
  rw [hcac, hcbc]
  rw [Real.rpow_add' (mul_nonneg hc2 (ha i)) (by linarith : 1 + s ≠ 0), Real.rpow_one]
  rw [Real.mul_rpow hc2 (ha i), Real.mul_rpow hc2 (hb i)]
  have has : (a i) ^ s ≤ 1 := Real.rpow_le_one (ha i) ha1 hs0.le
  have hbs : b i ≤ (b i) ^ s := by
    by_cases hb0 : b i = 0
    · rw [hb0, Real.zero_rpow hs0.ne']
    · have hbpos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm hb0)
      calc b i = (b i) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (b i) ^ s := Real.rpow_le_rpow_of_exponent_ge hbpos hb1 hs1.le
  have hmain : (a i) ^ s * b i ≤ (b i) ^ s := calc
    (a i) ^ s * b i ≤ 1 * (b i) ^ s := mul_le_mul has hbs (hb i) (by norm_num)
    _ = (b i) ^ s := one_mul _
  have hnn : 0 ≤ (c i * c i) * a i * (c i * c i) ^ s :=
    mul_nonneg (mul_nonneg hc2 (ha i)) (Real.rpow_nonneg hc2 s)
  calc (c i * c i) * a i * ((c i * c i) ^ s * (a i) ^ s) * b i
      = ((c i * c i) * a i * (c i * c i) ^ s) * ((a i) ^ s * b i) := by ring
    _ ≤ ((c i * c i) * a i * (c i * c i) ^ s) * (b i) ^ s := mul_le_mul_of_nonneg_left hmain hnn
    _ = (c i * c i) ^ s * (b i) ^ s * ((c i * c i) * a i) := by ring
