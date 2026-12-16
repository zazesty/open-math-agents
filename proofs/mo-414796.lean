import OMAStatements.S_mo_414796

open OMA.S_mo_414796

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  have h1 : (1 * 23 ^ 5 - 109 * 9 ^ 5 : ℤ) = 2 := by norm_num
  have hbase : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
  have htop : ((23 : ℝ) ^ 5) = 6436343 := by norm_num
  have hlog_pos : 0 < Real.log (45126 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨h1, ?_, ?_⟩
  · rw [hbase, htop, lt_div_iff₀ hlog_pos]
    have hfrac : (1.4628 : ℝ) < 177 / 121 := by norm_num
    have hpow : (45126 : ℝ) ^ 177 < (6436343 : ℝ) ^ 121 := by
      exact_mod_cast (by decide +kernel : (45126 : ℕ) ^ 177 < 6436343 ^ 121)
    have hlog : Real.log ((45126 : ℝ) ^ 177) < Real.log ((6436343 : ℝ) ^ 121) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith
  · rw [hbase, htop, div_lt_iff₀ hlog_pos]
    have hfrac : (335 / 229 : ℝ) < 1.4629 := by norm_num
    have hpow : (6436343 : ℝ) ^ 229 < (45126 : ℝ) ^ 335 := by
      exact_mod_cast (by decide +kernel : (6436343 : ℕ) ^ 229 < 45126 ^ 335)
    have hlog : Real.log ((6436343 : ℝ) ^ 229) < Real.log ((45126 : ℝ) ^ 335) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith
