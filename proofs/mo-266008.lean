import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans ?_ hY
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    obtain ⟨hp_prime, hf0, hf1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hdiv : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    obtain ⟨hp_prime, hf0, hf1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hdiv : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    exact inv_anti₀ (by linarith) (by linarith)
