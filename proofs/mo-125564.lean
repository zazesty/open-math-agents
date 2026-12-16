import OMAStatements.S_mo_125564

open OMA.S_mo_125564

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  constructor
  · intro μ ν hcos
    have hfilt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by
      decide
    rw [hfilt, Finset.prod_singleton, Finset.prod_singleton, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
    have h00 : Real.cos (μ 0 - ν 0) ≠ 0 := hcos 0 0
    have h01 : Real.cos (μ 0 - ν 1) ≠ 0 := hcos 0 1
    have h10 : Real.cos (μ 1 - ν 0) ≠ 0 := hcos 1 0
    have h11 : Real.cos (μ 1 - ν 1) ≠ 0 := hcos 1 1
    field_simp [h00, h01, h10, h11]
    simp only [Real.cos_sub, Real.sin_sub]
    ring
  · intro μ ν hcos
    have hfilt : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by
      decide
    rw [hfilt, Matrix.det_fin_three,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [Matrix.of_apply, Fintype.prod_prod_type, Fin.prod_univ_three]
    have h00 : Real.cos (μ 0 - ν 0) ≠ 0 := hcos 0 0
    have h01 : Real.cos (μ 0 - ν 1) ≠ 0 := hcos 0 1
    have h02 : Real.cos (μ 0 - ν 2) ≠ 0 := hcos 0 2
    have h10 : Real.cos (μ 1 - ν 0) ≠ 0 := hcos 1 0
    have h11 : Real.cos (μ 1 - ν 1) ≠ 0 := hcos 1 1
    have h12 : Real.cos (μ 1 - ν 2) ≠ 0 := hcos 1 2
    have h20 : Real.cos (μ 2 - ν 0) ≠ 0 := hcos 2 0
    have h21 : Real.cos (μ 2 - ν 1) ≠ 0 := hcos 2 1
    have h22 : Real.cos (μ 2 - ν 2) ≠ 0 := hcos 2 2
    field_simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Real.cos_sub, Real.sin_sub]
    ring
