import OMAStatements.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro M
    constructor
    · intro h
      have h00 : (M * OMA.S_mo_279555.nilpotent K) 0 0 = (OMA.S_mo_279555.nilpotent K * M) 0 0 :=
        congrFun (congrFun h 0) 0
      have h01 : (M * OMA.S_mo_279555.nilpotent K) 0 1 = (OMA.S_mo_279555.nilpotent K * M) 0 1 :=
        congrFun (congrFun h 0) 1
      simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h00.symm, h01]
      · rintro ⟨a, b⟩ hab
        have h1 : M 0 0 = a := congrFun (congrFun hab 0) 0
        have h2 : M 0 1 = b := congrFun (congrFun hab 0) 1
        exact Prod.ext h1.symm h2.symm
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h0 : (OMA.S_mo_279555.nilpotent K).mulVec v 0 = 0 := congrFun h 0
      simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine ⟨v 0, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h0]
      · intro a ha
        have h1 : v 0 = a := congrFun ha 0
        exact h1.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h1 : Matrix.vecMul v (OMA.S_mo_279555.nilpotent K) 1 = 0 := congrFun h 1
      simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨v 1, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h1]
      · intro a ha
        have h2 : v 1 = a := congrFun ha 1
        exact h2.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
