import OMAStatements.S_mo_191593

open OMA.S_mo_191593

private def L10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![7, 8, 9, 5, 3, 2, 0, 1, 4, 6],
   ![1, 7, 8, 9, 6, 4, 3, 2, 5, 0],
   ![4, 2, 7, 8, 9, 0, 5, 3, 6, 1],
   ![6, 5, 3, 7, 8, 9, 1, 4, 0, 2],
   ![2, 0, 6, 4, 7, 8, 9, 5, 1, 3],
   ![9, 3, 1, 0, 5, 7, 8, 6, 2, 4],
   ![8, 9, 4, 2, 1, 6, 7, 0, 3, 5],
   ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
   ![3, 4, 5, 6, 0, 1, 2, 8, 9, 7],
   ![5, 6, 0, 1, 2, 3, 4, 9, 7, 8]]

private def M10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![2, 1, 6, 7, 8, 9, 0, 5, 3, 4],
   ![1, 3, 2, 0, 7, 8, 9, 6, 4, 5],
   ![9, 2, 4, 3, 1, 7, 8, 0, 5, 6],
   ![8, 9, 3, 5, 4, 2, 7, 1, 6, 0],
   ![7, 8, 9, 4, 6, 5, 3, 2, 0, 1],
   ![4, 7, 8, 9, 5, 0, 6, 3, 1, 2],
   ![0, 5, 7, 8, 9, 6, 1, 4, 2, 3],
   ![3, 4, 5, 6, 0, 1, 2, 7, 8, 9],
   ![5, 6, 0, 1, 2, 3, 4, 9, 7, 8],
   ![6, 0, 1, 2, 3, 4, 5, 8, 9, 7]]

private lemma hL : IsLatin L10 := by unfold IsLatin Function.Injective; decide +kernel
private lemma hM : IsLatin M10 := by unfold IsLatin Function.Injective; decide +kernel
private lemma hO : Orthogonal L10 M10 := by unfold Orthogonal Function.Injective; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_191593.main :=
  ⟨L10, M10, hL, hM, hO⟩
