import OMAStatements.S_mo_191593

open OMA.S_mo_191593

private def L10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 7, 8, 9, 1, 3, 2, 4, 5, 6],
    ![3, 1, 7, 8, 9, 2, 4, 5, 6, 0],
    ![5, 4, 2, 7, 8, 9, 3, 6, 0, 1],
    ![4, 6, 5, 3, 7, 8, 9, 0, 1, 2],
    ![9, 5, 0, 6, 4, 7, 8, 1, 2, 3],
    ![8, 9, 6, 1, 0, 5, 7, 2, 3, 4],
    ![7, 8, 9, 0, 2, 1, 6, 3, 4, 5],
    ![1, 2, 3, 4, 5, 6, 0, 7, 8, 9],
    ![2, 3, 4, 5, 6, 0, 1, 8, 9, 7],
    ![6, 0, 1, 2, 3, 4, 5, 9, 7, 8]]

private def M10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 2, 4, 6, 7, 8, 9, 5, 1, 3],
    ![9, 1, 3, 5, 0, 7, 8, 6, 2, 4],
    ![8, 9, 2, 4, 6, 1, 7, 0, 3, 5],
    ![7, 8, 9, 3, 5, 0, 2, 1, 4, 6],
    ![3, 7, 8, 9, 4, 6, 1, 2, 5, 0],
    ![2, 4, 7, 8, 9, 5, 0, 3, 6, 1],
    ![1, 3, 5, 7, 8, 9, 6, 4, 0, 2],
    ![6, 0, 1, 2, 3, 4, 5, 7, 8, 9],
    ![4, 5, 6, 0, 1, 2, 3, 9, 7, 8],
    ![5, 6, 0, 1, 2, 3, 4, 8, 9, 7]]

private lemma hL : IsLatin L10 := by
  constructor
  · intro i a b h; revert i a b h; decide +kernel
  · intro j a b h; revert j a b h; decide +kernel

private lemma hM : IsLatin M10 := by
  constructor
  · intro i a b h; revert i a b h; decide +kernel
  · intro j a b h; revert j a b h; decide +kernel

private lemma hO : Orthogonal L10 M10 := by
  intro p q h; revert p q h; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_191593.main :=
  ⟨L10, M10, hL, hM, hO⟩
