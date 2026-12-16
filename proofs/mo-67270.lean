import OMAStatements.S_mo_67270

private def perm67270 : Fin 4 × Fin 2 → Fin 4 × Fin 2
  | (0, 0) => (1, 0)
  | (0, 1) => (2, 0)
  | (1, 0) => (2, 1)
  | (1, 1) => (3, 0)
  | (2, 0) => (3, 1)
  | (2, 1) => (0, 0)
  | (3, 0) => (0, 1)
  | (3, 1) => (1, 1)

private lemma perm67270_inj : Function.Injective perm67270 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  let A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
    Matrix.of fun x y => if perm67270 x = y then 1 else 0
  let B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
    Matrix.of fun y z => if y = perm67270 z then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i r s
    have hne : perm67270 (i, r) ≠ (i, s) := by revert i r s; decide
    simp [A, hne]
  · intro i j
    change Matrix.det (Matrix.of fun r s : Fin 2 => A (i, r) (j, s)) = 0
    rw [Matrix.det_fin_two]
    have hcases : (perm67270 (i, 0) ≠ (j, 0) ∨ perm67270 (i, 1) ≠ (j, 1)) ∧
        (perm67270 (i, 0) ≠ (j, 1) ∨ perm67270 (i, 1) ≠ (j, 0)) := by
      revert i j; decide
    rcases hcases with ⟨h1, h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [A, h1, h2]
  · ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (perm67270 x)]
    · simp only [A, B, Matrix.of_apply, ↓reduceIte, one_mul]
      by_cases hxz : x = z
      · subst hxz; simp
      · have hne : perm67270 x ≠ perm67270 z := fun h => hxz (perm67270_inj h)
        simp [hxz, hne]
    · intro y _ hy
      simp [A, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
