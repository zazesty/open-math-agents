import OMAStatements.S_mo_278981

open OMA.S_mo_278981

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have hdet_conj : starRingEnd ℂ H.det = H.det := by
    have h1 : H.conjTranspose.det = star H.det := Matrix.det_conjTranspose H
    rw [hH.eq] at h1
    simpa [Complex.star_def] using h1.symm
  have him : H.det.im = 0 := Complex.conj_eq_iff_im.mp hdet_conj
  refine ⟨him, ?_⟩
  let P : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
    fun p q => if p.1 = q.1 then ![![1, 1], ![-Complex.I, Complex.I]] p.2 q.2 else 0
  let Pinv : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
    fun p q => if p.1 = q.1 then ![![(1 / 2 : ℂ), Complex.I / 2], ![(1 / 2 : ℂ), -Complex.I / 2]] p.2 q.2 else 0
  have hPPinv : Pinv * P = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [P, Pinv, ↓reduceIte, Fin.sum_univ_two, Prod.mk.injEq, true_and]
        fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
      · intro k _ hki; simp [Pinv, Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [Prod.mk.injEq, hij, false_and, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik; simp [P, hij]
      · simp [Pinv, hik]
  let e : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := fun s => s.elim (fun i => (i, 0)) (fun i => (i, 1))
      left_inv := fun ⟨i, a⟩ => by fin_cases a <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  let D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
    (Matrix.fromBlocks H 0 0 (H.map (starRingEnd ℂ))).submatrix e e
  have hconj : Pinv * (Hreal H).map Complex.ofReal * P = D := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL : ∀ k : Fin m, ∀ c : Fin 2,
        (∑ x : Fin m, ∑ y : Fin 2,
          Pinv (i, a) (x, y) * ((Hreal H).map Complex.ofReal) (x, y) (k, c)) =
        ∑ y : Fin 2,
          (![![(1 / 2 : ℂ), Complex.I / 2], ![(1 / 2 : ℂ), -Complex.I / 2]] a y) *
          (![![(H i k).re, -(H i k).im], ![(H i k).im, (H i k).re]] y c : ℂ) := by
      intro k c
      rw [Finset.sum_eq_single i]
      · simp [Pinv, Hreal]
      · intro x _ hxi; simp [Pinv, Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hL]
    rw [Finset.sum_eq_single j]
    · simp only [P, ↓reduceIte, Fin.sum_univ_two, D, Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
      fin_cases a <;> fin_cases b <;> simp [Matrix.fromBlocks] <;>
        (apply Complex.ext <;> simp <;> ring)
    · intro k _ hkj; simp [P, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdet_D : D.det = H.det * (H.map (starRingEnd ℂ)).det := by
    dsimp [D]
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
  have hdet_conj_map : (H.map (starRingEnd ℂ)).det = starRingEnd ℂ H.det :=
    ((starRingEnd ℂ).map_det H).symm
  have hdet_P : Pinv.det * P.det = 1 := by
    rw [← Matrix.det_mul, hPPinv, Matrix.det_one]
  have hdet_C : ((Hreal H).det : ℂ) = H.det * starRingEnd ℂ H.det := by
    have h1 := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, hdet_D, hdet_conj_map] at h1
    have h2 : ((Hreal H).map Complex.ofReal).det = ((Hreal H).det : ℂ) :=
      (Complex.ofRealHom.map_det (Hreal H)).symm
    rw [h2] at h1
    calc
      ((Hreal H).det : ℂ) = (Pinv.det * P.det) * ((Hreal H).det : ℂ) := by rw [hdet_P, one_mul]
      _ = Pinv.det * ((Hreal H).det : ℂ) * P.det := by ring
      _ = H.det * starRingEnd ℂ H.det := h1
  rw [hdet_conj] at hdet_C
  have hre_eq : H.det = (H.det.re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [hre_eq] at hdet_C
  have hsq : ((Hreal H).det : ℂ) = ((H.det.re ^ 2 : ℝ) : ℂ) := by
    rw [hdet_C]; push_cast; ring
  exact_mod_cast hsq
