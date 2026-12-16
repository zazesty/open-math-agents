import OMAStatements.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A heven
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map f
  let v : Fin n → ZMod 2 := fun _ => 1
  have hvB : Matrix.vecMul v B = 0 := by
    ext j
    change (∑ i : Fin n, (1 : ZMod 2) * f (A i j)) = 0
    simp only [one_mul, ← map_sum]
    rcases heven j with ⟨k, hk⟩
    rw [hk]
    have h2 : f 2 = 0 := by decide
    rw [show k + k = 2 * k by ring, map_mul, h2, zero_mul]
  have hdet0 : B.det = 0 := by
    by_contra hne
    have hmul : Matrix.vecMul (Matrix.vecMul v B) B.adjugate = 0 := by
      rw [hvB, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
    have h0 : B.det * v ⟨0, hn⟩ = 0 := by
      have := congrFun hmul ⟨0, hn⟩
      simpa [Pi.smul_apply, smul_eq_mul] using this
    simp only [v, mul_one] at h0
    exact hne h0
  have hcast : (A.det : ZMod 2) = 0 := by
    have hmap : B.det = f A.det := (RingHom.map_det f A).symm
    change f A.det = 0
    rw [← hmap]
    exact hdet0
  constructor
  · intro h1
    rw [h1] at hcast
    revert hcast; decide
  · intro hm1
    rw [hm1] at hcast
    revert hcast; decide
