import OMAStatements.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have hL : (V * A * W) * (V * B * W) = V * (A * B) * W := by
    calc (V * A * W) * (V * B * W)
        = V * A * (W * V) * B * W := by simp [Matrix.mul_assoc]
      _ = V * (A * B) * W := by rw [hWV]; simp [Matrix.mul_assoc]
  have hR : (V * B * W) * (V * A * W) = V * (B * A) * W := by
    calc (V * B * W) * (V * A * W)
        = V * B * (W * V) * A * W := by simp [Matrix.mul_assoc]
      _ = V * (B * A) * W := by rw [hWV]; simp [Matrix.mul_assoc]
  rw [hL, hR]
  constructor
  · intro h
    have h1 := congrArg (fun M => W * M * V) h
    have hsimp : ∀ X : Matrix (Fin n) (Fin n) ℂ, W * (V * X * W) * V = X := by
      intro X
      calc W * (V * X * W) * V = (W * V) * X * (W * V) := by simp [Matrix.mul_assoc]
        _ = X := by rw [hWV, Matrix.one_mul, Matrix.mul_one]
    simpa [hsimp] using h1
  · intro h
    rw [h]
