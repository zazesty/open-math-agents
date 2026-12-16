import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have h1 : a * a⁻¹ ∈ A * A⁻¹ := Set.mul_mem_mul ha (Set.inv_mem_inv.mpr ha)
  have h2 : (a * a⁻¹) * a ∈ (A * A⁻¹) * A := Set.mul_mem_mul h1 ha
  simpa using h2
