import OMAStatements.S_mse_122690

open OMA.S_mse_122690

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  have hlen : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_C]
  rw [hlen]
  constructor
  · intro h
    by_cases hL : L x <;> by_cases hM : M x
    · obtain ⟨u, hu1, hu2⟩ := (a₁ x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b₁ x).mp hM
      refine ⟨u, v, true, true, hu1, hv1, by omega, ?_⟩
      cases answer
      · simp [combine, hu2, hv2]
      · simp [hL, hM] at h
    · obtain ⟨u, hu1, hu2⟩ := (a₁ x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b₀ x).mp hM
      refine ⟨u, v, true, false, hu1, hv1, by omega, ?_⟩
      cases answer
      · simp [hL, hM] at h
      · simp [combine, hu2, hv2]
    · obtain ⟨u, hu1, hu2⟩ := (a₀ x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b₁ x).mp hM
      refine ⟨u, v, false, true, hu1, hv1, by omega, ?_⟩
      cases answer
      · simp [hL, hM] at h
      · simp [combine, hu2, hv2]
    · obtain ⟨u, hu1, hu2⟩ := (a₀ x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b₀ x).mp hM
      refine ⟨u, v, false, false, hu1, hv1, by omega, ?_⟩
      cases answer
      · simp [combine, hu2, hv2]
      · simp [hL, hM] at h
  · rintro ⟨u, v, a, b, hu1, hv1, _, hcomb⟩
    simp only [combine, Bool.and_eq_true, beq_iff_eq] at hcomb
    obtain ⟨⟨hxor, hA⟩, hB⟩ := hcomb
    cases a <;> cases b <;> cases answer <;> simp at hxor
    · have hL : ¬ L x := (a₀ x).mpr ⟨u, hu1, hA⟩
      have hM : ¬ M x := (b₀ x).mpr ⟨v, hv1, hB⟩
      simp [hL, hM]
    · have hL : ¬ L x := (a₀ x).mpr ⟨u, hu1, hA⟩
      have hM : M x := (b₁ x).mpr ⟨v, hv1, hB⟩
      simp [hL, hM]
    · have hL : L x := (a₁ x).mpr ⟨u, hu1, hA⟩
      have hM : ¬ M x := (b₀ x).mpr ⟨v, hv1, hB⟩
      simp [hL, hM]
    · have hL : L x := (a₁ x).mpr ⟨u, hu1, hA⟩
      have hM : M x := (b₁ x).mpr ⟨v, hv1, hB⟩
      simp [hL, hM]
