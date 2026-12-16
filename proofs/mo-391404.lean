import OMAStatements.S_mo_391404

open EuclideanGeometry

private lemma cos_law_quad (P Q R : EuclideanSpace ℝ (Fin 2)) :
    2 * dist P Q * dist R Q * Real.cos (∠ P Q R) =
      dist P Q ^ 2 + dist R Q ^ 2 - dist P R ^ 2 := by
  have h := EuclideanGeometry.law_cos P Q R
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hA : 2 * dist D A * dist B A * Real.cos (∠ D A B) =
      dist D A ^ 2 + dist B A ^ 2 - dist D B ^ 2 := cos_law_quad D A B
  have hC : 2 * dist B C * dist D C * Real.cos (∠ B C D) =
      dist B C ^ 2 + dist D C ^ 2 - dist B D ^ 2 := cos_law_quad B C D
  rw [dist_comm B A, dist_comm D B] at hA
  rw [dist_comm D C] at hC
  have hsinA : Real.sin (∠ D A B / 2) ^ 2 = (1 - Real.cos (∠ D A B)) / 2 := by
    have h := Real.cos_two_mul (∠ D A B / 2)
    have hsc := Real.sin_sq_add_cos_sq (∠ D A B / 2)
    have h2 : 2 * (∠ D A B / 2) = ∠ D A B := by ring
    rw [h2] at h
    linarith
  have hcosA : Real.cos (∠ D A B / 2) ^ 2 = (1 + Real.cos (∠ D A B)) / 2 := by
    have h := Real.cos_two_mul (∠ D A B / 2)
    have h2 : 2 * (∠ D A B / 2) = ∠ D A B := by ring
    rw [h2] at h
    linarith
  have hsinC : Real.sin (∠ B C D / 2) ^ 2 = (1 - Real.cos (∠ B C D)) / 2 := by
    have h := Real.cos_two_mul (∠ B C D / 2)
    have hsc := Real.sin_sq_add_cos_sq (∠ B C D / 2)
    have h2 : 2 * (∠ B C D / 2) = ∠ B C D := by ring
    rw [h2] at h
    linarith
  have hcosC : Real.cos (∠ B C D / 2) ^ 2 = (1 + Real.cos (∠ B C D)) / 2 := by
    have h := Real.cos_two_mul (∠ B C D / 2)
    have h2 : 2 * (∠ B C D / 2) = ∠ B C D := by ring
    rw [h2] at h
    linarith
  constructor
  · rw [hsinA, hcosC]
    linarith
  · rw [hsinC, hcosA]
    linarith
