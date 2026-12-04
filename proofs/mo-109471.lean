import OMAStatements.S_mo_109471
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  dsimp only
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hbv : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hbn]
  refine ⟨hbv, fun hbx => ?_⟩
  set v : H := (c / ‖b‖ ^ 2) • b
  have horth : inner ℝ v (x - v) = 0 := by
    rw [inner_sub_right]
    have h1 : inner ℝ v x = (c / ‖b‖ ^ 2) * c := by
      simp only [v, inner_smul_left, RCLike.conj_to_real, hbx]
    have h2 : inner ℝ v v = (c / ‖b‖ ^ 2) * c := by
      simp only [v, inner_smul_left, RCLike.conj_to_real, hbv]
    rw [h1, h2, sub_self]
  have hsq : ‖x‖ ^ 2 = ‖v + (x - v)‖ ^ 2 := by rw [add_sub_cancel]
  rw [hsq, norm_add_sq_real, horth]
  ring
