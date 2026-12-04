import OMAStatements.S_mo_209768
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => a * t + b) a x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hderiv : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    ext x; exact (hd1 x).deriv
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [hderiv, deriv_const, zero_div]
  · simp_rw [hderiv, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨s / Real.sqrt (1 + a ^ 2), div_mul_cancel₀ s hpos.ne', ?_⟩
    intro y hy
    rw [← hy, mul_div_cancel_right₀ y hpos.ne']
