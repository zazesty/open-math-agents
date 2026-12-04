import OMAStatements.S_mo_355549
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hc x
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
    hc.continuousAt
  exact h1.neg
