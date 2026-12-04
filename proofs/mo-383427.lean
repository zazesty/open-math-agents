import OMAStatements.S_mo_383427
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  dsimp only
  set E : ℝ := Real.exp (-t)
  set arg : ℝ := (1 + x) * E - 1
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-E) t := by
    have h := (hasDerivAt_id t).neg.exp
    simpa [E] using h
  have harg_s : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1) (-(1 + x) * E) t := by
    have h := (hE.const_mul (1 + x)).sub_const 1
    have hval : (1 + x) * -E = -(1 + x) * E := by ring
    rwa [hval] at h
  have hf_s : HasDerivAt (fun s : ℝ => f ((1 + x) * Real.exp (-s) - 1))
      (f' arg * (-(1 + x) * E)) t :=
    (hf arg).comp t harg_s
  have hut : HasDerivAt (fun s : ℝ => Real.exp (-s) * f ((1 + x) * Real.exp (-s) - 1))
      ((-E) * f arg + E * (f' arg * (-(1 + x) * E))) t :=
    hE.mul hf_s
  have harg_y : HasDerivAt (fun y : ℝ => (1 + y) * E - 1) E x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.mul_const E).sub_const 1
    simpa using h2
  have hf_y : HasDerivAt (fun y : ℝ => f ((1 + y) * E - 1)) (f' arg * E) x :=
    (hf arg).comp x harg_y
  have h1y : HasDerivAt (fun y : ℝ => (1 + y) * E) E x := by
    simpa using ((hasDerivAt_id x).const_add 1).mul_const E
  have hux : HasDerivAt (fun y : ℝ => (1 + y) * (E * f ((1 + y) * E - 1)))
      (E * f arg + (1 + x) * E * (f' arg * E)) x := by
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * E * f ((1 + y) * E - 1))
        (E * f arg + (1 + x) * E * (f' arg * E)) x := h1y.mul hf_y
    have hfun : (fun y : ℝ => (1 + y) * E * f ((1 + y) * E - 1)) =
        fun y => (1 + y) * (E * f ((1 + y) * E - 1)) := by
      ext y; ring
    rwa [hfun] at hmul
  refine ⟨(-E) * f arg + E * (f' arg * (-(1 + x) * E)),
    E * f arg + (1 + x) * E * (f' arg * E), hut, hux, by ring⟩
