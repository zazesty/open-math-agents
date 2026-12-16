import OMAStatements.S_mo_263535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ hdeg
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  refine ⟨G.edgeFinset.card - n, ?_⟩
  omega
