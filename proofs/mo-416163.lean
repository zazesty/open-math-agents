import OMAStatements.S_mo_416163
import Mathlib

namespace Mo416163

open OMA.S_mo_416163

private lemma hyper_act1 (g : Mat) (a : Tensor) :
    hyper (act1 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma hyper_act2 (g : Mat) (a : Tensor) :
    hyper (act2 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma hyper_act3 (g : Mat) (a : Tensor) :
    hyper (act3 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private theorem proof_main :
    (∀ (g : Mat) (a : Tensor), Matrix.det g = 1 →
      hyper (act1 g a) = hyper a ∧ hyper (act2 g a) = hyper a ∧ hyper (act3 g a) = hyper a) ∧
    (∃ a b : Tensor, hyper a ≠ hyper b) := by
  constructor
  · intro g a hg
    rw [hyper_act1, hyper_act2, hyper_act3, hg]
    simp
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [hyper]

end Mo416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := Mo416163.proof_main
