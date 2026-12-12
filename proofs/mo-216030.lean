import OMAStatements.S_mo_216030

open OMA.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  let S := smallResidueUnits α N
  constructor
  · let e : {ab : (ZMod α)ˣ × (ZMod α)ˣ // (ab.1 * ab.2)⁻¹ ∈ S} ≃
        (ZMod α)ˣ × {u : (ZMod α)ˣ // u ∈ S} :=
      { toFun := fun x => (x.1.1, ⟨(x.1.1 * x.1.2)⁻¹, x.2⟩)
        invFun := fun y => ⟨(y.1, y.1⁻¹ * y.2.1⁻¹), by
          simp [mul_inv_rev, ← mul_assoc, y.2.2]⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => by
          ext <;> simp [mul_inv_rev, mul_assoc]
        right_inv := fun ⟨a, ⟨u, hu⟩⟩ => by
          ext <;> simp [mul_inv_rev, ← mul_assoc] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  · let e : {ab : (ZMod α)ˣ × (ZMod α)ˣ // ab.1⁻¹ * ab.2 ∈ S} ≃
        (ZMod α)ˣ × {u : (ZMod α)ˣ // u ∈ S} :=
      { toFun := fun x => (x.1.1, ⟨x.1.1⁻¹ * x.1.2, x.2⟩)
        invFun := fun y => ⟨(y.1, y.1 * y.2.1), by
          simp [← mul_assoc, y.2.2]⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => by
          ext <;> simp [← mul_assoc]
        right_inv := fun ⟨a, ⟨u, hu⟩⟩ => by
          ext <;> simp [← mul_assoc] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
