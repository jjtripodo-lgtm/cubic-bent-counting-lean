module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CubicBent
abbrev GradeBit := ZMod 2
variable (V : Type*) [AddCommGroup V] [Module GradeBit V] [Finite V]

theorem subspace_grade_card_le (P : Submodule GradeBit V → Prop) (j : Nat) :
    Nat.card {W : Submodule GradeBit V // Module.finrank GradeBit W = j ∧ P W}
      ≤ 2 ^ (Module.finrank GradeBit V * j) := by
  classical
  let T := {W : Submodule GradeBit V // Module.finrank GradeBit W = j ∧ P W}
  let f (W : T) : Fin j → V := fun i =>
    (Module.finBasisOfFinrankEq GradeBit W.val W.property.1 i).val
  have span_eq (W : T) : Submodule.span GradeBit (Set.range (f W)) = W.val := by
    change Submodule.span GradeBit
      (Set.range (W.val.subtype ∘ Module.finBasisOfFinrankEq GradeBit W.val W.property.1)) = _
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hinj : Function.Injective f := by
    intro W U h
    exact Subtype.ext ((span_eq W).symm.trans (h ▸ span_eq U))
  have h := Nat.card_le_card_of_injective f hinj
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Fin j → V) := inferInstance
  rw [Nat.card_eq_fintype_card (α := Fin j → V), Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := GradeBit), ZMod.card, ← Nat.pow_mul] at h
  exact h

#print axioms subspace_grade_card_le
end CubicBent
