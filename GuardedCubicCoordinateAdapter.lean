module

public import GuardedCubicCompletionCensus
public import GuardedCubicWeightedSupport
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Dimension
open GuardedCubic

def blockCoordinates (I : Type*) : (I → Block) ≃ₗ[Bit] ((I × Fin 3) → Bit) where
  toFun b p := if p.2 = 0 then (b p.1).1 else
    if p.2 = 1 then (b p.1).2.1 else (b p.1).2.2
  invFun x i := (x (i,0),x (i,1),x (i,2))
  left_inv b := by funext i; rfl
  right_inv x := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl
  map_add' a b := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl
  map_smul' c a := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl

variable {I : Type*} [Fintype I]

def guardedCoordinateValue (T : Finset (I × I × I)) (x : (I × Fin 3) → Bit) : Bit :=
  (∑ i, x (i,0) * x (i,1) * x (i,2)) +
  ∑ t ∈ T, x (t.1,0) * x (t.2.1,0) * x (t.2.2,0)

theorem coordinate_value_comp (T : Finset (I × I × I)) :
    guardedCoordinateValue T = fun x => guardedValue T ((blockCoordinates I).symm x) := rfl

theorem coordinates_mixed (T : Finset (I × I × I))
    (u v w : (I × Fin 3) → Bit) :
    mixed (guardedCoordinateValue T) u v w =
      mixed (guardedValue T) ((blockCoordinates I).symm u) ((blockCoordinates I).symm v)
        ((blockCoordinates I).symm w) := by
  rw [coordinate_value_comp]
  simp only [mixed, map_add]

open GuardedCubic.Completion in
theorem coordinates_relaxed (T : Finset (I × I × I))
    (A : Submodule Bit ((I × Fin 3) → Bit)) :
    RelaxedProjection (guardedCoordinateValue T) A ↔
      RelaxedProjection (guardedValue T) (A.map (blockCoordinates I).symm.toLinearMap) := by
  constructor
  · intro h u v w
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp u.property
    obtain ⟨b,hb,hf⟩ := Submodule.mem_map.mp v.property
    change (blockCoordinates I).symm a = u.val at he
    change (blockCoordinates I).symm b = v.val at hf
    have hh := h ⟨a,ha⟩ ⟨b,hb⟩ (blockCoordinates I w)
    rw [coordinates_mixed, coordinates_mixed, LinearEquiv.symm_apply_apply, map_zero, he,hf] at hh
    exact hh
  · intro h u v w
    let a := (blockCoordinates I).symm u.val
    let b := (blockCoordinates I).symm v.val
    have ha : a ∈ A.map (blockCoordinates I).symm.toLinearMap := ⟨u.val,u.property,rfl⟩
    have hb : b ∈ A.map (blockCoordinates I).symm.toLinearMap := ⟨v.val,v.property,rfl⟩
    rw [coordinates_mixed, coordinates_mixed, map_zero]
    exact h ⟨a,ha⟩ ⟨b,hb⟩ _

open GuardedCubic.Completion in
theorem coordinates_rank_le (T : Finset (I × I × I))
    (A : Submodule Bit ((I × Fin 3) → Bit))
    (h : RelaxedProjection (guardedCoordinateValue T) A) :
    Module.finrank Bit A ≤ Fintype.card I := by
  let B := A.map (blockCoordinates I).symm.toLinearMap
  have hb := (coordinates_relaxed T A).mp h
  rw [← (blockCoordinates I).symm.finrank_map_eq A]
  apply finrank_le_blocks_of_guardedValue B T
  exact hb

open GuardedCubic.Completion in
noncomputable def coordinatesTopEquiv (T : Finset (I × I × I)) :
    {A : Submodule Bit ((I × Fin 3) → Bit) //
      Module.finrank Bit A = Fintype.card I ∧ RelaxedProjection (guardedCoordinateValue T) A}
      ≃ TopRelaxed I T := by
  let e := (Submodule.orderIsoMapComap (blockCoordinates I).symm).toEquiv
  have hr (A : Submodule Bit ((I × Fin 3) → Bit)) :
      Module.finrank Bit (e A) = Module.finrank Bit A := (blockCoordinates I).symm.finrank_map_eq A
  change {A : Submodule Bit ((I × Fin 3) → Bit) //
      Module.finrank Bit A = Fintype.card I ∧ RelaxedProjection (guardedCoordinateValue T) A}
    ≃ {B : Submodule Bit (I → Block) //
      Module.finrank Bit B = Fintype.card I ∧ RelaxedProjection (guardedValue T) B}
  apply e.subtypeEquiv
  intro A
  rw [hr]
  exact and_congr_right (fun _ => coordinates_relaxed T A)

open GuardedCubic.Completion in
theorem coordinates_card_top [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    Nat.card {A : Submodule Bit ((I × Fin 3) → Bit) //
      Module.finrank Bit A = Fintype.card I ∧ RelaxedProjection (guardedCoordinateValue T) A} =
        ∑ S : goodSupport T, 4 ^ S.val.card * 3 ^ (Fintype.card I - S.val.card) :=
  (Nat.card_congr (coordinatesTopEquiv T)).trans (card_top_eq_weighted_support T hT)

#print axioms coordinates_card_top
#print axioms coordinates_rank_le
#print axioms coordinatesTopEquiv
end GuardedCubic.Dimension
