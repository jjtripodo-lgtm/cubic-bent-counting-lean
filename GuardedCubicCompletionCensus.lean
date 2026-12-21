module

public import GuardedCubicCompletionSectionCount
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion
open GuardedCubic

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y]

def CompletedOrdinary (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) :=
  {U : Submodule Bit (X × Y) // OrdinaryOn f E U ∧
    Module.finrank Bit U = Module.finrank Bit Y}

def RelaxedSubspace (f : X → Bit) :=
  {A : Submodule Bit X // RelaxedProjection f A}

def ambientProjection (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (U : CompletedOrdinary f E) : RelaxedSubspace f :=
  let A := U.val.map (LinearMap.fst Bit X Y)
  ⟨A,ambientOrdinary_relaxes f E A ⟨U.val,U.property.1,U.property.2,rfl⟩⟩

def ambientFiberEquiv (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : RelaxedSubspace f) :
    {U : CompletedOrdinary f E // ambientProjection f E U = A} ≃ AmbientOrdinaryHalf f E A.val where
  toFun U := ⟨U.val.val,U.val.property.1,U.val.property.2,congrArg Subtype.val U.property⟩
  invFun U := ⟨⟨U.val,U.property.1,U.property.2.1⟩,Subtype.ext U.property.2.2⟩
  left_inv U := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv U := by apply Subtype.ext; rfl

def ambientSigmaEquiv (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) :
    CompletedOrdinary f E ≃ Σ A : RelaxedSubspace f, AmbientOrdinaryHalf f E A.val :=
  (Equiv.sigmaFiberEquiv (ambientProjection f E)).symm.trans
    (Equiv.sigmaCongrRight (ambientFiberEquiv f E))

noncomputable instance relaxedSubspaceFintype [Finite X] (f : X → Bit) :
    Fintype (RelaxedSubspace f) := by
  let _ : Finite (Submodule Bit X) := Finite.of_injective (fun S => (S : Set X)) SetLike.coe_injective
  unfold RelaxedSubspace
  exact Fintype.ofFinite _

instance ambientOrdinaryHalfFinite [Finite X] [Finite Y] (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (A : Submodule Bit X) :
    Finite (AmbientOrdinaryHalf f E A) := by
  let _ : Finite (Submodule Bit (X × Y)) :=
    Finite.of_injective (fun S => (S : Set (X × Y))) SetLike.coe_injective
  unfold AmbientOrdinaryHalf
  infer_instance

theorem card_ambientHalf [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (A : RelaxedSubspace f) :
    Nat.card (AmbientOrdinaryHalf f E A.val) =
      2 ^ (Module.finrank Bit A.val * (Module.finrank Bit A.val + 1)/2) := by
  rw [Nat.card_congr (ambientHalfEquiv f E hE A.val A.property).symm]
  exact section_card_fin f A.val A.property (Module.finBasis Bit A.val)

theorem card_completedOrdinary [Finite X] [Finite Y]
    [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    Nat.card (CompletedOrdinary f E) =
      ∑ A : RelaxedSubspace f,
        2 ^ (Module.finrank Bit A.val * (Module.finrank Bit A.val + 1)/2) := by
  rw [Nat.card_congr (ambientSigmaEquiv f E), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun A _ => card_ambientHalf f E hE A)

#print axioms card_completedOrdinary
end GuardedCubic.Completion
