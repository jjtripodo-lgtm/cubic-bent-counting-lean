module

public import GuardedCubicCompletionSection
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace GuardedCubic.Completion
open GuardedCubic
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y]

def firstOn (U : Submodule Bit (X × Y)) : U →ₗ[Bit] X :=
  (LinearMap.fst Bit X Y).comp U.subtype

def verticalPart (U : Submodule Bit (X × Y)) : Submodule Bit Y :=
  U.comap (LinearMap.inr Bit X Y)

@[simp] theorem mem_verticalPart (U : Submodule Bit (X × Y)) (y : Y) :
    y ∈ verticalPart U ↔ ((0,y) : X × Y) ∈ U := Iff.rfl

def verticalEquivKerFirst (U : Submodule Bit (X × Y)) :
    verticalPart U ≃ₗ[Bit] LinearMap.ker (firstOn U) where
  toFun y := ⟨⟨(0,y.val), (mem_verticalPart U y.val).mp y.property⟩, rfl⟩
  invFun z := ⟨z.val.val.2, (mem_verticalPart U _).mpr (by
    have hz : z.val.val.1 = 0 := z.property
    have hh := z.val.property
    rw [← Prod.eta z.val.val, hz] at hh
    exact hh)⟩
  left_inv y := by apply Subtype.ext; rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (show 0 = z.val.val.1 from z.property.symm) rfl
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (by simp) rfl
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (by simp) rfl

theorem finrank_first_add_vertical [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (U : Submodule Bit (X × Y)) (hs : ∀ x : X, ∃ y : Y, (x,y) ∈ U) :
    Module.finrank Bit X + Module.finrank Bit (verticalPart U) = Module.finrank Bit U := by
  have h : Function.Surjective (firstOn U) := fun x => by
    obtain ⟨y,hy⟩ := hs x
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  have heq := (verticalEquivKerFirst U).finrank_eq
  have hr := (firstOn U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr h, finrank_top, ← heq] at hr

theorem finrank_eval_add_ker [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    Module.finrank Bit X + Module.finrank Bit (LinearMap.ker E) = Module.finrank Bit Y := by
  have hr := E.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hE, finrank_top, Subspace.dual_finrank_eq] at hr

theorem vertical_eq_of_ordinary_half [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (U : Submodule Bit (X × Y)) (hs : ∀ x : X, ∃ y : Y, (x,y) ∈ U)
    (hU : OrdinaryOn f E U) (hd : Module.finrank Bit U = Module.finrank Bit Y) :
    verticalPart U = LinearMap.ker E := by
  have hle : verticalPart U ≤ LinearMap.ker E := by
    intro y hy
    exact ordinary_vertical_le_ker f E U hU hs y ((mem_verticalPart U y).mp hy)
  apply Submodule.eq_of_le_of_finrank_le hle
  have h1 := finrank_first_add_vertical U hs
  have h2 := finrank_eval_add_ker E hE
  rw [hd,← h2] at h1
  exact (Nat.add_left_cancel h1).ge

theorem finrank_section [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (L : X →ₗ[Bit] (X →ₗ[Bit] Bit)) :
    Module.finrank Bit (sectionSpace E L) = Module.finrank Bit Y := by
  have hv : verticalPart (sectionSpace E L) = LinearMap.ker E := by ext y; simp
  have hs : ∀ x : X, ∃ y : Y, (x,y) ∈ sectionSpace E L := by
    intro x
    obtain ⟨y,hy⟩ := hE (L x)
    exact ⟨y, (mem_sectionSpace _).mpr hy⟩
  rw [← finrank_first_add_vertical (sectionSpace E L) hs, hv]
  exact finrank_eval_add_ker E hE

def OrdinaryHalfFullProjection (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) :=
  {U : Submodule Bit (X × Y) // OrdinaryOn f E U ∧
    Module.finrank Bit U = Module.finrank Bit Y ∧
    (∀ x : X, ∃ y : Y, (x,y) ∈ U)}

noncomputable def ordinaryHalfFullProjectionEquiv [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    {L : X →ₗ[Bit] (X →ₗ[Bit] Bit) // SymmetricSection f L} ≃ OrdinaryHalfFullProjection f E :=
  (ordinaryFullVerticalEquiv f E hE).trans
  { toFun := fun U => ⟨U.val, U.property.1, by
      obtain ⟨L, hL⟩ := (ordinaryFullVerticalEquiv f E hE).surjective U
      rw [← hL]
      exact finrank_section E hE L.val, U.property.2.2⟩
    invFun := fun U => ⟨U.val, U.property.1, (fun y => by
       rw [← mem_verticalPart U.val y,
         vertical_eq_of_ordinary_half f E hE U.val U.property.2.2 U.property.1 U.property.2.1]
       exact Iff.rfl), U.property.2.2⟩
    left_inv := by intro U; rfl
    right_inv := by intro U; rfl }

#print axioms ordinaryHalfFullProjectionEquiv
#print axioms vertical_eq_of_ordinary_half
#print axioms finrank_section
end GuardedCubic.Completion
