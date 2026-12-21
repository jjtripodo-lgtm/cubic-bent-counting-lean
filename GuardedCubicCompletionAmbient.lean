module

public import GuardedCubicCompletionHalfRank

@[expose] public section

namespace GuardedCubic.Completion
open GuardedCubic

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y]

def projectedEval (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (A : Submodule Bit X) :
    Y →ₗ[Bit] (A →ₗ[Bit] Bit) :=
  A.subtype.dualMap.comp E

theorem projectedEval_surjective (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (hE : Function.Surjective E) (A : Submodule Bit X) :
    Function.Surjective (projectedEval E A) :=
  (LinearMap.dualMap_surjective_of_injective A.injective_subtype).comp hE

def RelativeOrdinary (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) (U : Submodule Bit (A × Y)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ z : X × Y,
    mixed (completed f E) (a.1.val,a.2) (b.1.val,b.2) z = 0

def RelaxedProjection (f : X → Bit) (A : Submodule Bit X) : Prop :=
  ∀ a b : A, ∀ z : X, mixed f a.val b.val z = mixed f a.val b.val 0

theorem relativeOrdinary_relaxes (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) (U : Submodule Bit (A × Y))
    (h : RelativeOrdinary f E A U)
    (hs : ∀ x : A, ∃ y : Y, (x,y) ∈ U) : RelaxedProjection f A := by
  intro a b z
  obtain ⟨y,hy⟩ := hs a
  obtain ⟨t,ht⟩ := hs b
  have hz := h (a,y) hy (b,t) ht (z,0)
  have hz₀ := h (a,y) hy (b,t) ht (0,0)
  simp only [mixed_completed] at hz hz₀
  exact add_right_cancel (add_right_cancel (hz.trans hz₀.symm))

theorem mixed_restriction (f : X → Bit) (A : Submodule Bit X) (a b z : A) :
    mixed (fun x : A => f x.val) a b z = mixed f a.val b.val z.val := rfl

theorem relativeOrdinary_iff_of_relaxed (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (A : Submodule Bit X)
    (U : Submodule Bit (A × Y)) (hf : RelaxedProjection f A) :
    RelativeOrdinary f E A U ↔ OrdinaryOn (fun x : A => f x.val) (projectedEval E A) U := by
  constructor
  · intro h a ha b hb z
    have hh := h a ha b hb (z.1.val,z.2)
    rw [mixed_completed] at hh ⊢
    rw [mixed_restriction]
    exact hh
  · intro h a ha b hb z
    have hh := h a ha b hb (0,z.2)
    rw [mixed_completed, mixed_restriction] at hh
    rw [mixed_completed]
    change mixed f a.1.val b.1.val z.1 + E b.2 a.1.val + E a.2 b.1.val = 0
    rw [hf]
    exact hh

/-- Bijection of evaluation sections with genuine ambient-ordinary
subspaces over an already fixed relaxed projection. The tests in the RHS
are over the larger ambient X × Y, not merely the restricted phase space. -/
noncomputable def relativeHalfEquiv [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (A : Submodule Bit X) (hf : RelaxedProjection f A) :
    {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} ≃
      {U : Submodule Bit (A × Y) // RelativeOrdinary f E A U ∧
        Module.finrank Bit U = Module.finrank Bit Y ∧
        (∀ x : A, ∃ y : Y, (x,y) ∈ U)} :=
  (ordinaryHalfFullProjectionEquiv (fun x : A => f x.val) (projectedEval E A)
    (projectedEval_surjective E hE A)).trans
  { toFun := fun U => ⟨U.val, (relativeOrdinary_iff_of_relaxed f E A U.val hf).mpr U.property.1,
      U.property.2⟩
    invFun := fun U => ⟨U.val, (relativeOrdinary_iff_of_relaxed f E A U.val hf).mp U.property.1,
      U.property.2⟩
    left_inv := fun U => by apply Subtype.ext; rfl
    right_inv := fun U => by apply Subtype.ext; rfl }

def ambientIncl (A : Submodule Bit X) : (A × Y) →ₗ[Bit] (X × Y) :=
  A.subtype.prodMap (LinearMap.id : Y →ₗ[Bit] Y)

theorem ambientIncl_injective (A : Submodule Bit X) :
    Function.Injective (ambientIncl (Y := Y) A) := by
  intro a b h
  change ((a.1.val,a.2) : X × Y) = (b.1.val,b.2) at h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : X × Y => z.2) h)

theorem ambient_map_comap_of_projection (A : Submodule Bit X)
    (U : Submodule Bit (X × Y))
    (hA : U.map (LinearMap.fst Bit X Y) = A) :
    (U.comap (ambientIncl A)).map (ambientIncl A) = U := by
  apply Submodule.map_comap_eq_self
  intro z hz
  have hx : z.1 ∈ A := hA ▸ (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
  exact ⟨(⟨z.1,hx⟩,z.2), Prod.eta z⟩

theorem ambient_projection_of_full (A : Submodule Bit X) (U : Submodule Bit (A × Y))
    (hs : ∀ x : A, ∃ y : Y, (x,y) ∈ U) :
    (U.map (ambientIncl A)).map (LinearMap.fst Bit X Y) = A := by
  ext x
  constructor
  · rintro ⟨z,⟨w,_,rfl⟩,rfl⟩
    exact w.1.property
  · intro hx
    obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
    exact ⟨(x,y),⟨(⟨x,hx⟩,y),hy,rfl⟩,rfl⟩

theorem ambient_comap_projection_full (A : Submodule Bit X) (U : Submodule Bit (X × Y))
    (hA : U.map (LinearMap.fst Bit X Y) = A) :
    ∀ x : A, ∃ y : Y, (x,y) ∈ U.comap (ambientIncl A) := by
  intro x
  have hx : x.val ∈ U.map (LinearMap.fst Bit X Y) := hA.symm ▸ x.property
  obtain ⟨z,hz,hzx⟩ := Submodule.mem_map.mp hx
  refine ⟨z.2,?_⟩
  change (x.val,z.2) ∈ U
  exact (Prod.ext hzx rfl : z = (x.val,z.2)) ▸ hz

theorem ambient_ordinary_map_iff (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) (U : Submodule Bit (A × Y)) :
    OrdinaryOn f E (U.map (ambientIncl A)) ↔ RelativeOrdinary f E A U := by
  constructor
  · intro h a ha b hb z
    exact h _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩) _
      (Submodule.mem_map.mpr ⟨b,hb,rfl⟩) z
  · intro h a ha b hb z
    obtain ⟨a',ha',rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Submodule.mem_map.mp hb
    exact h a' ha' b' hb' z

theorem ambient_map_finrank (A : Submodule Bit X) (U : Submodule Bit (A × Y)) :
    Module.finrank Bit (U.map (ambientIncl A)) = Module.finrank Bit U :=
  (U.equivMapOfInjective _ (ambientIncl_injective A)).finrank_eq.symm

def AmbientOrdinaryHalf (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) :=
  {U : Submodule Bit (X × Y) // OrdinaryOn f E U ∧
    Module.finrank Bit U = Module.finrank Bit Y ∧
    U.map (LinearMap.fst Bit X Y) = A}

noncomputable def ambientRelEquiv (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) :
    {U : Submodule Bit (A × Y) // RelativeOrdinary f E A U ∧
        Module.finrank Bit U = Module.finrank Bit Y ∧
        (∀ x : A, ∃ y : Y, (x,y) ∈ U)} ≃ AmbientOrdinaryHalf f E A where
  toFun U :=
    ⟨U.val.map (ambientIncl A), (ambient_ordinary_map_iff f E A U.val).2 U.property.1,
      (ambient_map_finrank A U.val).trans U.property.2.1,
      ambient_projection_of_full A U.val U.property.2.2⟩
  invFun U :=
    ⟨U.val.comap (ambientIncl A),
      (ambient_ordinary_map_iff f E A _).1 ((ambient_map_comap_of_projection A U.val U.property.2.2).symm ▸ U.property.1),
      (ambient_map_finrank A (U.val.comap (ambientIncl A))).symm.trans
        ((congrArg (fun S : Submodule Bit (X × Y) => Module.finrank Bit S)
          (ambient_map_comap_of_projection A U.val U.property.2.2)).trans U.property.2.1),
      ambient_comap_projection_full A U.val U.property.2.2⟩
  left_inv U := by
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective (ambientIncl_injective A) _
  right_inv U := by
    apply Subtype.ext
    exact ambient_map_comap_of_projection A U.val U.property.2.2

theorem ambientOrdinary_relaxes (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (A : Submodule Bit X) (U : AmbientOrdinaryHalf f E A) :
    RelaxedProjection f A := by
  let W := (ambientRelEquiv f E A).symm U
  exact relativeOrdinary_relaxes f E A W.val W.property.1 W.property.2.2

noncomputable def ambientHalfEquiv [FiniteDimensional Bit X] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (A : Submodule Bit X) (hf : RelaxedProjection f A) :
    {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} ≃
      AmbientOrdinaryHalf f E A :=
  (relativeHalfEquiv f E hE A hf).trans (ambientRelEquiv f E A)

#print axioms ambientHalfEquiv
#print axioms ambientOrdinary_relaxes
#print axioms relativeOrdinary_relaxes
#print axioms relativeHalfEquiv
end GuardedCubic.Completion
