module

public import CubicPaddingGraphFiber
public import GuardedCubicCompletionAmbient

@[expose] public section

namespace QuadraticCensus
open GuardedCubic.Completion CubicPadding
abbrev Bit := ZMod 2

variable {X R : Type*} [AddCommGroup X] [AddCommGroup R]
    [Module Bit X] [Module Bit R]

/-- Actual ambient subspaces with prescribed image and vertical intersection. -/
def RadicalLiftFiber (B : Submodule Bit X) (A : Submodule Bit R) :=
  {U : Submodule Bit (X × R) // U.map (LinearMap.fst Bit X R) = B ∧ verticalPart U = A}

theorem ambient_map_vertical (B : Submodule Bit X) (U : Submodule Bit (B × R)) :
    verticalPart (U.map (ambientIncl B)) = verticalPart U := by
  ext y
  simp only [mem_verticalPart]
  constructor
  · rintro ⟨q,hq,h⟩
    change ((q.1.val,q.2) : X × R) = (0,y) at h
    have he : q = (0,y) := Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : X × R => z.2) h)
    exact he ▸ hq
  · intro hy
    exact ⟨(0,y),hy,rfl⟩

theorem ambient_comap_vertical (B : Submodule Bit X) (U : Submodule Bit (X × R)) :
    verticalPart (U.comap (ambientIncl B)) = verticalPart U := by
  ext y
  rfl

noncomputable def ambientRadicalLiftEquiv (B : Submodule Bit X) (A : Submodule Bit R) :
    GraphFiber (A := B) A ≃ RadicalLiftFiber B A where
  toFun U := ⟨U.val.map (ambientIncl B), ambient_projection_of_full B U.val U.property.1, by
    rw [ambient_map_vertical]
    ext y
    exact U.property.2 y⟩
  invFun U := ⟨U.val.comap (ambientIncl B), ambient_comap_projection_full B U.val U.property.1, by
    intro y
    rw [← mem_verticalPart, ambient_comap_vertical, U.property.2]⟩
  left_inv U := by
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective (ambientIncl_injective B) _
  right_inv U := by
    apply Subtype.ext
    exact ambient_map_comap_of_projection B U.val U.property.1

noncomputable def radicalLiftEquiv (B : Submodule Bit X) (A : Submodule Bit R) :
    (B →ₗ[Bit] R ⧸ A) ≃ RadicalLiftFiber B A :=
  (graphEquiv (A := B) A).trans (ambientRadicalLiftEquiv B A)

theorem radicalLiftFiber_card [Finite X] [Finite R] (B : Submodule Bit X) (A : Submodule Bit R) :
    Nat.card (RadicalLiftFiber B A) =
      2 ^ (Module.finrank Bit B * (Module.finrank Bit R - Module.finrank Bit A)) :=
  (Nat.card_congr (radicalLiftEquiv B A).symm).trans (padded_choices (A := B) A)

theorem radicalLift_rank [FiniteDimensional Bit X] [FiniteDimensional Bit R]
    (B : Submodule Bit X) (A : Submodule Bit R) (U : RadicalLiftFiber B A) :
    Module.finrank Bit U.val = Module.finrank Bit B + Module.finrank Bit A := by
  let W := (ambientRadicalLiftEquiv B A).symm U
  have hV : verticalPart W.val = A := by
    ext y
    exact W.property.2 y
  have hh := finrank_first_add_vertical W.val W.property.1
  rw [hV] at hh
  have hU : W.val.map (ambientIncl B) = U.val :=
    congrArg Subtype.val ((ambientRadicalLiftEquiv B A).apply_symm_apply U)
  rw [← hU,ambient_map_finrank,hh]

def IsotropicOn {V : Type*} [AddCommGroup V] [Module Bit V]
    (C : V → V → Bit) (U : Submodule Bit V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, C u v = 0

theorem lift_isotropic_iff (C : X → X → Bit)
    (B : Submodule Bit X) (A : Submodule Bit R) (U : RadicalLiftFiber B A) :
    IsotropicOn (fun p q : X × R => C p.1 q.1) U.val ↔ IsotropicOn C B := by
  have hB := U.property.1
  constructor
  · intro h x hx y hy
    rw [← hB] at hx hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
    exact h p hp q hq
  · intro h p hp q hq
    have hp' : p.1 ∈ U.val.map (LinearMap.fst Bit X R) := ⟨p,hp,rfl⟩
    have hq' : q.1 ∈ U.val.map (LinearMap.fst Bit X R) := ⟨q,hq,rfl⟩
    rw [hB] at hp' hq'
    exact h p.1 hp' q.1 hq'

theorem isotropic_radicalLiftFiber_card [Finite X] [Finite R]
    (C : X → X → Bit) (B : Submodule Bit X) (hB : IsotropicOn C B)
    (A : Submodule Bit R) :
    Nat.card {U : RadicalLiftFiber B A // IsotropicOn (fun p q : X × R => C p.1 q.1) U.val} =
      2 ^ (Module.finrank Bit B * (Module.finrank Bit R - Module.finrank Bit A)) := by
  let e : {U : RadicalLiftFiber B A // IsotropicOn (fun p q : X × R => C p.1 q.1) U.val}
      ≃ RadicalLiftFiber B A :=
    { toFun := Subtype.val
      invFun U := ⟨U, (lift_isotropic_iff C B A U).2 hB⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans (radicalLiftFiber_card B A)

#print axioms isotropic_radicalLiftFiber_card
#print axioms radicalLiftEquiv
#print axioms radicalLiftFiber_card
#print axioms radicalLift_rank
end QuadraticCensus
