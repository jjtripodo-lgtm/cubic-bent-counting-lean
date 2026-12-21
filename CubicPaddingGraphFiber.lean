module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CubicPadding
abbrev Bit := ZMod 2
variable {A Y : Type*} [AddCommGroup A] [Module Bit A]
  [AddCommGroup Y] [Module Bit Y]

def defect (K : Submodule Bit Y) (t : A →ₗ[Bit] Y ⧸ K) :
    A × Y →ₗ[Bit] Y ⧸ K :=
  K.mkQ.comp (LinearMap.snd Bit A Y) - t.comp (LinearMap.fst Bit A Y)

def graph (K : Submodule Bit Y) (t : A →ₗ[Bit] Y ⧸ K) :
    Submodule Bit (A × Y) := LinearMap.ker (defect K t)

theorem mem_graph (K : Submodule Bit Y) (t : A →ₗ[Bit] Y ⧸ K) (a : A) (y : Y) :
    (a,y) ∈ graph K t ↔ K.mkQ y = t a := by
  change K.mkQ y - t a = 0 ↔ _
  exact sub_eq_zero

theorem graph_projects (K : Submodule Bit Y) (t : A →ₗ[Bit] Y ⧸ K) (a : A) :
    ∃ y, (a,y) ∈ graph K t := by
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective K (t a)
  exact ⟨y,(mem_graph K t a y).2 hy⟩

theorem graph_kernel (K : Submodule Bit Y) (t : A →ₗ[Bit] Y ⧸ K) (y : Y) :
    ((0:A),y) ∈ graph K t ↔ y ∈ K := by
  rw [mem_graph, map_zero]
  exact Submodule.Quotient.mk_eq_zero (p := K)

theorem graph_injective (K : Submodule Bit Y) :
    Function.Injective (graph (A := A) K) := by
  intro t u e
  ext a
  obtain ⟨y,hy⟩ := graph_projects K t a
  have hu : (a,y) ∈ graph K u := e ▸ hy
  exact ((mem_graph K t a y).1 hy).symm.trans ((mem_graph K u a y).1 hu)

theorem graph_surjective (K : Submodule Bit Y) (W : Submodule Bit (A × Y))
    (hproj : ∀ a : A, ∃ y, (a,y) ∈ W)
    (hker : ∀ y : Y, ((0:A),y) ∈ W ↔ y ∈ K) :
    ∃ t : A →ₗ[Bit] Y ⧸ K, graph K t = W := by
  classical
  have eqfiber (a : A) (y z : Y) (hy : (a,y) ∈ W) (hz : (a,z) ∈ W) :
      K.mkQ y = K.mkQ z := by
    have hd := W.sub_mem hy hz
    change (a-a,y-z) ∈ W at hd
    rw [sub_self] at hd
    have hq : K.mkQ (y-z) = 0 := (Submodule.Quotient.mk_eq_zero (p := K)).mpr ((hker _).1 hd)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hq)
  choose f hf using hproj
  let t : A →ₗ[Bit] Y ⧸ K :=
    { toFun := fun a => K.mkQ (f a)
      map_add' := fun a b => (eqfiber _ _ _ (hf (a+b)) (W.add_mem (hf a) (hf b))).trans (map_add _ _ _)
      map_smul' := fun c a => (eqfiber _ _ _ (hf (c • a)) (W.smul_mem c (hf a))).trans (map_smul _ _ _) }
  refine ⟨t, ?_⟩
  ext p
  rcases p with ⟨a,y⟩
  rw [mem_graph]
  change K.mkQ y = K.mkQ (f a) ↔ _
  constructor
  · intro h
    have hq : K.mkQ (y-f a) = 0 := by rw [map_sub, h, sub_self]
    have hz := (hker _).2 ((Submodule.Quotient.mk_eq_zero (p := K)).mp hq)
    have ha := W.add_mem hz (hf a)
    change (0+a, y-f a+f a) ∈ W at ha
    simpa only [zero_add, sub_add_cancel] using ha
  · intro h
    exact eqfiber _ _ _ h (hf a)

theorem padded_choices [Finite A] [Finite Y] (K : Submodule Bit Y) :
    Nat.card (A →ₗ[Bit] Y ⧸ K) =
      2 ^ (Module.finrank Bit A * (Module.finrank Bit Y - Module.finrank Bit K)) := by
  have : Finite (Y ⧸ K) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective K)
  have : Finite (A →ₗ[Bit] Y ⧸ K) :=
    Finite.of_injective (fun f : A →ₗ[Bit] Y ⧸ K => (f : A → Y ⧸ K)) DFunLike.coe_injective
  let : Fintype (A →ₗ[Bit] Y ⧸ K) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Bit),
    Module.finrank_linearMap, ZMod.card]
  congr 2
  exact Nat.eq_sub_of_add_eq (Submodule.finrank_quotient_add_finrank K)

def GraphFiber (K : Submodule Bit Y) : Type _ :=
  {W : Submodule Bit (A × Y) //
    (∀ a : A, ∃ y, (a,y) ∈ W) ∧
    (∀ y : Y, ((0:A),y) ∈ W ↔ y ∈ K)}

noncomputable def graphEquiv (K : Submodule Bit Y) :
    (A →ₗ[Bit] Y ⧸ K) ≃ GraphFiber (A := A) K :=
  Equiv.ofBijective (fun t => ⟨graph K t, graph_projects K t, graph_kernel K t⟩)
    ⟨fun _ _ e => graph_injective K (congrArg Subtype.val e),
      fun W => by
        obtain ⟨t,ht⟩ := graph_surjective K W.val W.property.1 W.property.2
        exact ⟨t, Subtype.ext ht⟩⟩

theorem padded_fiber_card [Finite A] [Finite Y] (K : Submodule Bit Y) :
    Nat.card (GraphFiber (A := A) K) =
      2 ^ (Module.finrank Bit A * (Module.finrank Bit Y - Module.finrank Bit K)) :=
  (Nat.card_congr (graphEquiv K).symm).trans (padded_choices K)

#print axioms graphEquiv
#print axioms padded_fiber_card
#print axioms graph_projects
#print axioms graph_kernel
#print axioms graph_injective
#print axioms graph_surjective
#print axioms padded_choices
end CubicPadding
