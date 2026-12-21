module

public import CubicWireWitness
public import CubicQuerySerialization

@[expose] public section

namespace CubicQuerySerialization
open scoped Classical
open GuardedCubic GuardedCubic.Completion GuardedCubic.Dimension

theorem d₂_transport {N : Nat} {X : Type*} [AddCommGroup X] [Module Bit X]
    (A : CubicANFWitness.V N ≃ₗ[Bit] X) (F : X → Bit) (u v x : CubicANFWitness.V N) :
    CubicANFWitness.d₂ (F ∘ A) u v x = mixed F (A u) (A v) (A x) := by
  have hn (a : Bit) : -a = a := neg_eq_of_add_eq_zero_right (bit_add_self a)
  simp only [CubicANFWitness.d₂, mixed, Function.comp_apply, map_add, sub_eq_add_neg, hn]

noncomputable def querySpacesEquiv {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) :
    CubicANFWitness.AcceptedSpace (queryANF (J:=J) T)
      (Module.finrank Bit ((I × Fin 3 → Bit) × (J → Bit))) ≃
      CompletedOrdinary (padSource (Z := J → Bit) (guardedCoordinateValue T)) (paddedDot (I × Fin 3) J) := by
  let A := queryInputEquiv (I × Fin 3) J
  let E := Submodule.orderIsoMapComap A
  let F := completed (padSource (Z := J → Bit) (guardedCoordinateValue T)) (paddedDot (I × Fin 3) J)
  have hcond (W : Submodule Bit _) :
      (∀ u ∈ W, ∀ v ∈ W, ∀ x,
        CubicANFWitness.d₂ (CubicANFWitness.evalANF (queryANF (J:=J) T)) u v x = 0) ↔
      OrdinaryOn (padSource (Z := J → Bit) (guardedCoordinateValue T))
        (paddedDot (I × Fin 3) J) (E W) := by
    rw [queryANF_eval_equiv]
    constructor
    · intro h u hu v hv x
      change u ∈ W.map A.toLinearMap at hu
      change v ∈ W.map A.toLinearMap at hv
      obtain ⟨u',hu',rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨v',hv',rfl⟩ := Submodule.mem_map.mp hv
      obtain ⟨x',rfl⟩ := A.surjective x
      change mixed F (A u') (A v') (A x') = 0
      rw [← d₂_transport A F]
      exact h _ hu' _ hv' _
    · intro h u hu v hv x
      change CubicANFWitness.d₂ (F ∘ A) u v x = 0
      rw [d₂_transport A]
      exact h (A u) (Submodule.mem_map_of_mem hu) (A v) (Submodule.mem_map_of_mem hv) (A x)
  refine Equiv.ofBijective (fun W => ⟨E W.val, (hcond W.val).mp W.property.2, ?_⟩)
    ⟨?_,?_⟩
  · exact (A.finrank_map_eq W.val).trans W.property.1
  · intro U V h
    apply Subtype.ext
    apply E.injective
    exact congrArg Subtype.val h
  · intro W
    let U := E.symm W.val
    have hU : E U = W.val := E.apply_symm_apply _
    have hr : Module.finrank Bit U = Module.finrank Bit (E U) :=
      (A.finrank_map_eq U).symm
    exact ⟨⟨U, hr.trans (hU ▸ W.property.2), (hcond U).mpr (hU ▸ W.property.1)⟩,
      Subtype.ext hU⟩

theorem wireQueryCount {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) :
    let p := queryANF (J:=J) T
    let k := Module.finrank Bit ((I × Fin 3 → Bit) × (J → Bit))
    Nat.card {l : List Bool // CubicANFWitness.wireVerify p k l = true} =
        Nat.card (CompletedOrdinary (padSource (Z := J → Bit) (guardedCoordinateValue T))
          (paddedDot (I × Fin 3) J)) := by
  exact Nat.card_congr ((CubicANFWitness.acceptedWiresEquiv _ _).trans (querySpacesEquiv T))

section Concrete
variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
local instance wireCloneOrder (V : Type*) [LinearOrder V] : LinearOrder (V × V) :=
  inferInstanceAs (LinearOrder (Lex (V × V)))

-- The finite witness proposition and both oracle transports are reducible definitions.
set_option maxHeartbeats 700000 in
theorem graphAnswer_from_serialized_count (G : V → V → Prop) [DecidableRel G]
    (hs : ∀ {i j}, G i j → G j i) (hirr : ∀ i, ¬ G i i) :
    let k := Module.finrank Bit ((Option (V × V) × Fin 3 → Bit) × (Fin (r V) → Bit))
    let query := graphQueryANF G
    let answer := Nat.card {l : List Bool // CubicANFWitness.wireVerify query k l = true}
    graphAnswer (Fintype.card V) (isolateSet (Finset.univ : Finset V) G).card answer =
      ((Finset.univ : Finset (Finset V)).filter (fun S => Independent G (fun v => v ∈ S))).card := by
  classical
  dsimp only
  unfold graphQueryANF
  rw [wireQueryCount]
  exact graphAnswer_one_count G hs hirr

omit [Nonempty V] in
theorem graphQuery_half_grade (G : V → V → Prop) [DecidableRel G] :
    n V / 2 = Module.finrank Bit ((Option (V × V) × Fin 3 → Bit) × (Fin (r V) → Bit)) := by
  rw [(graph_query_bounds G).1]
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, mul_comm]

theorem graphAnswer_from_half_serialized_count (G : V → V → Prop) [DecidableRel G]
    (hs : ∀ {i j}, G i j → G j i) (hirr : ∀ i, ¬ G i i) :
    graphAnswer (Fintype.card V) (isolateSet (Finset.univ : Finset V) G).card
      (Nat.card {l : List Bool // CubicANFWitness.wireVerify (graphQueryANF G) (n V / 2) l = true}) =
      ((Finset.univ : Finset (Finset V)).filter (fun S => Independent G (fun v => v ∈ S))).card := by
  rw [graphQuery_half_grade G]
  exact graphAnswer_from_serialized_count G hs hirr

end Concrete

#print axioms querySpacesEquiv
#print axioms wireQueryCount
#print axioms graphAnswer_from_half_serialized_count
end CubicQuerySerialization
