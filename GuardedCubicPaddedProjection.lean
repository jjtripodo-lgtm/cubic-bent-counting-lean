module

public import CubicPaddingGraphFiber
public import GuardedCubicCompletionCensus

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion

variable {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
  [Module Bit X] [Module Bit Z]

def padSource (f : X → Bit) : X × Z → Bit := fun z => f z.1

omit [Module Bit X] [Module Bit Z] in
theorem pad_mixed (f : X → Bit) (u v z : X × Z) :
    mixed (padSource f) u v z = mixed f u.1 v.1 z.1 := rfl

theorem pad_relaxed_iff (f : X → Bit) (W : Submodule Bit (X × Z)) :
    RelaxedProjection (padSource f) W ↔
      RelaxedProjection f (W.map (LinearMap.fst Bit X Z)) := by
  constructor
  · intro h a b z
    obtain ⟨u, hu, hua⟩ := Submodule.mem_map.mp a.property
    obtain ⟨v, hv, hvb⟩ := Submodule.mem_map.mp b.property
    have h0 := h ⟨u, hu⟩ ⟨v, hv⟩ (z, 0)
    change mixed (padSource f) u v (z,0) = mixed (padSource f) u v 0 at h0
    rw [pad_mixed, pad_mixed] at h0
    change u.1 = a.val at hua
    change v.1 = b.val at hvb
    simpa only [hua, hvb, Prod.fst_zero] using h0
  · intro h u v z
    have hu : u.val.1 ∈ W.map (LinearMap.fst Bit X Z) :=
      Submodule.mem_map.mpr ⟨u.val,u.property,rfl⟩
    have hv : v.val.1 ∈ W.map (LinearMap.fst Bit X Z) :=
      Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩
    simpa only [pad_mixed, Prod.fst_zero] using h ⟨u.val.1,hu⟩ ⟨v.val.1,hv⟩ z.1

def paddingKernel (W : Submodule Bit (X × Z)) : Submodule Bit Z :=
  W.comap (LinearMap.inr Bit X Z)

def paddedGraphSigma (A : Submodule Bit X) :=
  Σ K : Submodule Bit Z, CubicPadding.GraphFiber (A := A) K

noncomputable def padProjectionFiberEquiv (f : X → Bit) (A : RelaxedSubspace f) :
    {W : RelaxedSubspace (padSource (Z := Z) f) //
      W.val.map (LinearMap.fst Bit X Z) = A.val} ≃ paddedGraphSigma (Z := Z) A.val where
  toFun W :=
    ⟨paddingKernel W.val.val,
      ⟨W.val.val.comap (ambientIncl A.val),
        ambient_comap_projection_full A.val W.val.val W.property,
        fun _ => Iff.rfl⟩⟩
  invFun K :=
    let V := K.2.val.map (ambientIncl A.val)
    have hA : V.map (LinearMap.fst Bit X Z) = A.val :=
      ambient_projection_of_full A.val K.2.val K.2.property.1
    ⟨⟨V,(pad_relaxed_iff f V).2 (hA.symm ▸ A.property)⟩, hA⟩
  left_inv W := by
    apply Subtype.ext
    apply Subtype.ext
    exact ambient_map_comap_of_projection A.val W.val.val W.property
  right_inv K := by
    have hk : paddingKernel (K.2.val.map (ambientIncl A.val)) = K.1 := by
      ext z
      change ((0 : X),z) ∈ K.2.val.map (ambientIncl A.val) ↔ z ∈ K.1
      constructor
      · rintro ⟨⟨a,y⟩, hw, he⟩
        change ((a.val,y) : X × Z) = (0,z) at he
        have ha : a = 0 := Subtype.ext (congrArg Prod.fst he)
        have hy : y = z := congrArg Prod.snd he
        subst a; subst y
        exact (K.2.property.2 z).1 hw
      · intro h
        exact ⟨(0,z),(K.2.property.2 z).2 h,rfl⟩
    apply Sigma.ext hk
    have hp (V : Submodule Bit (A.val × Z)) :
        ((∀ a : A.val, ∃ y : Z, (a,y) ∈ V) ∧
          (∀ y : Z, ((0:A.val),y) ∈ V ↔ y ∈ paddingKernel (K.2.val.map (ambientIncl A.val)))) ↔
        ((∀ a : A.val, ∃ y : Z, (a,y) ∈ V) ∧
          (∀ y : Z, ((0:A.val),y) ∈ V ↔ y ∈ K.1)) := by rw [hk]
    exact (Subtype.heq_iff_coe_eq hp).2
      (Submodule.comap_map_eq_of_injective (ambientIncl_injective A.val) K.2.val)

#print axioms pad_relaxed_iff
#print axioms padProjectionFiberEquiv
end GuardedCubic.Completion
