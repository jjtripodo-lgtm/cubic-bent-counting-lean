module

public import GuardedCubicPaddedCensus
public import GuardedCubicDotCompletion

@[expose] public section

open scoped BigOperators

namespace GuardedCubic.Completion

def paddedDot (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ((ι → Bit) × (κ → Bit)) →ₗ[Bit] (((ι → Bit) × (κ → Bit)) →ₗ[Bit] Bit) where
  toFun y :=
    ((dotEval ι y.1).comp (LinearMap.fst Bit (ι → Bit) (κ → Bit))) +
    ((dotEval κ y.2).comp (LinearMap.snd Bit (ι → Bit) (κ → Bit)))
  map_add' := by
    intro y z
    apply LinearMap.ext
    intro x
    change (dotEval ι (y.1+z.1)) x.1 + (dotEval κ (y.2+z.2)) x.2 =
      ((dotEval ι y.1) x.1 + (dotEval κ y.2) x.2) +
      ((dotEval ι z.1) x.1 + (dotEval κ z.2) x.2)
    simp only [map_add, LinearMap.add_apply]
    ac_rfl
  map_smul' := by
    intro c y
    apply LinearMap.ext
    intro x
    change (dotEval ι (c • y.1)) x.1 + (dotEval κ (c • y.2)) x.2 =
      c • ((dotEval ι y.1) x.1 + (dotEval κ y.2) x.2)
    simp only [map_smul, LinearMap.smul_apply, smul_add]

theorem paddedDot_surjective (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Function.Surjective (paddedDot ι κ) := by
  intro L
  obtain ⟨u,hu⟩ := dotEval_surjective ι
    (L.comp (LinearMap.inl Bit (ι → Bit) (κ → Bit)))
  obtain ⟨v,hv⟩ := dotEval_surjective κ
    (L.comp (LinearMap.inr Bit (ι → Bit) (κ → Bit)))
  refine ⟨(u,v),?_⟩
  apply LinearMap.ext
  intro x
  change dotEval ι u x.1 + dotEval κ v x.2 = L x
  rw [hu,hv]
  change L (x.1,0) + L (0,x.2) = L x
  rw [← map_add]
  congr 1
  ext <;> simp

/-- Literal ordinary half-dimensional count on the padded dot pairing,
factored through the weighted submodule sum of the padding space. -/
theorem card_paddedDot (ι κ : Type*) [Fintype ι] [Fintype κ] (f : (ι → Bit) → Bit) :
    Nat.card (CompletedOrdinary (padSource (Z := (κ → Bit)) f) (paddedDot ι κ)) =
      padFactor (κ → Bit) * ∑ A : RelaxedSubspace f,
        2^(triangle (Module.finrank Bit A.val) + Module.finrank Bit A.val * Fintype.card κ) := by
  simpa [Module.finrank_pi] using card_paddedOrdinary_factor f
    (paddedDot ι κ) (paddedDot_surjective ι κ)

#print axioms paddedDot_surjective
#print axioms card_paddedDot
end GuardedCubic.Completion
