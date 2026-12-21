module

public import GuardedCubicPaddedDot
public import CubicPaddingGaussianSubmodule

@[expose] public section

open scoped BigOperators

namespace GuardedCubic.Completion

/-- The literal half-dimensional ordinary padded completion has the exact
Gaussian weight times its old relaxed-subspace generating polynomial. -/
theorem card_paddedDot_product (ι : Type*) [Fintype ι] (r : ℕ)
    (f : (ι → Bit) → Bit) :
    Nat.card (CompletedOrdinary (padSource (Z := (Fin r → Bit)) f) (paddedDot ι (Fin r))) =
      (∏ i ∈ Finset.range r, (1+2^(i+1))) *
        ∑ A : RelaxedSubspace f,
          2^(triangle (Module.finrank Bit A.val) + Module.finrank Bit A.val * r) := by
  rw [card_paddedDot, Fintype.card_fin]
  have h : padFactor (Fin r → Bit) = ∏ i ∈ Finset.range r, (1+2^(i+1)) := by
    unfold padFactor triangle
    exact CubicPadding.submoduleWeightProduct r inferInstance
  rw [h]

#print axioms card_paddedDot_product
end GuardedCubic.Completion
