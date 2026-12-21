module

public import GuardedCubicCompletionCensus

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion
open GuardedCubic

def dotEval (ι : Type*) [Fintype ι] :
    (ι → Bit) →ₗ[Bit] ((ι → Bit) →ₗ[Bit] Bit) where
  toFun y := {
    toFun := fun x => ∑ i, x i * y i
    map_add' := by intro x z; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      change (∑ i, (c * x i) * y i) = c * ∑ i, x i * y i
      simp only [mul_assoc, Finset.mul_sum] }
  map_add' := by
    intro y z
    ext x
    change (∑ i, x i * (y i + z i)) = (∑ i, x i * y i) + ∑ i, x i * z i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c y
    ext x
    change (∑ i, x i * (c * y i)) = c * ∑ i, x i * y i
    simp only [mul_left_comm (x _), Finset.mul_sum]

theorem dotEval_surjective (ι : Type*) [Fintype ι] :
    Function.Surjective (dotEval ι) := by
  classical
  intro L
  refine ⟨fun i => L (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  change (∑ i, x i * L (Pi.single i 1)) = L x
  have hr : (∑ i, x i • Pi.single i (1 : Bit)) = x := by
    exact (Pi.basisFun Bit ι).sum_repr x
  calc
    (∑ i, x i * L (Pi.single i 1)) = L (∑ i, x i • Pi.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = L x := congrArg L hr

theorem card_dotCompletedOrdinary (ι : Type*) [Fintype ι] (f : (ι → Bit) → Bit) :
    Nat.card (CompletedOrdinary f (dotEval ι)) =
      ∑ A : RelaxedSubspace f,
        2 ^ (Module.finrank Bit A.val * (Module.finrank Bit A.val + 1)/2) :=
  card_completedOrdinary f (dotEval ι) (dotEval_surjective ι)

#print axioms card_dotCompletedOrdinary
#print axioms card_completedOrdinary
end GuardedCubic.Completion
