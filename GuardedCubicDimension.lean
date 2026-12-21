module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Module.Prod

@[expose] public section

namespace GuardedCubic.Dimension

abbrev Bit := ZMod 2
abbrev Block := Bit × Bit × Bit

variable {I : Type*}

def baseZero {A : Submodule Bit (I → Block)} (a : A) : Prop :=
  ∀ i, (a.val i).1 = 0

def active (A : Submodule Bit (I → Block)) (i : I) : Prop :=
  ∃ a : A, (a.val i).1 ≠ 0

def kernelHasY (A : Submodule Bit (I → Block)) (i : I) : Prop :=
  ∃ a : A, baseZero a ∧ (a.val i).2.1 ≠ 0

noncomputable def compressed (A : Submodule Bit (I → Block)) : A →ₗ[Bit] (I → Bit) := by
  classical
  let f := fun (a : A) (i : I) =>
    if active A i then (a.val i).1
    else if kernelHasY A i then (a.val i).2.1 else (a.val i).2.2
  exact { toFun := f
          map_add' := by
            intro a b
            funext i
            by_cases hi : active A i
            · simp [f, hi]
            by_cases hy : kernelHasY A i <;> simp [f, hi, hy]
          map_smul' := by
            intro c a
            funext i
            by_cases hi : active A i
            · simp [f, hi]
            by_cases hy : kernelHasY A i <;> simp [f, hi, hy] }

theorem compress_injective (A : Submodule Bit (I → Block))
    (hactive : ∀ i, active A i → ∀ a : A, baseZero a → (a.val i).2 = 0)
    (hline : ∀ i (a b : A), baseZero a → baseZero b →
       (a.val i).2 = 0 ∨ (b.val i).2 = 0 ∨ (a.val i).2 = (b.val i).2) :
    Function.Injective (compressed A) := by
  classical
  suffices hz : ∀ a : A, compressed A a = 0 → a = 0 by
    intro a b hab
    exact sub_eq_zero.mp (hz (a-b) (by rw [map_sub, hab, sub_self]))
  intro a ha
  have hrow := congrFun ha
  have hx : baseZero a := by
    intro i
    by_cases hi : active A i
    · simpa [compressed, hi] using hrow i
    · by_contra hn
      exact hi ⟨a, hn⟩
  have hyz (i) : (a.val i).2 = 0 := by
    by_cases hi : active A i
    · exact hactive i hi a hx
    by_cases hy : kernelHasY A i
    · have haz : (a.val i).2.1 = 0 := by
        simpa [compressed, hi, hy] using hrow i
      obtain ⟨b,hb,hne⟩ := hy
      rcases hline i a b hx hb with h | h | h
      · exact h
      · exact False.elim (hne (congrArg Prod.fst h))
      · exact False.elim (hne ((congrArg Prod.fst h).symm.trans haz))
    · have haz : (a.val i).2.2 = 0 := by
        simpa [compressed, hi, hy] using hrow i
      have hay : (a.val i).2.1 = 0 := by
        by_contra hn
        exact hy ⟨a,hx,hn⟩
      exact Prod.ext hay haz
  apply Subtype.ext
  funext i
  exact Prod.ext (hx i) (hyz i)

/-- A single scalar coordinate per block suffices to embed the subspace.
The assumptions are exactly the two kernel-projection consequences of the
guarded cubic coefficient tests. -/
theorem finrank_le_blocks [Fintype I] (A : Submodule Bit (I → Block))
    (hactive : ∀ i, active A i → ∀ a : A, baseZero a → (a.val i).2 = 0)
    (hline : ∀ i (a b : A), baseZero a → baseZero b →
       (a.val i).2 = 0 ∨ (b.val i).2 = 0 ∨ (a.val i).2 = (b.val i).2) :
    Module.finrank Bit A ≤ Fintype.card I := by
  rw [← Module.finrank_pi Bit]
  exact LinearMap.finrank_le_finrank_of_injective (compress_injective A hactive hline)

#print axioms compress_injective
#print axioms finrank_le_blocks
end GuardedCubic.Dimension
