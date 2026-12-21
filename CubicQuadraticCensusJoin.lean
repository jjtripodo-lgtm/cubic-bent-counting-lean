module

public import QuadraticRadicalLift
public import CubicQuadraticRadicalSplit

@[expose] public section

namespace QuadraticCensus
open GuardedCubic.Completion
open scoped BigOperators

section Assemble
variable {X R : Type*} [AddCommGroup X] [AddCommGroup R]
  [Module Bit X] [Module Bit R] [FiniteDimensional Bit X] [FiniteDimensional Bit R]

abbrev Grade (V : Type*) [AddCommGroup V] [Module Bit V] (k : ℕ) :=
  {U : Submodule Bit V // Module.finrank Bit U = k}

abbrev IsoGrade (C : X → X → Bit) (k : ℕ) :=
  {U : Submodule Bit X // Module.finrank Bit U = k ∧ IsotropicOn C U}

abbrev GradeLiftData (C : X → X → Bit) (k : ℕ) :=
  Σ a : Fin (k+1), Σ B : IsoGrade C (k-a.val), Σ A : Grade R a.val, RadicalLiftFiber B.1 A.1

def gradeLiftMap (C : X → X → Bit) (k : ℕ) :
    GradeLiftData (R := R) C k → IsoGrade (fun p q : X × R => C p.1 q.1) k
  | ⟨a,B,A,U⟩ =>
    ⟨U.val, by
      rw [radicalLift_rank B.val A.val U,B.property.1,A.property]
      exact Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt),
      (lift_isotropic_iff C B.val A.val U).mpr B.property.2⟩

theorem gradeLiftMap_injective (C : X → X → Bit) (k : ℕ) :
    Function.Injective (gradeLiftMap (R := R) C k) := by
  rintro ⟨a,B,A,U⟩ ⟨a',B',A',U'⟩ h
  have hU : U.val = U'.val := congrArg Subtype.val h
  have hA := U.property.2.symm.trans ((congrArg verticalPart hU).trans U'.property.2)
  have hB := U.property.1.symm.trans ((congrArg (fun W => W.map (LinearMap.fst Bit X R)) hU).trans U'.property.1)
  have ha : a = a' := Fin.ext (A.property.symm.trans
    ((congrArg (fun W : Submodule Bit R => Module.finrank Bit W) hA).trans A'.property))
  subst a'
  have hA' : A = A' := Subtype.ext hA
  have hB' : B = B' := Subtype.ext hB
  subst A'
  subst B'
  exact congrArg (fun T => (⟨a,B,A,T⟩ : GradeLiftData (R := R) C k)) (Subtype.ext hU : U = U')

theorem gradeLiftMap_surjective (C : X → X → Bit) (k : ℕ) :
    Function.Surjective (gradeLiftMap (R := R) C k) := by
  intro W
  let A := verticalPart W.val
  let B := W.val.map (LinearMap.fst Bit X R)
  let U : RadicalLiftFiber B A := ⟨W.val,rfl,rfl⟩
  have hr := radicalLift_rank B A U
  have hh : Module.finrank Bit B + Module.finrank Bit A = k :=
    hr.symm.trans W.property.1
  let a : Fin (k+1) := ⟨Module.finrank Bit A, by omega⟩
  have hb : Module.finrank Bit B = k - a.val := by dsimp [a]; omega
  have hB : IsotropicOn C B := (lift_isotropic_iff C B A U).mp W.property.2
  exact ⟨⟨a,⟨B,hb,hB⟩,⟨A,rfl⟩,U⟩,Subtype.ext rfl⟩

noncomputable def gradeLiftEquiv (C : X → X → Bit) (k : ℕ) :
    GradeLiftData (R := R) C k ≃ IsoGrade (fun p q : X × R => C p.1 q.1) k :=
  Equiv.ofBijective (gradeLiftMap C k) ⟨gradeLiftMap_injective C k,gradeLiftMap_surjective C k⟩

variable [Finite X] [Finite R]

theorem gradeLift_count (C : X → X → Bit) (k : ℕ) :
    Nat.card (IsoGrade (fun p q : X × R => C p.1 q.1) k) =
      ∑ a : Fin (k+1), Nat.card (IsoGrade C (k-a.val)) * Nat.card (Grade R a.val) *
        2^((k-a.val)*(Module.finrank Bit R-a.val)) := by
  classical
  let _ : Finite (Submodule Bit X) := Finite.of_injective (fun W => (W : Set X)) SetLike.coe_injective
  let _ : Finite (Submodule Bit R) := Finite.of_injective (fun W => (W : Set R)) SetLike.coe_injective
  let _ : Finite (Submodule Bit (X × R)) :=
    Finite.of_injective (fun W => (W : Set (X × R))) SetLike.coe_injective
  let _ (a : Fin (k+1)) : Fintype (IsoGrade C (k-a.val)) := Fintype.ofFinite _
  let _ (a : Fin (k+1)) : Fintype (Grade R a.val) := Fintype.ofFinite _
  let _ (a : Fin (k+1)) (B : IsoGrade C (k-a.val)) (A : Grade R a.val) :
      Fintype (RadicalLiftFiber B.val A.val) := by
    unfold RadicalLiftFiber
    exact Fintype.ofFinite _
  rw [Nat.card_congr (gradeLiftEquiv C k).symm]
  simp only [GradeLiftData, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have h (B : IsoGrade C (k-a.val)) (A : Grade R a.val) :
      Fintype.card (RadicalLiftFiber B.val A.val) =
        2^((k-a.val)*(Module.finrank Bit R-a.val)) := by
    rw [← Nat.card_eq_fintype_card,radicalLiftFiber_card,B.property.1,A.property]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  rfl

end Assemble

#print axioms gradeLift_count
end QuadraticCensus
