module

public import CubicPaddingGaussianSubmodule
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open scoped BigOperators
namespace QuadraticCensus
open CubicPadding
local notation "Bit" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module Bit V]

def RadicalGrade (V : Type*) [AddCommGroup V] [Module Bit V] (k : ℕ) :=
  {K : Submodule Bit V // Module.finrank Bit K = k}

instance radicalGradeFinite [Finite V] (k : ℕ) : Finite (RadicalGrade V k) := by
  let _ : Finite (Submodule Bit V) :=
    Finite.of_injective (fun S => (S : Set V)) SetLike.coe_injective
  unfold RadicalGrade
  infer_instance

noncomputable instance radicalGradeFintype [Finite V] (k : ℕ) : Fintype (RadicalGrade V k) :=
  Fintype.ofFinite _

instance gradeGraphFiberFinite [Finite V] (K : Submodule Bit V) :
    Finite (GraphFiber (A:=Bit) K) := by
  let _ : Finite (Submodule Bit (Bit × V)) :=
    Finite.of_injective (fun S => (S : Set (Bit × V))) SetLike.coe_injective
  unfold GraphFiber
  infer_instance

def liftGradeTag (k : ℕ) :
    (RadicalGrade V (k+1) ⊕ (Σ K : RadicalGrade V k, GraphFiber (A:=Bit) K.val)) →
      (Σ K : Submodule Bit V, Option (GraphFiber (A:=Bit) K)) 
  | Sum.inl K => ⟨K.val,none⟩
  | Sum.inr p => ⟨p.1.val,some p.2⟩

theorem liftGradeTag_injective (k : ℕ) :
    Function.Injective (liftGradeTag (V:=V) k) := by
  intro a b h
  rcases a with K | ⟨K,t⟩ <;> rcases b with L | ⟨L,s⟩
  · exact congrArg Sum.inl (Subtype.ext (congrArg Sigma.fst h))
  · have hh : K.val = L.val := congrArg Sigma.fst h
    have he : Module.finrank Bit K.val = Module.finrank Bit L.val := congrArg (fun S : Submodule Bit V => Module.finrank Bit S) hh
    have hk := K.property
    have hl := L.property
    omega
  · have hh : K.val = L.val := congrArg Sigma.fst h
    have he : Module.finrank Bit K.val = Module.finrank Bit L.val := congrArg (fun S : Submodule Bit V => Module.finrank Bit S) hh
    have hk := K.property
    have hl := L.property
    omega
  · have hh : K = L := Subtype.ext (congrArg Sigma.fst h)
    subst L
    have he : (some t : Option (GraphFiber (A:=Bit) K.val)) = some s := by simpa [liftGradeTag] using h
    rw [Option.some.inj he]

/-- One-axis q-Pascal split, retaining the actual fixed-kernel graph fibers. -/
noncomputable def radicalGradeSuccEquiv [FiniteDimensional Bit V] (k : ℕ) :
    (RadicalGrade V (k+1) ⊕ (Σ K : RadicalGrade V k, GraphFiber (A:=Bit) K.val)) ≃
      RadicalGrade (Bit × V) (k+1) :=
  Equiv.ofBijective (fun u =>
    ⟨submoduleSplit (liftGradeTag k u), by
      rcases u with K | ⟨K,U⟩
      · exact (zeroGraph_rank K.val).trans K.property
      · exact (graphFiber_rank K.val U).trans (congrArg (·+1) K.property)⟩) (by
    constructor
    · intro u v h
      exact liftGradeTag_injective k (submoduleSplit.injective (congrArg Subtype.val h))
    · intro U
      obtain ⟨⟨K, o⟩, h⟩ := (submoduleSplit (V:=V)).surjective U.val
      cases o with
      | none =>
        change zeroGraph K = U.val at h
        have hr : Module.finrank Bit K = k+1 := (zeroGraph_rank K).symm.trans
          ((congrArg (fun S : Submodule Bit (Bit × V) => Module.finrank Bit S) h).trans U.property)
        exact ⟨Sum.inl ⟨K,hr⟩,Subtype.ext h⟩
      | some W =>
        change W.val = U.val at h
        have hr : Module.finrank Bit K + 1 = k+1 := (graphFiber_rank K W).symm.trans
          ((congrArg (fun S : Submodule Bit (Bit × V) => Module.finrank Bit S) h).trans U.property)
        exact ⟨Sum.inr ⟨⟨K,Nat.add_right_cancel hr⟩,W⟩,Subtype.ext h⟩ )

theorem radicalGrade_succ_card [Finite V] [FiniteDimensional Bit V] (k : ℕ) :
    Nat.card (RadicalGrade (Bit × V) (k+1)) =
      Nat.card (RadicalGrade V (k+1)) +
      2^(Module.finrank Bit V-k) * Nat.card (RadicalGrade V k) := by
  rw [Nat.card_congr (radicalGradeSuccEquiv (V:=V) k).symm, Nat.card_sum, Nat.card_sigma]
  have h (K : RadicalGrade V k) :
      Nat.card (GraphFiber (A:=Bit) K.val) = 2^(Module.finrank Bit V-k) := by
    rw [padded_fiber_card, CommSemiring.finrank_self, one_mul, K.property]
  simp only [h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]
  rw [mul_comm]
  rfl

theorem radicalGrade_card_equiv {W : Type*} [AddCommGroup W] [Module Bit W]
    (e : V ≃ₗ[Bit] W) (k : ℕ) :
    Nat.card (RadicalGrade V k) = Nat.card (RadicalGrade W k) := by
  apply Nat.card_congr
  exact ((Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv
    (fun K => by
      change Module.finrank Bit K = k ↔ Module.finrank Bit (K.map e.toLinearMap) = k
      rw [e.finrank_map_eq K]))

theorem radicalGrade_zero_card [FiniteDimensional Bit V] :
    Nat.card (RadicalGrade V 0) = 1 := by
  let e : RadicalGrade V 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⊥,finrank_bot Bit V⟩
      left_inv U := by
        apply Subtype.ext
        exact (Submodule.finrank_eq_zero.mp U.property).symm
      right_inv _ := rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

theorem radicalGrade_card_fin_zero_succ (k : ℕ) :
    Nat.card (RadicalGrade (Fin 0 → Bit) (k+1)) = 0 := by
  let _ : IsEmpty (RadicalGrade (Fin 0 → Bit) (k+1)) := ⟨fun U => by
    have h := Submodule.finrank_le U.val
    rw [U.property,Module.finrank_pi,Fintype.card_fin] at h
    omega⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_isEmpty

def gaussRank : ℕ → ℕ → ℕ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => gaussRank n (k+1) + 2^(n-k)*gaussRank n k

theorem radicalGrade_card_fin (n k : ℕ) :
    Nat.card (RadicalGrade (Fin n → Bit) k) = gaussRank n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact radicalGrade_zero_card
    | succ k => exact radicalGrade_card_fin_zero_succ k
  | succ n ih =>
    cases k with
    | zero => exact radicalGrade_zero_card
    | succ k =>
      let e : (Fin (n+1) → Bit) ≃ₗ[Bit] (Bit × (Fin n → Bit)) :=
        LinearEquiv.piCongrLeft Bit (fun _ ↦ Bit) (finSuccEquiv n) ≪≫ₗ .piOptionEquivProd _
      rw [radicalGrade_card_equiv e, radicalGrade_succ_card, Module.finrank_pi,Fintype.card_fin,ih,ih]
      rfl

theorem radicalGrade_card [FiniteDimensional Bit V] (k : ℕ) :
    Nat.card (RadicalGrade V k) = gaussRank (Module.finrank Bit V) k := by
  classical
  exact (radicalGrade_card_equiv (Module.finBasis Bit V).equivFun k).trans
    (radicalGrade_card_fin _ k)

#print axioms radicalGrade_card
#print axioms radicalGradeSuccEquiv
#print axioms radicalGrade_succ_card
end QuadraticCensus
