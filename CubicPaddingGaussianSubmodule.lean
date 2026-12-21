module

public import CubicPaddingGraphFiber
public import GuardedCubicCompletionHalfRank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace CubicPadding
open GuardedCubic.Completion

variable {V : Type*} [AddCommGroup V] [Module Bit V]

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  exact (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) x

def zeroGraph (K : Submodule Bit V) : Submodule Bit (Bit × V) :=
  K.map (LinearMap.inr Bit Bit V)

theorem mem_zeroGraph (K : Submodule Bit V) (p : Bit × V) :
    p ∈ zeroGraph K ↔ p.1 = 0 ∧ p.2 ∈ K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  · rintro ⟨ha,hb⟩
    exact ⟨p.2,hb,Prod.ext ha.symm rfl⟩

theorem vertical_zeroGraph (K : Submodule Bit V) : verticalPart (zeroGraph K) = K := by
  ext y
  simp [mem_zeroGraph]

theorem zeroGraph_rank (K : Submodule Bit V) :
    Module.finrank Bit (zeroGraph K) = Module.finrank Bit K := by
  exact (K.equivMapOfInjective _ (LinearMap.inr_injective (R := Bit) (M := Bit) (M₂ := V))).finrank_eq.symm

theorem no_one_is_zeroGraph (U : Submodule Bit (Bit × V))
    (h : ¬ ∃ y : V, ((1 : Bit),y) ∈ U) : zeroGraph (verticalPart U) = U := by
  ext p
  rw [mem_zeroGraph,mem_verticalPart]
  constructor
  · rintro ⟨hp,hq⟩
    exact (Prod.ext hp.symm rfl : ((0 : Bit),p.2) = p) ▸ hq
  · intro hp
    have hp0 : p.1 = 0 := (bit_cases p.1).resolve_right (fun h1 =>
      h ⟨p.2,(Prod.ext h1 rfl : p = ((1 : Bit),p.2)) ▸ hp⟩)
    exact ⟨hp0,(Prod.ext hp0 rfl : p = ((0 : Bit),p.2)) ▸ hp⟩

theorem has_one_projects (U : Submodule Bit (Bit × V))
    (h : ∃ y : V, ((1 : Bit),y) ∈ U) : ∀ a : Bit, ∃ y, (a,y) ∈ U := by
  intro a
  rcases bit_cases a with rfl | rfl
  · exact ⟨0,U.zero_mem⟩
  · exact h

def graphOption (K : Submodule Bit V) (o : Option (GraphFiber (A := Bit) K)) :
    Submodule Bit (Bit × V) :=
  o.elim (zeroGraph K) Subtype.val

theorem graphOption_vertical (K : Submodule Bit V) (o : Option (GraphFiber (A := Bit) K)) :
    verticalPart (graphOption K o) = K := by
  cases o with
  | none => exact vertical_zeroGraph K
  | some W => ext y; exact W.property.2 y

noncomputable def submoduleSplit :
    (Σ K : Submodule Bit V, Option (GraphFiber (A := Bit) K)) ≃ Submodule Bit (Bit × V) :=
  Equiv.ofBijective (fun z => graphOption z.1 z.2) (by
    constructor
    · rintro ⟨K,o⟩ ⟨L,p⟩ h
      change graphOption K o = graphOption L p at h
      have hKL : K = L := (graphOption_vertical K o).symm.trans
        ((congrArg verticalPart h).trans (graphOption_vertical L p))
      subst L
      obtain rfl : o = p := by
        cases o with
        | none =>
          cases p with
          | none => rfl
          | some W =>
            obtain ⟨y,hy⟩ := W.property.1 1
            have hz : ((1 : Bit),y) ∈ zeroGraph K := by
              change ((1 : Bit),y) ∈ graphOption K none
              rw [h]
              exact hy
            exact False.elim (one_ne_zero ((mem_zeroGraph K _).mp hz).1)
        | some W =>
          cases p with
          | none =>
            obtain ⟨y,hy⟩ := W.property.1 1
            have hz : ((1 : Bit),y) ∈ zeroGraph K := by
              change ((1 : Bit),y) ∈ graphOption K none
              rw [← h]
              exact hy
            exact False.elim (one_ne_zero ((mem_zeroGraph K _).mp hz).1)
          | some W' => exact congrArg some (Subtype.ext h)
      rfl
    · intro U
      by_cases h : ∃ y : V, ((1 : Bit),y) ∈ U
      · exact ⟨⟨verticalPart U, some ⟨U,has_one_projects U h,fun y => (mem_verticalPart U y).symm⟩⟩,rfl⟩
      · exact ⟨⟨verticalPart U,none⟩,no_one_is_zeroGraph U h⟩ )

theorem graphFiber_rank [FiniteDimensional Bit V]
    (K : Submodule Bit V) (W : GraphFiber (A := Bit) K) :
    Module.finrank Bit W.val = Module.finrank Bit K + 1 := by
  have hK : verticalPart W.val = K := by ext y; exact W.property.2 y
  rw [← finrank_first_add_vertical W.val W.property.1, hK, CommSemiring.finrank_self, add_comm]

noncomputable section

local instance submoduleFintype {W : Type*} [AddCommGroup W]
    [Module Bit W] [Finite W] : Fintype (Submodule Bit W) := by
  let _ : Finite (Submodule Bit W) :=
    Finite.of_injective (fun S => (S : Set W)) SetLike.coe_injective
  exact Fintype.ofFinite _

local instance graphFiberFintype [Finite V] (K : Submodule Bit V) :
    Fintype (GraphFiber (A := Bit) K) := by
  classical
  unfold GraphFiber
  exact Fintype.ofFinite _

def triWeight (n : ℕ) : ℕ := 2 ^ (n*(n+1)/2)

theorem triWeight_succ (n : ℕ) : triWeight (n+1) = triWeight n * 2^(n+1) := by
  unfold triWeight
  have heq : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by ring
  rw [heq]
  have hdiv : (n*(n+1)+2*(n+1))/2 = n*(n+1)/2 + (n+1) := by omega
  rw [hdiv,pow_add]

noncomputable def submoduleWeightSum (W : Type*) [AddCommGroup W] [Module Bit W] [Finite W] : ℕ :=
  ∑ K : Submodule Bit W, triWeight (Module.finrank Bit K)

theorem graphOption_weight_sum [Finite V] [FiniteDimensional Bit V] (K : Submodule Bit V) :
    (∑ o : Option (GraphFiber (A := Bit) K), triWeight (Module.finrank Bit (graphOption K o))) =
      (1 + 2^(Module.finrank Bit V+1)) * triWeight (Module.finrank Bit K) := by
  rw [Fintype.sum_option]
  change triWeight (Module.finrank Bit (zeroGraph K)) +
      (∑ W : GraphFiber (A := Bit) K, triWeight (Module.finrank Bit W.val)) = _
  simp_rw [zeroGraph_rank,graphFiber_rank,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,padded_fiber_card,CommSemiring.finrank_self,one_mul,triWeight_succ]
  set k := Module.finrank Bit K
  set r := Module.finrank Bit V
  have hk : k ≤ r := Submodule.finrank_le K
  have hsum : (r-k)+(k+1)=r+1 := by omega
  rw [add_mul,one_mul,← hsum,pow_add]
  simp only [Nat.cast_id]
  ring

theorem submoduleWeightSum_succ [Finite V] [FiniteDimensional Bit V] :
    submoduleWeightSum (Bit × V) =
      (1 + 2^(Module.finrank Bit V+1)) * submoduleWeightSum V := by
  unfold submoduleWeightSum
  rw [← Fintype.sum_equiv (submoduleSplit (V := V))
    (fun a => triWeight (Module.finrank Bit (graphOption a.1 a.2)))
    (fun U => triWeight (Module.finrank Bit U)) (fun _ => rfl),
    Fintype.sum_sigma]
  simp_rw [graphOption_weight_sum, Finset.mul_sum]

theorem submoduleWeightSum_equiv {W : Type*} [AddCommGroup W] [Module Bit W]
    [Finite V] [Finite W] (e : V ≃ₗ[Bit] W) :
    submoduleWeightSum V = submoduleWeightSum W := by
  unfold submoduleWeightSum
  apply Fintype.sum_equiv (Submodule.orderIsoMapComap e).toEquiv
  intro K
  change triWeight (Module.finrank Bit K) = triWeight (Module.finrank Bit (K.map e.toLinearMap))
  exact congrArg triWeight (e.finrank_map_eq K).symm

theorem zero_space_weight (W : Type*) [AddCommGroup W] [Module Bit W] [Finite W]
    [Subsingleton W] : submoduleWeightSum W = 1 := by
  unfold submoduleWeightSum
  have h (K : Submodule Bit W) : K = ⊥ := Subsingleton.elim _ _
  calc
    (∑ K : Submodule Bit W, triWeight (Module.finrank Bit K)) =
        ∑ _ : Submodule Bit W, (1 : ℕ) := Finset.sum_congr rfl (fun K _ => by
          rw [h K,finrank_bot]
          rfl)
    _ = 1 := by simp

theorem submoduleWeightSum_fin (r : ℕ) :
    submoduleWeightSum (Fin r → Bit) = ∏ i ∈ Finset.range r, (1+2^(i+1)) := by
  induction r with
  | zero =>
    rw [zero_space_weight]
    simp
  | succ r ih =>
    let e : (Fin (r+1) → Bit) ≃ₗ[Bit] (Bit × (Fin r → Bit)) :=
      LinearEquiv.piCongrLeft Bit (fun _ ↦ Bit) (finSuccEquiv r) ≪≫ₗ .piOptionEquivProd _
    rw [submoduleWeightSum_equiv e,submoduleWeightSum_succ,Module.finrank_pi,Fintype.card_fin,ih,
      Finset.prod_range_succ,mul_comm]

/-- Public join with any caller's enumeration of the same finite submodule type. -/
theorem submoduleWeightSum_eq_sum (W : Type*) [AddCommGroup W] [Module Bit W] [Finite W]
    (enum : Fintype (Submodule Bit W)) :
    submoduleWeightSum W =
      ∑ K ∈ (@Finset.univ (Submodule Bit W) enum), 2 ^ (Module.finrank Bit K * (Module.finrank Bit K+1)/2) := by
  have he : enum = submoduleFintype := Subsingleton.elim _ _
  subst enum
  rfl

theorem submoduleWeightProduct (r : ℕ)
    (enum : Fintype (Submodule Bit (Fin r → Bit))) :
    (∑ K ∈ (@Finset.univ (Submodule Bit (Fin r → Bit)) enum),
      2 ^ (Module.finrank Bit K * (Module.finrank Bit K+1)/2)) =
      ∏ i ∈ Finset.range r, (1+2^(i+1)) := by
  rw [← submoduleWeightSum_eq_sum _ enum, submoduleWeightSum_fin]

#print axioms submoduleWeightProduct
#print axioms submoduleWeightSum_fin
#print axioms submoduleWeightSum_succ
#print axioms submoduleSplit
#print axioms graphFiber_rank
end
end CubicPadding
