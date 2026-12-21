module

public import CubicGraphOneAnswer
public import CubicANFWitness
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open scoped BigOperators Classical
namespace CubicQuerySerialization
open GuardedCubic.Dimension GuardedCubic.Completion

abbrev Bit := ZMod 2
abbrev Var (I J : Type*) := Sum (Sum I J) (Sum I J)
abbrev QTerm (K : Type*) := Option K × Option K × Option K

def qfactor {K : Type*} (i : Option K) (x : K → Bit) : Bit :=
  i.elim 1 x

def qeval {K : Type*} (t : QTerm K) (x : K → Bit) : Bit :=
  qfactor t.1 x * qfactor t.2.1 x * qfactor t.2.2 x

def tri {K : Type*} (i j k : K) : QTerm K := (some i,some j,some k)
def pair {K : Type*} (i j : K) : QTerm K := (some i,some j,none)

def ll {I J : Type*} (i : I) : Var I J := Sum.inl (Sum.inl i)
def lr {I J : Type*} (j : J) : Var I J := Sum.inl (Sum.inr j)
def rl {I J : Type*} (i : I) : Var I J := Sum.inr (Sum.inl i)
def rr {I J : Type*} (j : J) : Var I J := Sum.inr (Sum.inr j)

noncomputable def queryTerms {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) : List (QTerm (Var (I × Fin 3) J)) :=
  (Finset.univ : Finset I).toList.map (fun i => tri (ll (i,0)) (ll (i,1)) (ll (i,2))) ++
  T.toList.map (fun t => tri (ll (t.1,0)) (ll (t.2.1,0)) (ll (t.2.2,0))) ++
  (Finset.univ : Finset (I × Fin 3)).toList.map (fun i => pair (ll i) (rl i)) ++
  (Finset.univ : Finset J).toList.map (fun j => pair (lr j) (rr j))

theorem sum_map_finset_list {K R : Type*} [AddCommMonoid R] (S : Finset K) (f : K → R) :
    (S.toList.map f).sum = ∑ i ∈ S, f i := by
  classical
  conv_rhs => rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

def splitAssignment {I J : Type*} (x : Var I J → Bit) :
    ((I → Bit) × (J → Bit)) × ((I → Bit) × (J → Bit)) :=
  ((x ∘ ll,x ∘ lr),(x ∘ rl,x ∘ rr))

theorem qeval_queryTerms {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) (x : Var (I × Fin 3) J → Bit) :
    ((queryTerms (J:=J) T).map (fun t => qeval t x)).sum =
      completed (padSource (Z := (J → Bit)) (guardedCoordinateValue T))
        (paddedDot (I × Fin 3) J) (splitAssignment x) := by
  simp only [queryTerms, List.map_append, List.map_map, List.sum_append, Function.comp_apply,
    sum_map_finset_list, qeval, tri, pair, qfactor, Option.elim_some, Option.elim_none, mul_one]
  simp only [completed,padSource,guardedCoordinateValue,paddedDot,splitAssignment,dotEval,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,Function.comp_apply]
  ac_rfl

theorem queryTerms_length {I J : Type*} [Fintype I] [Fintype J] (T : Finset (I × I × I)) :
    (queryTerms (J:=J) T).length =
      Fintype.card I + T.card + 3*Fintype.card I + Fintype.card J := by
  simp [queryTerms,Fintype.card_prod,Nat.mul_comm,add_assoc]

def reindexTerm {K L : Type*} (e : K → L) (t : QTerm K) : QTerm L :=
  (t.1.map e,t.2.1.map e,t.2.2.map e)

theorem eval_reindexTerm {K : Type*} {n : ℕ} (e : K → Fin n) (t : QTerm K)
    (x : Fin n → Bit) :
    CubicANFWitness.evalTerm (reindexTerm e t) x = qeval t (x ∘ e) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

noncomputable def queryANF {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) :
    List (CubicANFWitness.Term (Fintype.card (Var (I × Fin 3) J))) :=
  (queryTerms (J:=J) T).map (reindexTerm (Fintype.equivFin _))

theorem queryANF_eval {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) (x : Fin (Fintype.card (Var (I × Fin 3) J)) → Bit) :
    CubicANFWitness.evalANF (queryANF (J:=J) T) x =
      completed (padSource (Z := (J → Bit)) (guardedCoordinateValue T))
        (paddedDot (I × Fin 3) J) (splitAssignment (x ∘ Fintype.equivFin _)) := by
  simp only [CubicANFWitness.evalANF,queryANF,List.map_map,Function.comp_def,eval_reindexTerm]
  exact qeval_queryTerms T _

theorem queryANF_length {I J : Type*} [Fintype I] [Fintype J] (T : Finset (I × I × I)) :
    (queryANF (J:=J) T).length =
      Fintype.card I + T.card + 3*Fintype.card I + Fintype.card J := by
  simpa [queryANF] using queryTerms_length (J:=J) T

def addressCode (n : ℕ) (i : Option (Fin n)) : ℕ := i.elim n Fin.val

theorem addressCode_le (n : ℕ) (i : Option (Fin n)) : addressCode n i ≤ n := by
  cases i
  · exact le_rfl
  · exact Nat.le_of_lt (Fin.isLt _)

theorem addressCode_inj (n : ℕ) : Function.Injective (addressCode n) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact False.elim ((Nat.ne_of_lt j.isLt) h.symm)
  | some i =>
    cases j with
    | none => exact False.elim ((Nat.ne_of_lt i.isLt) h)
    | some j => exact congrArg some (Fin.ext h)

def addrWidth (n : ℕ) := n.log2 + 1

def encodeAddress (n : ℕ) (i : Option (Fin n)) : BitVec (addrWidth n) :=
  BitVec.ofNatLT (addressCode n i) ((addressCode_le n i).trans_lt (Nat.lt_log2_self (n:=n)))

theorem encodeAddress_inj (n : ℕ) : Function.Injective (encodeAddress n) := by
  intro i j h
  exact addressCode_inj n (congrArg BitVec.toNat h)

def encodeTerm {n : ℕ} (t : CubicANFWitness.Term n) :
    BitVec (addrWidth n) × BitVec (addrWidth n) × BitVec (addrWidth n) :=
  (encodeAddress n t.1,encodeAddress n t.2.1,encodeAddress n t.2.2)

theorem encodeTerm_inj (n : ℕ) : Function.Injective (@encodeTerm n) := by
  intro s t h
  exact Prod.ext (encodeAddress_inj n (congrArg Prod.fst h))
    (Prod.ext (encodeAddress_inj n (congrArg (fun p => p.2.1) h))
      (encodeAddress_inj n (congrArg (fun p => p.2.2) h)))

def payloadBits {n : ℕ} (p : List (CubicANFWitness.Term n)) : ℕ :=
  3*p.length*addrWidth n

theorem query_payload {I J : Type*} [Fintype I] [Fintype J] (T : Finset (I × I × I)) :
    payloadBits (queryANF (J:=J) T) =
      3*(Fintype.card I + T.card + 3*Fintype.card I + Fintype.card J) *
        addrWidth (2*(3*Fintype.card I+Fintype.card J)) := by
  simp [payloadBits,queryANF_length,Fintype.card_sum,Fintype.card_prod,
    Nat.mul_comm,Nat.two_mul]

theorem graph_orderedCone_length {V : Type*} [Fintype V] [LinearOrder V]
    (E : V → V → Prop) [DecidableRel E] :
    (GuardedCubic.orderedCone E).card ≤ Fintype.card V * Fintype.card V := by
  unfold GuardedCubic.orderedCone
  exact Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (by simp))

def splitAssignmentEquiv (I J : Type*) :
    (Var I J → Bit) ≃ₗ[Bit] (((I → Bit) × (J → Bit)) × ((I → Bit) × (J → Bit))) where
  toFun := splitAssignment
  invFun p
    | Sum.inl (Sum.inl i) => p.1.1 i
    | Sum.inl (Sum.inr j) => p.1.2 j
    | Sum.inr (Sum.inl i) => p.2.1 i
    | Sum.inr (Sum.inr j) => p.2.2 j
  left_inv x := by funext v; rcases v with (i | j) | (i | j) <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def queryInputEquiv (I J : Type*) [Fintype I] [Fintype J] :
    (Fin (Fintype.card (Var I J)) → Bit) ≃ₗ[Bit]
      (((I → Bit) × (J → Bit)) × ((I → Bit) × (J → Bit))) :=
  { toFun := fun x => splitAssignment (x ∘ Fintype.equivFin _)
    invFun := fun p i => (splitAssignmentEquiv I J).symm p ((Fintype.equivFin _).symm i)
    left_inv := by
      intro x
      funext i
      change (splitAssignmentEquiv I J).symm
        ((splitAssignmentEquiv I J) (x ∘ Fintype.equivFin _)) ((Fintype.equivFin _).symm i) = x i
      simp only [LinearEquiv.symm_apply_apply,Function.comp_apply,Equiv.apply_symm_apply]
    right_inv := by
      intro p
      have hf : (fun i => (splitAssignmentEquiv I J).symm p ((Fintype.equivFin _).symm i)) ∘
          (Fintype.equivFin _) = (splitAssignmentEquiv I J).symm p := by
        funext j
        simp only [Function.comp_apply,Equiv.symm_apply_apply]
      change (splitAssignmentEquiv I J)
        ((fun i => (splitAssignmentEquiv I J).symm p ((Fintype.equivFin _).symm i)) ∘
          (Fintype.equivFin _)) = p
      rw [hf,LinearEquiv.apply_symm_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem queryANF_eval_equiv {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) :
    CubicANFWitness.evalANF (queryANF (J:=J) T) =
      fun x => completed (padSource (Z := (J → Bit)) (guardedCoordinateValue T))
        (paddedDot (I × Fin 3) J) (queryInputEquiv (I × Fin 3) J x) := by
  funext x
  exact queryANF_eval T x

section ConcreteGraph
open GuardedCubic
variable {V : Type*} [Fintype V] [LinearOrder V]
local instance cloneOrder (V : Type*) [LinearOrder V] : LinearOrder (V × V) :=
  inferInstanceAs (LinearOrder (Lex (V × V)))

abbrev b (V : Type*) [Fintype V] := Fintype.card (Option (V × V))
abbrev r (V : Type*) [Fintype V] := radixPadLength (Fintype.card (Option (V × V) × Fin 3)) (b V)
abbrev n (V : Type*) [Fintype V] := Fintype.card (Var (Option (V × V) × Fin 3) (Fin (r V)))

noncomputable def graphQueryANF (E : V → V → Prop) [DecidableRel E] :
    List (CubicANFWitness.Term (n V)) :=
  queryANF (J:=Fin (r V)) (orderedCone (twinRelation E))

theorem graph_query_bounds (E : V → V → Prop) [DecidableRel E] :
    n V = 2*(3*b V+r V) ∧
    (graphQueryANF E).length ≤ b V+(Fintype.card V * Fintype.card V)^2+3*b V+r V := by
  constructor
  · simp [n,Fintype.card_sum,Fintype.card_prod,Nat.two_mul,Nat.mul_comm]
  · unfold graphQueryANF
    rw [queryANF_length,Fintype.card_fin]
    have h := graph_orderedCone_length (twinRelation E : V×V → V×V → Prop)
    rw [Fintype.card_prod,← pow_two] at h
    change b V + (orderedCone (twinRelation E : V×V → V×V → Prop)).card + 3*b V + r V ≤ _
    omega

theorem graph_query_polynomial_bounds (E : V → V → Prop) [DecidableRel E] :
    n V ≤ 14*(b V)^2+4 ∧
    (graphQueryANF E).length ≤ 9*(b V)^2+2 ∧
    payloadBits (graphQueryANF E) ≤ 3*(9*(b V)^2+2)*addrWidth (n V) := by
  obtain ⟨hn,ht⟩ := graph_query_bounds E
  have hb : 1 ≤ b V := by simp [b]
  have hr : r V ≤ 4*(b V)^2+2 := by
    unfold r radixPadLength
    rw [Fintype.card_prod,Fintype.card_fin]
    have h : b V*(b V+1)/2 ≤ (b V)^2 := by
      apply Nat.div_le_of_le_mul
      nlinarith
    nlinarith
  have hq : (Fintype.card V * Fintype.card V)^2 ≤ (b V)^2 := by
    apply Nat.pow_le_pow_left
    simp [b,Fintype.card_prod]
  have hn' : n V ≤ 14*(b V)^2+4 := by rw [hn]; nlinarith
  have ht' : (graphQueryANF E).length ≤ 9*(b V)^2+2 := by nlinarith
  exact ⟨hn',ht',Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht')⟩
end ConcreteGraph

#print axioms graph_query_polynomial_bounds
#print axioms queryANF_eval_equiv
#print axioms query_payload
#print axioms encodeTerm_inj
#print axioms queryANF_eval
#print axioms queryANF_length
end CubicQuerySerialization
