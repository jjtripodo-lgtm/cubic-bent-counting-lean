module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- Two scoped finite endpoints; no complexity-class theorem is asserted. -/
namespace CubicANFWitness
open scoped BigOperators
abbrev Bit := ZMod 2

abbrev V (n : ℕ) := Fin n → Bit

abbrev Term (n : ℕ) := Option (Fin n) × Option (Fin n) × Option (Fin n)

def factor {n : ℕ} (i : Option (Fin n)) (x : V n) : Bit :=
  i.elim 1 x

def evalTerm {n : ℕ} (t : Term n) (x : V n) : Bit :=
  factor t.1 x * factor t.2.1 x * factor t.2.2 x

def evalANF {n : ℕ} (p : List (Term n)) (x : V n) : Bit :=
  (p.map (fun t => evalTerm t x)).sum

def d₂ {n : ℕ} (f : V n → Bit) (u v x : V n) : Bit :=
  f (x + u + v) - f (x + u) - f (x + v) + f x

abbrev e {n : ℕ} (i : Fin n) : V n := Pi.single i 1

def verify {n k : ℕ} (p : List (Term n)) (rows : Fin k → V n) : Bool :=
  (List.finRange k).all (fun i => (List.finRange k).all (fun j =>
    decide (d₂ (evalANF p) (rows i) (rows j) 0 = 0) &&
      (List.finRange n).all (fun a => decide (d₂ (evalANF p) (rows i) (rows j) (e a) = 0))))
end CubicANFWitness
namespace CubicANFWitness
open scoped BigOperators
def verifyReduced {n k} (rows : Fin k → V n) (pivot : Fin k → Fin n) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all (fun j =>
      decide (i < j → pivot i < pivot j) &&
      decide (rows i (pivot j) = if i = j then 1 else 0)) &&
    (List.finRange n).all (fun s => decide (s < pivot i → rows i s = 0))
end CubicANFWitness
namespace CubicANFWitness

abbrev AcceptedSpace {n : ℕ} (p : List (Term n)) (k : ℕ) :=
  {W : Submodule Bit (V n) // Module.finrank Bit W = k ∧
    ∀ u ∈ W, ∀ v ∈ W, ∀ x, d₂ (evalANF p) u v x = 0}
end CubicANFWitness
namespace CubicANFWitness

def wireWidth (n k : ℕ) : ℕ := k*n+k*n

def rowIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (wireWidth n k) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i,j)))

def pivotIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (wireWidth n k) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (i,j)))

def bitOfBool (b : Bool) : Bit := if b then 1 else 0

def wireTable {n k : ℕ} (c : (Fin k → V n) × (Fin k → Fin n)) :
    Fin (wireWidth n k) → Bool :=
  fun t => match finSumFinEquiv.symm t with
    | .inl u => let p := finProdFinEquiv.symm u; decide (c.1 p.1 p.2 = 1)
    | .inr u => let p := finProdFinEquiv.symm u; decide (c.2 p.1 = p.2)

def readRows {n k : ℕ} (b : Fin (wireWidth n k) → Bool) : Fin k → V n :=
  fun i j => bitOfBool (b (rowIndex i j))

def findPivot {n k : ℕ} (b : Fin (wireWidth n k) → Bool) (i : Fin k) : Option (Fin n) :=
  (List.finRange n).find? (fun j => b (pivotIndex i j))

def wireTest {n : ℕ} (p : List (Term n)) (k : ℕ)
    (b : Fin (wireWidth n k) → Bool) : Bool :=
  if hp : ∀ i, (findPivot b i).isSome then
    let c := (readRows b, fun i => (findPivot b i).get (hp i))
    (List.finRange (wireWidth n k)).all (fun t => b t == wireTable c t) &&
      (verifyReduced c.1 c.2 && verify p c.1)
  else false

def wireVerify {n : ℕ} (p : List (Term n)) (k : ℕ) (l : List Bool) : Bool :=
  if h : l.length = wireWidth n k then
    wireTest p k (fun t => l.get (Fin.cast h.symm t))
  else false
end CubicANFWitness
namespace GuardedCubic
variable {V : Type*}
def Independent (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ ⦃u v⦄, S u → S v → u ≠ v → ¬ A u v
end GuardedCubic
namespace GuardedCubic
variable {V W : Type*} [Fintype V] [Fintype W]
def twinRelation (E : V → V → Prop) (x y : V × W) := E x.1 y.1
end GuardedCubic
namespace GuardedCubic
variable {V : Type*} [Fintype V] [LinearOrder V]
def orderedCone (E : V → V → Prop) [DecidableRel E] :
    Finset (Option V × Option V × Option V) :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
    (fun e => e.1 < e.2 ∧ E e.1 e.2)).image
    (fun e => (none,some e.1,some e.2))
end GuardedCubic
namespace GuardedCubic.Completion
open scoped BigOperators
def radixPadLength (e b : ℕ) := e*b+b*(b+1)/2+2

def paddingProduct (r : ℕ) := ∏ i ∈ Finset.range r, (1+2^(i+1))
end GuardedCubic.Completion
namespace GuardedCubic
open scoped BigOperators Classical
variable {V R : Type*} [DecidableEq V] [CommSemiring R]
noncomputable def isolateSet (T : Finset V) (A : V → V → Prop) : Finset V := by
  classical
  exact T.filter (fun v => ¬ ∃ w, A v w)
end GuardedCubic
namespace CubicBentEuclideanDecode

def digit (A D k W : Nat) : Nat :=
  (((W : Int) * (Nat.gcdA D A)^k) % (A : Int)).toNat

def recover (A D : Nat) : Nat → Nat → Nat → Nat
  | 0, W, _ => W
  | k+1, W, j =>
    let x := digit A D (k+1) W
    if j = k+1 then x else recover A D k ((W-x*D^(k+1))/A) j
end CubicBentEuclideanDecode
namespace GuardedCubic
open scoped BigOperators Classical
open GuardedCubic.Completion
def graphAnswer (a iso answer : ℕ) : ℕ :=
  let q := a*a
  let b := q+1
  let r := radixPadLength (b*3) b
  let s := iso*a
  let count := answer / paddingProduct r / (2^r)^b / 2^(b*(b+1)/2)
  let W := (count - 4 * 3^(q-s) * 7^s)/3
  ∑ j ∈ Finset.range (a+1), CubicBentEuclideanDecode.recover (3^a) (7^a-3^a) a W j
end GuardedCubic
namespace CubicQuerySerialization
open scoped BigOperators Classical
abbrev Var (I J : Type*) := Sum (Sum I J) (Sum I J)

abbrev QTerm (K : Type*) := Option K × Option K × Option K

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

def reindexTerm {K L : Type*} (e : K → L) (t : QTerm K) : QTerm L :=
  (t.1.map e,t.2.1.map e,t.2.2.map e)

noncomputable def queryANF {I J : Type*} [Fintype I] [Fintype J]
    (T : Finset (I × I × I)) :
    List (CubicANFWitness.Term (Fintype.card (Var (I × Fin 3) J))) :=
  (queryTerms (J:=J) T).map (reindexTerm (Fintype.equivFin _))
end CubicQuerySerialization
namespace CubicQuerySerialization
open scoped BigOperators Classical
open GuardedCubic GuardedCubic.Completion
variable {V : Type*} [Fintype V] [LinearOrder V]
local instance cloneOrder (V : Type*) [LinearOrder V] : LinearOrder (V × V) :=
  inferInstanceAs (LinearOrder (Lex (V × V)))

abbrev b (V : Type*) [Fintype V] := Fintype.card (Option (V × V))

abbrev r (V : Type*) [Fintype V] := radixPadLength (Fintype.card (Option (V × V) × Fin 3)) (b V)

abbrev n (V : Type*) [Fintype V] := Fintype.card (Var (Option (V × V) × Fin 3) (Fin (r V)))

noncomputable def graphQueryANF (E : V → V → Prop) [DecidableRel E] :
    List (CubicANFWitness.Term (n V)) :=
  queryANF (J:=Fin (r V)) (orderedCone (twinRelation E))
end CubicQuerySerialization
namespace CubicANFWitness
noncomputable def acceptedWiresEquiv {n : ℕ} (p : List (Term n)) (k : ℕ) :
    {l : List Bool // wireVerify p k l = true} ≃ AcceptedSpace p k := by sorry
end CubicANFWitness
namespace CubicQuerySerialization
open scoped Classical
open GuardedCubic GuardedCubic.Completion
variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
theorem graphAnswer_from_half_serialized_count (G : V → V → Prop) [DecidableRel G]
    (hs : ∀ {i j}, G i j → G j i) (hirr : ∀ i, ¬ G i i) :
    graphAnswer (Fintype.card V) (isolateSet (Finset.univ : Finset V) G).card
      (Nat.card {l : List Bool // CubicANFWitness.wireVerify (graphQueryANF G) (n V / 2) l = true}) =
      ((Finset.univ : Finset (Finset V)).filter (fun S => Independent G (fun v => v ∈ S))).card := by sorry
end CubicQuerySerialization
