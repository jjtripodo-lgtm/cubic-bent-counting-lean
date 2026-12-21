module

public import GuardedCubicOrderedCone
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace GuardedCubic
variable {V : Type*} [Fintype V]

theorem cone_independent_weight_cast (E : V → V → Prop) (b : ℕ)
    (hb : b = Fintype.card (Option V)) :
    ((∑ S : ConeIndependentSets E, 4^S.val.card * 3^(b-S.val.card) : ℕ) : ℚ) =
      3^b * literalApexWeight (Finset.univ : Finset V) E (4/3 : ℚ) := by
  classical
  let P (S : Finset (Option V)) := Independent (ApexAdj E) (fun v => v ∈ S)
  have hu : ((Finset.univ : Finset V).insertNone) = (Finset.univ : Finset (Option V)) := by
    ext i
    cases i <;> simp
  have hp (S : Finset (Option V)) :
      S ∈ (((Finset.univ : Finset V).insertNone).powerset.filter P) ↔ P S := by
    simp [hu]
  have hp' :
      (∑ S ∈ (((Finset.univ : Finset V).insertNone).powerset.filter P), (4/3 : ℚ)^S.card) =
      ∑ S : ConeIndependentSets E, (4/3 : ℚ)^S.val.card := by
    exact Finset.sum_subtype _ hp _
  unfold literalApexWeight
  change _ = 3^b * ∑ S ∈ ((Finset.univ : Finset V).insertNone).powerset,
    (if P S then (4/3 : ℚ)^S.card else 0)
  rw [← Finset.sum_filter, hp', Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  have hk : S.val.card ≤ b := by rw [hb]; exact Finset.card_le_univ _
  rw [div_pow]
  have hb' : (3 : ℚ)^b = 3^(b-S.val.card)*3^S.val.card := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hb']
  field_simp

theorem cone_independent_isolate_cast (E : V → V → Prop) :
    let b := Fintype.card (Option V)
    ((∑ S : ConeIndependentSets E, 4^S.val.card * 3^(b-S.val.card) : ℕ) : ℚ) =
      3^b * (independentWeight (Finset.univ : Finset V) E (4/3 : ℚ) +
        (4/3 : ℚ) * (7/3 : ℚ)^(isolateSet (Finset.univ : Finset V) E).card) := by
  dsimp only
  rw [cone_independent_weight_cast E _ rfl, literalApexWeight_isolate_correction]
  norm_num

open GuardedCubic.Dimension GuardedCubic.Completion in
theorem extract_cone_isolate_from_single_count [LinearOrder V]
    (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i) :
    let b := Fintype.card (Option V)
    let r := radixPadLength (Fintype.card (Option V × Fin 3)) b
    ((Nat.card (CompletedOrdinary
      (padSource (Z := (Fin r → Bit)) (guardedCoordinateValue (orderedCone E)))
      (paddedDot (Option V × Fin 3) (Fin r))) /
        paddingProduct r / (2^r)^b / 2^(b*(b+1)/2) : ℕ) : ℚ) =
      3^b * (independentWeight (Finset.univ : Finset V) E (4/3 : ℚ) +
        (4/3 : ℚ) * (7/3 : ℚ)^(isolateSet (Finset.univ : Finset V) E).card) := by
  dsimp only
  rw [extract_cone_from_single_count E hs hirr]
  exact cone_independent_isolate_cast E

#print axioms extract_cone_isolate_from_single_count
#print axioms cone_independent_isolate_cast
end GuardedCubic
