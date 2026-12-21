module

public import CubicGraphDecodeJoin
public import GuardedCubicTwinPacking
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace GuardedCubic
open scoped BigOperators Classical
open GuardedCubic.Dimension GuardedCubic.Completion
local instance cloneLinearOrder (V : Type*) [LinearOrder V] : LinearOrder (V × V) :=
  inferInstanceAs (LinearOrder (Lex (V × V)))

/-- Executable natural-integer postprocessor for the positive-order graph case. -/
def graphAnswer (a iso answer : ℕ) : ℕ :=
  let q := a*a
  let b := q+1
  let r := radixPadLength (b*3) b
  let s := iso*a
  let count := answer / paddingProduct r / (2^r)^b / 2^(b*(b+1)/2)
  let W := (count - 4 * 3^(q-s) * 7^s)/3
  ∑ j ∈ Finset.range (a+1), CubicBentEuclideanDecode.recover (3^a) (7^a-3^a) a W j

theorem grouped_count {V : Type*} [Fintype V] (E : V → V → Prop) :
    (∑ k ∈ Finset.range (Fintype.card V+1), independentGradeCoeff E k) =
      ((Finset.univ : Finset (Finset V)).filter (fun S => Independent E (fun v => v ∈ S))).card := by
  have h := independentWeight_grouped E (1 : ℚ)
  unfold independentWeight at h
  rw [Finset.powerset_univ, ← Finset.sum_filter] at h
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

-- Literal order and all padding coordinates are retained through two imported census joins.
set_option maxHeartbeats 650000 in
theorem graphAnswer_one_count {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i) :
    let b := Fintype.card (Option (V × V))
    let r := radixPadLength (Fintype.card (Option (V × V) × Fin 3)) b
    let T := Nat.card (CompletedOrdinary
      (padSource (Z := (Fin r → Bit)) (guardedCoordinateValue (orderedCone (twinRelation E : V×V → V×V → Prop))))
      (paddedDot (Option (V × V) × Fin 3) (Fin r)))
    graphAnswer (Fintype.card V) (isolateSet (Finset.univ : Finset V) E).card T =
      ((Finset.univ : Finset (Finset V)).filter (fun S => Independent E (fun v => v ∈ S))).card := by
  classical
  let F : V × V → V × V → Prop := twinRelation E
  have hd := decode_normalized_cone F
    (fun {i j} hij => hs (i:=i.1) (j:=j.1) hij) (fun i => hirr i.1)
    (Fintype.card V) Fintype.card_pos
    (independentGradeCoeff E) (fun j _ => independentGradeCoeff_le E j)
    (by simpa only [Fintype.card_prod] using twin_weight_hpack E hirr)
  dsimp only at hd ⊢
  rw [← grouped_count E]
  unfold graphAnswer
  have hI := twin_isolate_card (W := V) E
  change (isolateSet (Finset.univ : Finset (V × V)) F).card = _ at hI
  simpa only [hI, F, Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using hd

#print axioms graphAnswer_one_count
end GuardedCubic
