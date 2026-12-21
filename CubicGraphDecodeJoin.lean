module

public import GuardedCubicConeIsolate
public import CubicBentEuclideanDecode

@[expose] public section

namespace GuardedCubic
open scoped BigOperators
open GuardedCubic.Dimension GuardedCubic.Completion

theorem decode_normalized_cone
    {V : Type*} [Fintype V] [LinearOrder V] (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i)
    (a : ℕ) (ha : 0 < a) (coeff : ℕ → ℕ)
    (hi : ∀ j ≤ a, coeff j ≤ 2^a)
    (hpack : (3 : ℚ)^(Fintype.card V) *
        independentWeight (Finset.univ : Finset V) E (4/3 : ℚ) =
          ((∑ t ∈ Finset.range (a+1), coeff t * (3^a)^(a-t) * (7^a-3^a)^t : ℕ) : ℚ)) :
    let b := Fintype.card (Option V)
    let r := radixPadLength (Fintype.card (Option V × Fin 3)) b
    let C := 4 * 3^(Fintype.card V - (isolateSet (Finset.univ : Finset V) E).card) *
      7^(isolateSet (Finset.univ : Finset V) E).card
    let answer := Nat.card (CompletedOrdinary
      (padSource (Z := (Fin r → Bit)) (guardedCoordinateValue (orderedCone E)))
      (paddedDot (Option V × Fin 3) (Fin r)))
    (∑ j ∈ Finset.range (a+1),
      CubicBentEuclideanDecode.recover (3^a) (7^a-3^a) a
        ((answer / paddingProduct r / (2^r)^b / 2^(b*(b+1)/2) - C)/3) j) =
      ∑ j ∈ Finset.range (a+1), coeff j := by
  dsimp only
  let q := Fintype.card V
  let s := (isolateSet (Finset.univ : Finset V) E).card
  have hsle : s ≤ q := Finset.card_le_univ _
  have he := extract_cone_isolate_from_single_count E hs hirr
  dsimp only at he
  have hcor : (3 : ℚ)^q * 7^s / 3^s = (3 : ℚ)^(q-s) * 7^s := by
    conv_lhs => rw [← Nat.sub_add_cancel hsle, pow_add]
    have hh : (3 : ℚ)^s ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  have hC : (3 : ℚ)^(Fintype.card (Option V)) *
      (independentWeight (Finset.univ : Finset V) E (4/3 : ℚ) + (4/3 : ℚ)*(7/3 : ℚ)^s) =
        3 * ((3 : ℚ)^q * independentWeight (Finset.univ : Finset V) E (4/3 : ℚ)) +
          4 * (3 : ℚ)^(q-s) * 7^s := by
    rw [Fintype.card_option]
    change (3 : ℚ)^(q+1) * (_+_) = _
    rw [pow_succ, div_pow, show 4 * (3 : ℚ)^(q-s) * 7^s = 4 * (3^(q-s) * 7^s) by ring, ← hcor]
    ring
  rw [hC, hpack] at he
  norm_cast at he
  rw [he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  apply Finset.sum_congr rfl
  intro j hj
  exact CubicBentEuclideanDecode.graph_radix_recover a j ha (by
    have := Finset.mem_range.mp hj
    omega) coeff hi

#print axioms decode_normalized_cone
end GuardedCubic
