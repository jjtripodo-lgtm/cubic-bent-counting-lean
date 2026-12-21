module

public import GuardedCubicPaddedReadout
public import GuardedCubicCoordinateAdapter

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion
open GuardedCubic.Dimension

/-- The original one-answer padding recovers the literal weighted support
census for a finite normalized increasing interaction hypergraph. This
does not assert how to supply the count or how much time that takes. -/
theorem extract_guarded_from_single_count
    (I : Type*) [Fintype I] [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    let b := Fintype.card I
    let r := radixPadLength (Fintype.card (I × Fin 3)) b
    Nat.card (CompletedOrdinary
      (padSource (Z := (Fin r → Bit)) (guardedCoordinateValue T))
      (paddedDot (I × Fin 3) (Fin r))) /
        paddingProduct r / (2^r)^b / 2^(b*(b+1)/2) =
          ∑ S : goodSupport T, 4^S.val.card * 3^(b-S.val.card) := by
  have hb : Fintype.card I ≤ Fintype.card (I × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  have hh := extract_from_paddedDot (I × Fin 3) (guardedCoordinateValue T)
    (Fintype.card I) hb (fun W => coordinates_rank_le T W.val W.property)
  dsimp only
  exact hh.trans ((gradeCount_eq_card _ _).trans (coordinates_card_top T hT))

#print axioms extract_guarded_from_single_count
end GuardedCubic.Completion
