module

public import CubicWireWitness

@[expose] public section
namespace CubicWireCharged
open CubicANFWitness

/-- The actual basis-only verifier schedule, with explicit triple lists. -/
def testSchedule (n k : Nat) : List (Fin k × Fin k × V n) :=
  (List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      (0 :: (List.finRange n).map e).map fun x => (i,j,x)

theorem testSchedule_length (n k : Nat) :
    (testSchedule n k).length = k*k*(n+1) := by
  unfold testSchedule
  simp only [List.length_flatMap,List.length_map,List.length_cons,List.length_finRange]
  simp only [List.map_const',List.length_finRange,List.sum_replicate_nat,Nat.mul_assoc]

def runSchedule {n k : Nat} (p : List (Term n)) (rows : Fin k → V n) : Bool :=
  (testSchedule n k).all fun q =>
    decide (d₂ (evalANF p) (rows q.1) (rows q.2.1) q.2.2 = 0)

theorem runSchedule_exact {n k : Nat} (p : List (Term n)) (rows : Fin k → V n) :
    runSchedule p rows = verify p rows := by
  unfold runSchedule testSchedule verify
  simp [Function.comp_def]

/-- ANF term-visit charge when no short-circuiting is credited. There
are four literal evalANF calls in every mixed-difference basis test. -/
def anfTermCharge {n : Nat} (p : List (Term n)) (k : Nat) : Nat :=
  (testSchedule n k).length * (4*p.length)

theorem anfTermCharge_bound {n k : Nat} (p : List (Term n)) (hk : k≤n) :
    anfTermCharge p k ≤ n^2*(n+1)*(4*p.length) := by
  rw [anfTermCharge,testSchedule_length,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk))

end CubicWireCharged
#print axioms CubicWireCharged.testSchedule_length
#print axioms CubicWireCharged.runSchedule_exact
#print axioms CubicWireCharged.anfTermCharge_bound
