module

public import CubicBinaryListRank
public import CubicQuadraticFastCount

@[expose] public section

namespace CubicANFWitness

/-- Compute the exact grade count directly from a degree-at-most-two ANF. -/
def quadraticCompute {n : ℕ} (p : List (QTerm n)) (k : ℕ) : ℕ :=
  quadraticFastFromRank n (BinaryListRank.run n (List.ofFn (quadraticPolarMatrix p).col)) k

theorem quadraticCompute_correct {n : ℕ} (p : List (QTerm n)) (k : ℕ) :
    quadraticCompute p k =
      Nat.card {l : List Bool // wireVerify (p.map QTerm.toTerm) k l = true} := by
  unfold quadraticCompute
  rw [BinaryListRank.matrix_run_eq, quadratic_wire_count_fast_from_matrix_rank]

def quadraticHalfCompute {n : ℕ} (p : List (QTerm n)) : ℕ := quadraticCompute p (n/2)

theorem quadraticHalfCompute_correct {n : ℕ} (p : List (QTerm n)) :
    quadraticHalfCompute p =
      Nat.card {l : List Bool // wireVerify (p.map QTerm.toTerm) (n/2) l = true} :=
  quadraticCompute_correct _ _


#print axioms quadraticCompute_correct
#print axioms quadraticHalfCompute_correct
end CubicANFWitness
