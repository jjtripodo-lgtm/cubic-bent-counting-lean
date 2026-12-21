module

public import CubicQuadraticCount
public import CubicQuadraticEven
public import QuadraticGaussianFast

@[expose] public section

namespace CubicANFWitness
open QuadraticCensus
open scoped BigOperators

def quadraticFastFromRank (n rank k : ℕ) : ℕ :=
  let row := (gaussianState (n-rank)).row
  ∑ a : Fin (k+1),
    ((∏ j ∈ Finset.range (k-a.val), (2^(rank-j)-2^j)) /
      (∏ j ∈ Finset.range (k-a.val), (2^(k-a.val)-2^j))) *
      row.getD a.val 0 * 2^((k-a.val)*(n-rank-a.val))

theorem quadraticFastFromRank_eq (n rank k : ℕ) :
    quadraticFastFromRank n rank k = quadraticCountFromRank n rank k := by
  unfold quadraticFastFromRank quadraticCountFromRank
  apply Finset.sum_congr rfl
  intro a _
  rw [← gaussianFast, gaussianFast_eq]

theorem quadratic_polar_rank_even {n : ℕ} (p : List (QTerm n)) :
    ∃ s, (quadraticPolarMatrix p).rank = 2*s := by
  let B : LinearMap.BilinForm Bit (V n) := quadraticPolar p
  obtain ⟨X,hX⟩ := B.ker.exists_isCompl
  have hd := (radical_split_finrank B X hX.symm).trans (polar_matrix_rank_eq p).symm
  rw [← hd]
  exact CubicQuadraticEven.finrank_even (B.restrict X) (fun x => quadraticPolar_alt p x.val)
    (radical_split_nondegenerate B X hX.symm (quadraticPolar_symm p))

theorem quadratic_wire_count_fast_from_matrix_rank {n : ℕ} (p : List (QTerm n)) (k : ℕ) :
    Nat.card {l : List Bool // wireVerify (p.map QTerm.toTerm) k l = true} =
      quadraticFastFromRank n (quadraticPolarMatrix p).rank k := by
  rw [quadraticFastFromRank_eq]
  exact quadratic_wire_count_from_matrix_rank p k

#print axioms quadratic_polar_rank_even
#print axioms quadratic_wire_count_fast_from_matrix_rank
end CubicANFWitness
