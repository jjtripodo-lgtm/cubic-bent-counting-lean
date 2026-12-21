module

public import CubicQuadraticActualCensus
public import CubicQuadraticFrame
public import QuadraticRadicalGrade

@[expose] public section

namespace CubicANFWitness
open QuadraticCensus
open scoped BigOperators

def quadraticCountFromRank (n rank k : ℕ) : ℕ :=
  ∑ a : Fin (k+1),
    ((∏ j ∈ Finset.range (k-a.val), (2^(rank-j)-2^j)) /
      (∏ j ∈ Finset.range (k-a.val), (2^(k-a.val)-2^j))) *
      gaussRank (n-rank) a.val * 2^((k-a.val)*(n-rank-a.val))

noncomputable def isoGradeEquiv
    {V : Type*} [AddCommGroup V] [Module Bit V]
    (B : LinearMap.BilinForm Bit V) (k : ℕ) :
    IsoGrade (fun u v : V => B u v) k ≃ CubicQuadraticFrame.IsoSubspace B k where
  toFun U := ⟨U.val,U.property.1, by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    exact fun v hv => U.property.2 v hv u hu⟩
  invFun U := ⟨U.val,U.property.1, by
    intro u hu v hv
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (U.property.2 hv)) u hu⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem quadratic_wire_count_from_matrix_rank {n : ℕ} (p : List (QTerm n)) (k : ℕ) :
    Nat.card {l : List Bool // wireVerify (p.map QTerm.toTerm) k l = true} =
      quadraticCountFromRank n (quadraticPolarMatrix p).rank k := by
  let B : LinearMap.BilinForm Bit (V n) := quadraticPolar p
  obtain ⟨X,hX⟩ := B.ker.exists_isCompl
  have hX' := hX.symm
  have hdim : Module.finrank Bit X = (quadraticPolarMatrix p).rank :=
    (radical_split_finrank B X hX').trans (polar_matrix_rank_eq p).symm
  have hrad : Module.finrank Bit B.ker = n - (quadraticPolarMatrix p).rank := by
    have h := B.finrank_range_add_finrank_ker
    rw [← polar_matrix_rank_eq p,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  have hAlt : (B.restrict X).IsAlt := fun x => quadraticPolar_alt p x.val
  have hn : (B.restrict X).Nondegenerate :=
    radical_split_nondegenerate B X hX' (quadraticPolar_symm p)
  rw [actualQuadratic_census p k X hX']
  unfold quadraticCountFromRank
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.card_congr (isoGradeEquiv (B.restrict X) _),
    CubicQuadraticFrame.isoSubspace_card _ hAlt hn, hdim]
  change _ * Nat.card (RadicalGrade B.ker (a : ℕ)) *
      2^((k-(a : ℕ))*(Module.finrank Bit B.ker-(a : ℕ))) = _
  rw [radicalGrade_card,hrad]


#print axioms quadratic_wire_count_from_matrix_rank
end CubicANFWitness
