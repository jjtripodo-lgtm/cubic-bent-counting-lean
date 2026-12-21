module

public import CubicQuadraticCensusJoin
public import CubicWireWitness
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace CubicANFWitness
open QuadraticCensus
open scoped BigOperators

theorem polar_matrix_rank_eq {n : ℕ} (p : List (QTerm n)) :
    (quadraticPolarMatrix p).rank = Module.finrank Bit (LinearMap.range (quadraticPolar p)) := by
  let D := (quadraticPolarMatrix p).mulVecLin
  have hk : D.ker = (quadraticPolar p).ker := by
    ext u
    rw [LinearMap.mem_ker,quadraticRadical_iff]
    constructor
    · intro h j
      have hh := congrFun h j
      change (quadraticPolarMatrix p).mulVec u j = 0 at hh
      rwa [quadraticPolarMatrix_mulVec] at hh
    · intro h
      funext j
      exact (quadraticPolarMatrix_mulVec p u j).trans (h j)
  change Module.finrank Bit (LinearMap.range D) = _
  exact Nat.add_right_cancel (D.finrank_range_add_finrank_ker.trans
    ((quadraticPolar p).finrank_range_add_finrank_ker.symm.trans (by rw [hk])))

noncomputable def actualQuadraticGradeEquiv {n : ℕ} (p : List (QTerm n)) (k : ℕ)
    (X : Submodule Bit (V n)) (hX : IsCompl X (quadraticPolar p).ker) :
    AcceptedSpace (p.map QTerm.toTerm) k ≃
      IsoGrade (fun u v : X × (quadraticPolar p).ker => LinearMap.BilinForm.restrict (quadraticPolar p) X u.1 v.1) k := by
  let B := quadraticPolar p
  let A := Submodule.prodEquivOfIsCompl X B.ker hX
  let E := Submodule.orderIsoMapComap A
  let C := fun u v : X × B.ker => LinearMap.BilinForm.restrict B X u.1 v.1
  have h (W : Submodule Bit (X × B.ker)) :
      IsotropicOn C W ↔
        ∀ u ∈ E W, ∀ v ∈ E W, ∀ x, d₂ (evalQuadratic p) u v x = 0 := by
    rw [quadratic_isotropic_iff]
    constructor
    · intro h u hu v hv
      change u ∈ W.map A.toLinearMap at hu
      change v ∈ W.map A.toLinearMap at hv
      obtain ⟨u',hu',rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨v',hv',rfl⟩ := Submodule.mem_map.mp hv
      change B (A u') (A v') = 0
      rw [radical_split_apply B X hX (quadraticPolar_symm p)]
      exact h u' hu' v' hv'
    · intro h u hu v hv
      change LinearMap.BilinForm.restrict B X u.1 v.1 = 0
      rw [← radical_split_apply B X hX (quadraticPolar_symm p)]
      exact h (A u) (Submodule.mem_map_of_mem hu) (A v) (Submodule.mem_map_of_mem hv)
  symm
  refine Equiv.ofBijective (fun W => ⟨E W.val, (A.finrank_map_eq W.val).trans W.property.1,
    (h W.val).mp W.property.2⟩) ⟨?_,?_⟩
  · intro U V h
    apply Subtype.ext
    exact E.injective (congrArg Subtype.val h)
  · intro W
    let U := E.symm W.val
    have hU : E U = W.val := E.apply_symm_apply _
    have hd : Module.finrank Bit U = Module.finrank Bit (E U) := (A.finrank_map_eq U).symm
    refine ⟨⟨U,hd.trans (hU ▸ W.property.1),?_⟩,Subtype.ext hU⟩
    exact (h U).mpr (hU ▸ W.property.2)

theorem actualQuadratic_census {n : ℕ} (p : List (QTerm n)) (k : ℕ)
    (X : Submodule Bit (V n)) (hX : IsCompl X (quadraticPolar p).ker) :
    Nat.card {l : List Bool // wireVerify (p.map QTerm.toTerm) k l = true} =
      ∑ a : Fin (k+1),
        Nat.card (IsoGrade (fun u v : X => LinearMap.BilinForm.restrict (quadraticPolar p) X u v) (k-a.val)) *
        Nat.card (Grade (quadraticPolar p).ker a.val) *
        2^((k-a.val)*(Module.finrank Bit (quadraticPolar p).ker-a.val)) := by
  rw [Nat.card_congr (acceptedWiresEquiv (p.map QTerm.toTerm) k),
    Nat.card_congr (actualQuadraticGradeEquiv p k X hX)]
  exact gradeLift_count (fun u v : X => LinearMap.BilinForm.restrict (quadraticPolar p) X u v) k

#print axioms polar_matrix_rank_eq
#print axioms actualQuadratic_census
end CubicANFWitness
