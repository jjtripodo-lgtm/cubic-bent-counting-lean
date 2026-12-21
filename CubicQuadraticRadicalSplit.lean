module

public import CubicQuadraticPolar
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace CubicANFWitness
open LinearMap

theorem quadraticPolar_symm {n : ℕ} (p : List (QTerm n)) :
    LinearMap.BilinForm.IsSymm (quadraticPolar p) := ⟨fun x y => d₂_swap _ x y 0⟩

section Split
variable {M : Type*} [AddCommGroup M] [Module Bit M]
variable (B : LinearMap.BilinForm Bit M) (X : Submodule Bit M)
variable (hX : IsCompl X B.ker)

theorem symm_radical_right (hS : B.IsSymm) (x y : M) (hy : y ∈ B.ker) :
    B x y = 0 := by
  rw [hS.eq x y, LinearMap.mem_ker.mp hy]
  rfl

theorem radical_split_apply (hS : B.IsSymm) (u v : X × B.ker) :
    B (Submodule.prodEquivOfIsCompl X B.ker hX u)
      (Submodule.prodEquivOfIsCompl X B.ker hX v) = B.restrict X u.1 v.1 := by
  rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
  simp [map_add, LinearMap.mem_ker.mp u.2.property,
    symm_radical_right B hS _ _ v.2.property]

include hX in
theorem radical_split_nondegenerate (hS : B.IsSymm) :
    (B.restrict X).Nondegenerate := by
  have hl (u : X) (hu : ∀ v : X, B.restrict X u v = 0) : u = 0 := by
    have hm : (u : M) ∈ B.ker := by
      rw [LinearMap.mem_ker]
      ext y
      obtain ⟨v,hv⟩ := (Submodule.prodEquivOfIsCompl X B.ker hX).surjective y
      rw [← hv]
      have hp := radical_split_apply B X hX hS (u,0) v
      have hv0 := hu v.1
      change B (u : M) (v.1 : M) = 0 at hv0
      simpa [hv0] using hp
    have hh : (u : M) ∈ X ⊓ B.ker := ⟨u.property,hm⟩
    rw [hX.inf_eq_bot, Submodule.mem_bot] at hh
    exact Subtype.ext hh
  refine ⟨hl, ?_⟩
  intro u hu
  apply hl
  intro v
  exact (hS.eq _ _).trans (hu v)

include hX in
theorem radical_split_finrank [FiniteDimensional Bit M] :
    Module.finrank Bit X = Module.finrank Bit (LinearMap.range B) := by
  have h := (Submodule.prodEquivOfIsCompl X B.ker hX).finrank_eq
  rw [Module.finrank_prod] at h
  exact Nat.add_right_cancel (h.trans (B.finrank_range_add_finrank_ker).symm)

end Split
end CubicANFWitness

#print axioms CubicANFWitness.radical_split_nondegenerate
#print axioms CubicANFWitness.radical_split_finrank
