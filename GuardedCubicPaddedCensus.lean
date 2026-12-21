module

public import GuardedCubicPaddedProjection
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion

variable {X Z Y : Type*} [AddCommGroup X] [AddCommGroup Z] [AddCommGroup Y]
  [Module Bit X] [Module Bit Z] [Module Bit Y]

def padProjection (f : X → Bit) (W : RelaxedSubspace (padSource (Z := Z) f)) :
    RelaxedSubspace f :=
  ⟨W.val.map (LinearMap.fst Bit X Z), (pad_relaxed_iff f W.val).1 W.property⟩

noncomputable def padSigmaEquiv (f : X → Bit) :
    RelaxedSubspace (padSource (Z := Z) f) ≃
      Σ A : RelaxedSubspace f, paddedGraphSigma (Z := Z) A.val :=
  (Equiv.sigmaFiberEquiv (padProjection f)).symm.trans
    (Equiv.sigmaCongrRight (fun A => (Equiv.subtypeEquivRight
      (fun _ => ⟨congrArg Subtype.val, Subtype.ext⟩)).trans
        (padProjectionFiberEquiv f A)))

theorem graph_finrank [FiniteDimensional Bit X] [FiniteDimensional Bit Z]
    (K : Submodule Bit Z) (t : X →ₗ[Bit] Z ⧸ K) :
    Module.finrank Bit (CubicPadding.graph K t) = Module.finrank Bit X + Module.finrank Bit K := by
  let T := CubicPadding.defect K t
  have hs : Function.Surjective T := by
    intro z
    obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective K z
    exact ⟨(0,y), by simpa [T,CubicPadding.defect] using hy⟩
  have h := T.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_quotient_add_finrank K
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod] at h
  change Module.finrank Bit (CubicPadding.graph K t) = _
  change Module.finrank Bit (Z ⧸ K) + Module.finrank Bit (CubicPadding.graph K t) =
    Module.finrank Bit X + Module.finrank Bit Z at h
  omega

theorem padSigma_rank [FiniteDimensional Bit X] [FiniteDimensional Bit Z]
    (f : X → Bit) (W : RelaxedSubspace (padSource (Z := Z) f)) :
    Module.finrank Bit W.val =
      Module.finrank Bit ((padSigmaEquiv f W).1.val) +
      Module.finrank Bit ((padSigmaEquiv f W).2.1) := by
  let A := (padProjection f W).val
  let V := W.val.comap (ambientIncl A)
  let K := paddingKernel W.val
  change Module.finrank Bit W.val = Module.finrank Bit A + Module.finrank Bit K
  obtain ⟨t, ht⟩ := CubicPadding.graph_surjective K V
    (ambient_comap_projection_full A W.val rfl) (by intro y; rfl)
  rw [← ambient_map_comap_of_projection A W.val rfl, ambient_map_finrank]
  change Module.finrank Bit V = _
  rw [← ht, graph_finrank]

noncomputable instance finiteSubmoduleType {V : Type*} [AddCommGroup V] [Module Bit V]
    [Finite V] : Fintype (Submodule Bit V) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun S : Submodule Bit V => (S : Set V)) SetLike.coe_injective)

noncomputable instance graphFiberFintype [Finite X] [Finite Z] (K : Submodule Bit Z) :
    Fintype (CubicPadding.GraphFiber (A := X) K) := by
  have : Finite (X × Z) := inferInstance
  unfold CubicPadding.GraphFiber
  exact Fintype.ofFinite _

noncomputable instance paddedGraphSigmaFintype [Finite X] [Finite Z] (A : Submodule Bit X) :
    Fintype (paddedGraphSigma (Z := Z) A) := by
  unfold paddedGraphSigma
  infer_instance

def triangle (a : ℕ) : ℕ := a*(a+1)/2

theorem triangle_add (a k : ℕ) :
    triangle (a+k) = triangle a + triangle k + a*k := by
  obtain ⟨u, hu⟩ := Nat.two_dvd_mul_add_one a
  obtain ⟨v, hv⟩ := Nat.two_dvd_mul_add_one k
  have he : (a+k)*(a+k+1) = a*(a+1) + k*(k+1) + 2*(a*k) := by ring
  unfold triangle
  rw [he, hu, hv]
  omega

theorem padded_factor_arithmetic (a k r : ℕ) (hk : k ≤ r) :
    2^(a*(r-k)) * 2^(triangle (a+k)) = 2^(triangle a + a*r) * 2^(triangle k) := by
  rw [← pow_add, ← pow_add, triangle_add]
  have h : a*(r-k)+a*k = a*r := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  congr 1
  omega

noncomputable def padFactor (Z : Type*) [AddCommGroup Z] [Module Bit Z] [Finite Z] : ℕ :=
  ∑ K : Submodule Bit Z, 2^(triangle (Module.finrank Bit K))

theorem card_paddedOrdinary_factor
    [Finite X] [Finite Z] [Finite Y]
    [FiniteDimensional Bit X] [FiniteDimensional Bit Z] [FiniteDimensional Bit Y]
    (f : X → Bit) (E : Y →ₗ[Bit] ((X × Z) →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    Nat.card (CompletedOrdinary (padSource f) E) =
      padFactor Z * ∑ A : RelaxedSubspace f,
        2^(triangle (Module.finrank Bit A.val) +
             Module.finrank Bit A.val * Module.finrank Bit Z) := by
  classical
  rw [card_completedOrdinary _ _ hE]
  let T (A : RelaxedSubspace f) (K : Submodule Bit Z) : ℕ :=
    2^(triangle (Module.finrank Bit A.val + Module.finrank Bit K))
  calc
    _ = ∑ P : (Σ A : RelaxedSubspace f, paddedGraphSigma (Z := Z) A.val), T P.1 P.2.1 := by
      apply Fintype.sum_equiv (padSigmaEquiv f)
      intro W
      change 2^(triangle (Module.finrank Bit W.val)) = _
      rw [padSigma_rank f W]
    _ = ∑ A : RelaxedSubspace f, ∑ K : Submodule Bit Z,
        2^(Module.finrank Bit A.val * (Module.finrank Bit Z - Module.finrank Bit K)) * T A K := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro A _
      unfold paddedGraphSigma
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro K _
      change (∑ _ : CubicPadding.GraphFiber (A := A.val) K, T A K) =
        2^(Module.finrank Bit A.val * (Module.finrank Bit Z - Module.finrank Bit K)) * T A K
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, CubicPadding.padded_fiber_card]
      rfl
    _ = _ := by
      unfold T padFactor
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro K _
      rw [padded_factor_arithmetic _ _ _ (Submodule.finrank_le K), mul_comm]

#print axioms padSigma_rank
#print axioms card_paddedOrdinary_factor
end GuardedCubic.Completion
