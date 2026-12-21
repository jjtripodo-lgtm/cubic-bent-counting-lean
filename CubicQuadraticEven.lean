module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CubicQuadraticEven
open LinearMap (BilinForm)
abbrev Bit := ZMod 2
universe u
variable {V : Type u} [AddCommGroup V] [Module Bit V]

theorem symm_of_alt (B : BilinForm Bit V) (h : B.IsAlt) : B.IsSymm := by
  refine ⟨fun x y => ?_⟩
  have hn : ∀ z : Bit, -z = z := by decide
  exact (hn (B x y)).symm.trans (h.neg_eq x y)

def planeMap (x y : V) : (Fin 2 → Bit) →ₗ[Bit] V where
  toFun a := a 0 • x + a 1 • y
  map_add' a b := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul, mul_smul,smul_add,RingHom.id_apply]

theorem plane_pair (B : BilinForm Bit V) (h : B.IsAlt)
    {x y : V} (hxy : B x y = 1) (c : Fin 2 → Bit) :
    B (planeMap x y c) x = c 1 ∧ B (planeMap x y c) y = c 0 := by
  have hyx := ((symm_of_alt B h).eq y x).trans hxy
  constructor
  · change B (c 0 • x + c 1 • y) x = c 1
    simp [map_add,map_smul,h x,hyx]
  · change B (c 0 • x + c 1 • y) y = c 0
    simp [map_add,map_smul,h y,hxy]

theorem planeMap_injective (B : BilinForm Bit V) (h : B.IsAlt)
    {x y : V} (hxy : B x y = 1) : Function.Injective (planeMap x y) := by
  intro a b he
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact (plane_pair B h hxy a).2.symm.trans
      ((congrArg (fun v => B v y) he).trans (plane_pair B h hxy b).2)
  · have hj : j' = 0 := Subsingleton.elim _ _
    subst j'
    exact (plane_pair B h hxy a).1.symm.trans
      ((congrArg (fun v => B v x) he).trans (plane_pair B h hxy b).1)

theorem plane_nondegenerate (B : BilinForm Bit V) (h : B.IsAlt)
    {x y : V} (hxy : B x y = 1) :
    (B.restrict (LinearMap.range (planeMap x y))).Nondegenerate := by
  let W := LinearMap.range (planeMap x y)
  have hx : x ∈ W := by
    refine ⟨fun j => if j=0 then 1 else 0,?_⟩
    change (if (0 : Fin 2)=0 then (1 : Bit) else 0) • x +
      (if (1 : Fin 2)=0 then (1 : Bit) else 0) • y = x
    simp
  have hy : y ∈ W := by
    refine ⟨fun j => if j=1 then 1 else 0,?_⟩
    change (if (0 : Fin 2)=1 then (1 : Bit) else 0) • x +
      (if (1 : Fin 2)=1 then (1 : Bit) else 0) • y = y
    simp
  have hl (a : W) (ha : ∀ v : W, (B.restrict W) a v = 0) : a=0 := by
    obtain ⟨c,hc⟩ := a.property
    have h0 := ha ⟨y,hy⟩
    have h1 := ha ⟨x,hx⟩
    change B a.val y = 0 at h0
    change B a.val x = 0 at h1
    rw [← hc, (plane_pair B h hxy c).2] at h0
    rw [← hc, (plane_pair B h hxy c).1] at h1
    apply Subtype.ext
    change a.val = 0
    rw [← hc]
    change c 0 • x + c 1 • y=0
    simp [h0,h1]
  refine ⟨hl,?_⟩
  intro a ha
  apply hl
  intro z
  exact ((symm_of_alt B h).eq _ _).trans (ha z)

theorem finrank_even_aux (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V],
      ∀ (B : BilinForm Bit V), B.IsAlt → B.Nondegenerate →
        Module.finrank Bit V = n → ∃ t, n = 2*t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ B halt hnd hn
    by_cases h0 : n=0
    · exact ⟨0,by simp [h0]⟩
    have hx : ∃ x : V, x ≠ 0 := by
      by_contra! h
      have : Subsingleton V := ⟨fun x y => (h x).trans (h y).symm⟩
      apply h0
      rw [← hn]
      exact Module.finrank_zero_of_subsingleton
    obtain ⟨x,hx⟩ := hx
    have hy : ∃ y : V, B x y ≠ 0 := by
      by_contra! h
      exact hx (hnd.1 x h)
    obtain ⟨y,hy⟩ := hy
    have hxy : B x y = 1 := ((show ∀ z : Bit, z=0 ∨ z=1 by decide) (B x y)).resolve_left hy
    let W := LinearMap.range (planeMap x y)
    let O := B.orthogonal W
    have hr : Module.finrank Bit W = 2 := by
      rw [show W = LinearMap.range (planeMap x y) from rfl,
        LinearMap.finrank_range_of_inj (planeMap_injective B halt hxy),
        Module.finrank_pi, Fintype.card_fin]
    have hc := B.isCompl_orthogonal_of_restrict_nondegenerate
      (symm_of_alt B halt).isRefl (plane_nondegenerate B halt hxy)
    have hOrank : Module.finrank Bit O = n-2 := by
      change Module.finrank Bit (B.orthogonal W) = n-2
      rw [BilinForm.finrank_orthogonal hnd,hn,hr]
    have hsum := (Submodule.prodEquivOfIsCompl W O hc).finrank_eq
    rw [Module.finrank_prod,hr,hn] at hsum
    have hndO : (B.restrict O).Nondegenerate := by
      apply B.nondegenerate_restrict_of_disjoint_orthogonal (symm_of_alt B halt).isRefl
      change Disjoint (B.orthogonal W) (B.orthogonal (B.orthogonal W))
      rw [B.orthogonal_orthogonal hnd (symm_of_alt B halt).isRefl]
      exact hc.disjoint.symm
    obtain ⟨t,ht⟩ := ih (n-2) (by omega) O (B.restrict O)
      (fun a => halt a.val) hndO hOrank
    exact ⟨t+1,by omega⟩

theorem finrank_even [FiniteDimensional Bit V] (B : BilinForm Bit V)
    (h : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ t, Module.finrank Bit V = 2*t :=
  finrank_even_aux _ V B h hnd rfl

#print axioms finrank_even
end CubicQuadraticEven
