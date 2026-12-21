module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open scoped BigOperators
namespace CubicQuadraticFrame
open LinearMap (BilinForm)

abbrev Bit := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module Bit V]

abbrev Frame (B : BilinForm Bit V) (k : Nat) :=
  {x : Fin k → V // LinearIndependent Bit x ∧ ∀ i j, B (x i) (x j) = 0}

def space {B : BilinForm Bit V} {k : Nat} (x : Frame B k) : Submodule Bit V :=
  Submodule.span Bit (Set.range x.val)

abbrev Next {B : BilinForm Bit V} {k : Nat} (x : Frame B k) :=
  {v : B.orthogonal (space x) // v.val ∉ space x}

theorem span_le_orthogonal {B : BilinForm Bit V} {k : Nat} (x : Frame B k) :
    space x ≤ B.orthogonal (space x) := by
  have hx (i : Fin k) : x.val i ∈ B.orthogonal (space x) := by
    rw [BilinForm.mem_orthogonal_iff]
    intro v hv
    change v ∈ Submodule.span Bit (Set.range x.val) at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j,rfl⟩; exact x.property.2 j i
    · exact map_zero (B.flip (x.val i))
    · intro a b _ _ ha hb
      change (B.flip (x.val i)) (a+b)=0
      rw [map_add, show (B.flip (x.val i)) a = 0 from ha,
        show (B.flip (x.val i)) b = 0 from hb, add_zero]
    · intro a v _ hv
      change (B.flip (x.val i)) (a • v)=0
      rw [map_smul, show (B.flip (x.val i)) v = 0 from hv, smul_zero]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)

def snoc {k : Nat} (v : Fin k → V) (y : V) : Fin (k+1) → V :=
  Fin.snoc (α := fun _ : Fin (k+1) => V) v y

theorem snoc_frame_iff (B : BilinForm Bit V) (hB : B.IsAlt)
    {k : Nat} (v : Fin k → V) (y : V) :
    (LinearIndependent Bit (snoc v y) ∧ ∀ i j, B (snoc v y i) (snoc v y j)=0) ↔
    ((LinearIndependent Bit v ∧ ∀ i j, B (v i) (v j)=0) ∧
       y ∈ B.orthogonal (Submodule.span Bit (Set.range v)) ∧
       y ∉ Submodule.span Bit (Set.range v)) := by
  have hs (i : Fin k) : snoc v y i.castSucc = v i := Fin.snoc_castSucc ..
  have hl : snoc v y (Fin.last k) = y := Fin.snoc_last ..
  constructor
  · intro h
    have hi := linearIndependent_finSnoc.mp h.1
    refine ⟨⟨hi.1,fun i j => by simpa only [hs] using h.2 i.castSucc j.castSucc⟩,?_,hi.2⟩
    rw [BilinForm.mem_orthogonal_iff]
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i,rfl⟩
      simpa only [hs,hl] using h.2 i.castSucc (Fin.last k)
    · exact map_zero (B.flip y)
    · intro s t _ _ hs ht
      change (B.flip y) (s+t)=0
      rw [map_add, show (B.flip y) s = 0 from hs, show (B.flip y) t = 0 from ht, add_zero]
    · intro c s _ hs
      change (B.flip y) (c • s)=0
      rw [map_smul, show (B.flip y) s = 0 from hs, smul_zero]
  · rintro ⟨⟨hlin,hpair⟩,ho,hn⟩
    refine ⟨linearIndependent_finSnoc.mpr ⟨hlin,hn⟩,?_⟩
    have hz (i : Fin k) : B (v i) y = 0 :=
      (BilinForm.mem_orthogonal_iff.mp ho) _ (Submodule.subset_span (Set.mem_range_self i))
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simpa only [hl] using hB y
    · rw [hl,hs, ← hB.neg_eq, hz, neg_zero]
    · simpa only [hl,hs] using hz a
    · simpa only [hs] using hpair a b

theorem next_heq {B : BilinForm Bit V} {k : Nat} {x x' : Frame B k}
    (h : x=x') (a : Next x) (b : Next x') (e : a.val.val = b.val.val) : HEq a b := by
  subst x'
  exact heq_of_eq (Subtype.ext (Subtype.ext e))

def frameSuccEquiv (B : BilinForm Bit V) (hB : B.IsAlt) (k : Nat) :
    Frame B (k+1) ≃ Σ x : Frame B k, Next x where
  toFun z := by
    let t := Fin.init z.val
    let u := z.val (Fin.last k)
    have he : snoc t u = z.val := Fin.snoc_init_self z.val
    have hp := (snoc_frame_iff B hB t u).mp (he.symm ▸ z.property)
    exact ⟨⟨t,hp.1⟩,⟨⟨u,hp.2.1⟩,hp.2.2⟩⟩
  invFun z := ⟨snoc z.1.val z.2.val.val,
    (snoc_frame_iff B hB _ _).mpr ⟨z.1.property,z.2.val.property,z.2.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact Fin.snoc_init_self z.val
  right_inv z := by
    rcases z with ⟨⟨v,hv⟩,⟨⟨y,hy⟩,hn⟩⟩
    have hh : Fin.init (snoc v y) = v := Fin.init_snoc (α := fun _ : Fin (k+1) => V) y v
    apply Sigma.ext (Subtype.ext hh)
    exact next_heq (Subtype.ext hh) _ _ (Fin.snoc_last (α := fun _ : Fin (k+1) => V) y v)

section Count
variable [FiniteDimensional Bit V] [Finite V]

noncomputable local instance frameFintype (B : BilinForm Bit V) (k : Nat) :
    Fintype (Frame B k) := by
  unfold Frame
  exact Fintype.ofFinite _

noncomputable local instance nextFintype {B : BilinForm Bit V} {k : Nat} (x : Frame B k) :
    Fintype (Next x) := by
  unfold Next
  exact Fintype.ofFinite _

omit [FiniteDimensional Bit V] [Finite V] in
theorem space_rank {B : BilinForm Bit V} {k : Nat} (x : Frame B k) :
    Module.finrank Bit (space x) = k := by
  unfold space
  rw [finrank_span_eq_card x.property.1,Fintype.card_fin]

omit [FiniteDimensional Bit V] in
theorem next_card_general {B : BilinForm Bit V} {k : Nat} (x : Frame B k) :
    Fintype.card (Next x) = 2^(Module.finrank Bit (B.orthogonal (space x)))-2^k := by
  classical
  let W := space x
  let O := B.orthogonal W
  let : Fintype O := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  let : Fintype {v : O // v.val ∈ W} := Fintype.ofFinite _
  let e : {v : O // v.val ∈ W} ≃ W :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      invFun := fun w => ⟨⟨w.val,span_le_orthogonal x w.property⟩,w.property⟩
      left_inv := fun v => Subtype.ext (Subtype.ext rfl)
      right_inv := fun w => Subtype.ext rfl }
  rw [@Fintype.card_subtype_compl O _ (fun v : O => v.val ∈ W) _ (nextFintype x),
    Fintype.card_congr e]
  rw [Module.card_eq_pow_finrank (K := Bit) (V := O),
    Module.card_eq_pow_finrank (K := Bit) (V := W), ZMod.card]
  change 2 ^ Module.finrank Bit (B.orthogonal (space x)) - 2 ^ Module.finrank Bit (space x) = _
  rw [space_rank]

theorem next_card {B : BilinForm Bit V} (hnd : B.Nondegenerate) {k : Nat} (x : Frame B k) :
    Fintype.card (Next x) = 2^(Module.finrank Bit V-k)-2^k := by
  rw [next_card_general,BilinForm.finrank_orthogonal hnd,space_rank]

theorem frame_card_succ (B : BilinForm Bit V) (hB : B.IsAlt) (hnd : B.Nondegenerate) (k : Nat) :
    Fintype.card (Frame B (k+1)) =
      Fintype.card (Frame B k) * (2^(Module.finrank Bit V-k)-2^k) := by
  rw [Fintype.card_congr (frameSuccEquiv B hB k),Fintype.card_sigma]
  simp only [next_card hnd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

theorem frame_card (B : BilinForm Bit V) (hB : B.IsAlt) (hnd : B.Nondegenerate) (k : Nat) :
    Nat.card (Frame B k) = ∏ j ∈ Finset.range k, (2^(Module.finrank Bit V-j)-2^j) := by
  simp only [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
    let : Unique (Frame B 0) :=
      { default := ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩
        uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
    simp
  | succ k ih =>
    rw [frame_card_succ B hB hnd,ih,Finset.prod_range_succ]

omit [FiniteDimensional Bit V] in
theorem next_card_zero {k : Nat} (x : Frame (0 : BilinForm Bit V) k) :
    Fintype.card (Next x) = 2^(Module.finrank Bit V)-2^k := by
  have h : (0 : BilinForm Bit V).orthogonal (space x) = ⊤ := by
    ext y
    simp [BilinForm.mem_orthogonal_iff]
  rw [next_card_general,h,finrank_top]

omit [FiniteDimensional Bit V] in
theorem frame_card_zero (k : Nat) :
    Nat.card (Frame (0 : BilinForm Bit V) k) = ∏ j ∈ Finset.range k, (2^(Module.finrank Bit V)-2^j) := by
  simp only [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
    let : Unique (Frame (0 : BilinForm Bit V) 0) :=
      { default := ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩
        uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
    simp
  | succ k ih =>
    have ha : (0 : BilinForm Bit V).IsAlt := by intro x; rfl
    rw [Fintype.card_congr (frameSuccEquiv 0 ha k),Fintype.card_sigma,Finset.prod_range_succ,← ih]
    simp only [next_card_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

abbrev IsoSubspace (B : BilinForm Bit V) (k : ℕ) :=
  {W : Submodule Bit V // Module.finrank Bit W = k ∧ W ≤ B.orthogonal W}

def frameFromSubspace {B : BilinForm Bit V} {k : ℕ}
    (z : Σ W : IsoSubspace B k, Frame (0 : BilinForm Bit W.val) k) : Frame B k :=
  ⟨fun i => (z.2.val i).val, z.2.property.1.map' _ (Submodule.ker_subtype _),
    fun i j => (BilinForm.mem_orthogonal_iff.mp (z.1.property.2 (z.2.val j).property))
      _ (z.2.val i).property⟩

omit [Finite V] in
theorem frameFromSubspace_space {B : BilinForm Bit V} {k : ℕ}
    (z : Σ W : IsoSubspace B k, Frame (0 : BilinForm Bit W.val) k) :
    space (frameFromSubspace z) = z.1.val := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (z.2.val i).property)
  · rw [space_rank,z.1.property.1]

noncomputable def frameSubspaceEquiv (B : BilinForm Bit V) (k : ℕ) :
    (Σ W : IsoSubspace B k, Frame (0 : BilinForm Bit W.val) k) ≃ Frame B k :=
  Equiv.ofBijective frameFromSubspace ⟨by
    rintro ⟨U,x⟩ ⟨W,y⟩ h
    have hu := frameFromSubspace_space ⟨U,x⟩
    have hw := frameFromSubspace_space ⟨W,y⟩
    have he : U = W := Subtype.ext (hu.symm.trans ((congrArg space h).trans hw))
    subst W
    have hx : x = y := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact congrFun (congrArg Subtype.val h) i
    exact congrArg (fun a => Sigma.mk U a) hx,
  by
    intro x
    let W : IsoSubspace B k := ⟨space x,space_rank x,span_le_orthogonal x⟩
    let y (i : Fin k) : W.val := ⟨x.val i,Submodule.subset_span (Set.mem_range_self i)⟩
    have hy : LinearIndependent Bit y :=
      LinearIndependent.of_comp W.val.subtype x.property.1
    exact ⟨⟨W,⟨y,hy,fun _ _ => rfl⟩⟩,Subtype.ext rfl⟩⟩

theorem isoSubspace_card_mul (B : BilinForm Bit V) (hB : B.IsAlt) (hnd : B.Nondegenerate) (k : ℕ) :
    Nat.card (IsoSubspace B k) * (∏ j ∈ Finset.range k, (2^k-2^j)) =
      ∏ j ∈ Finset.range k, (2^(Module.finrank Bit V-j)-2^j) := by
  classical
  let : Finite (Submodule Bit V) :=
    Finite.of_injective (fun S : Submodule Bit V => (S : Set V)) SetLike.coe_injective
  let : Fintype (IsoSubspace B k) := by unfold IsoSubspace; exact Fintype.ofFinite _
  rw [← frame_card B hB hnd k,← Nat.card_congr (frameSubspaceEquiv B k),Nat.card_sigma]
  rw [Nat.card_eq_fintype_card]
  symm
  calc
    _ = ∑ W : IsoSubspace B k, (∏ j ∈ Finset.range k, (2^k-2^j)) := by
      apply Finset.sum_congr rfl
      intro W _
      rw [frame_card_zero,W.property.1]
    _ = _ := by simp

theorem isoSubspace_card (B : BilinForm Bit V) (hB : B.IsAlt) (hnd : B.Nondegenerate) (k : ℕ) :
    Nat.card (IsoSubspace B k) =
      (∏ j ∈ Finset.range k, (2^(Module.finrank Bit V-j)-2^j)) /
        (∏ j ∈ Finset.range k, (2^k-2^j)) := by
  have hp : 0 < ∏ j ∈ Finset.range k, (2^k-2^j) := by
    apply Finset.prod_pos
    intro j hj
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hj))
  rw [← isoSubspace_card_mul B hB hnd k, Nat.mul_div_cancel _ hp]

#print axioms isoSubspace_card
#print axioms frame_card
#print axioms frame_card_zero
#print axioms isoSubspace_card_mul
end Count
end CubicQuadraticFrame
