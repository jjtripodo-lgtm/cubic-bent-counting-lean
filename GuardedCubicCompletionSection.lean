module

public import GuardedCubicOrdinaryVanish
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GuardedCubic.Completion
open GuardedCubic

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y]

def completed (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (z : X × Y) : Bit :=
  f z.1 + E z.2 z.1

theorem mixed_completed (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (a b z : X × Y) :
    mixed (completed f E) a b z = mixed f a.1 b.1 z.1 + (E b.2) a.1 + (E a.2) b.1 := by
  simp only [mixed, completed, Prod.fst_add, Prod.snd_add, map_add,
    LinearMap.add_apply]
  ring_nf
  have h2 : (2 : Bit) = 0 := by decide
  have h4 : (4 : Bit) = 0 := by decide
  simp only [h2,h4,mul_zero,add_zero]

/-- All pairs with evaluation fixed by a linear section. The submodule includes
the whole kernel of the evaluation on its vertical factor. -/
def sectionSpace (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (L : X →ₗ[Bit] (X →ₗ[Bit] Bit)) : Submodule Bit (X × Y) :=
  LinearMap.ker ((E.comp (LinearMap.snd Bit X Y)) - (L.comp (LinearMap.fst Bit X Y)))

@[simp] theorem mem_sectionSpace {E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)}
    {L : X →ₗ[Bit] (X →ₗ[Bit] Bit)} (z : X × Y) :
    z ∈ sectionSpace E L ↔ E z.2 = L z.1 := by
  simp [sectionSpace, sub_eq_zero]

def OrdinaryOn (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (U : Submodule Bit (X × Y)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ z, mixed (completed f E) a b z = 0

def SymmetricSection (f : X → Bit) (L : X →ₗ[Bit] (X →ₗ[Bit] Bit)) : Prop :=
  ∀ u v z, mixed f u v z = L v u + L u v

theorem ordinary_section_iff (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (L : X →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    OrdinaryOn f E (sectionSpace E L) ↔ SymmetricSection f L := by
  constructor
  · intro h u v z
    obtain ⟨y,hy⟩ := hE (L u)
    obtain ⟨t,ht⟩ := hE (L v)
    have hh := h (u,y) ((mem_sectionSpace _).2 hy) (v,t) ((mem_sectionSpace _).2 ht) (z,0)
    rw [mixed_completed] at hh
    change mixed f u v z + E t u + E y v = 0 at hh
    rw [hy,ht,add_assoc] at hh
    calc
      mixed f u v z = (mixed f u v z + (L v u + L u v)) + (L v u + L u v) := by
        rw [add_assoc, bit_add_self, add_zero]
      _ = L v u + L u v := by rw [hh,zero_add]
  · intro h a ha b hb z
    rw [mem_sectionSpace] at ha hb
    rw [mixed_completed, ha, hb, h, add_assoc, bit_add_self]

theorem ordinary_section_iff_symmetric_of_zero (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (L : X →ₗ[Bit] (X →ₗ[Bit] Bit))
    (hE : Function.Surjective E) (hf : ∀ u v z, mixed f u v z = 0) :
    OrdinaryOn f E (sectionSpace E L) ↔ ∀ u v, L v u = L u v := by
  rw [ordinary_section_iff f E L hE]
  constructor
  · intro h u v
    have hh : 0 = L v u + L u v := (hf u v 0).symm.trans (h u v 0)
    calc
      L v u = (L v u + L u v) + L u v := by rw [add_assoc,bit_add_self,add_zero]
      _ = L u v := by rw [← hh,zero_add]
  · intro h u v z
    rw [hf,h u v,bit_add_self]

/-- The evaluation of a lift is independent of the lift whenever vertical
membership exactly equals the evaluation kernel. -/
theorem lift_eval_unique (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (U : Submodule Bit (X × Y)) (hk : ∀ y, ((0,y) : X × Y) ∈ U ↔ E y = 0)
    {x : X} {y t : Y} (hy : (x,y) ∈ U) (ht : (x,t) ∈ U) :
    E y = E t := by
  have hm := U.sub_mem hy ht
  change ((x-x,y-t) : X × Y) ∈ U at hm
  rw [sub_self] at hm
  have hh := (hk _).mp hm
  rwa [map_sub,sub_eq_zero] at hh

noncomputable def chosenSection (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (U : Submodule Bit (X × Y)) (hk : ∀ y, ((0,y) : X × Y) ∈ U ↔ E y = 0)
    (hs : ∀ x : X, ∃ y : Y, (x,y) ∈ U) : X →ₗ[Bit] (X →ₗ[Bit] Bit) where
  toFun x := E (Classical.choose (hs x))
  map_add' x x' := by
    have hy := Classical.choose_spec (hs x)
    have hz := Classical.choose_spec (hs x')
    have hsum := U.add_mem hy hz
    change ((x + x', Classical.choose (hs x) + Classical.choose (hs x')) : X × Y) ∈ U at hsum
    rw [lift_eval_unique E U hk (Classical.choose_spec (hs (x+x'))) hsum, map_add]
  map_smul' c x := by
    have hy := Classical.choose_spec (hs x)
    have hm := U.smul_mem c hy
    change ((c • x, c • Classical.choose (hs x)) : X × Y) ∈ U at hm
    rw [lift_eval_unique E U hk (Classical.choose_spec (hs (c • x))) hm, map_smul]
    rfl

theorem sectionSpace_chosen (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (U : Submodule Bit (X × Y)) (hk : ∀ y, ((0,y) : X × Y) ∈ U ↔ E y = 0)
    (hs : ∀ x : X, ∃ y : Y, (x,y) ∈ U) :
    sectionSpace E (chosenSection E U hk hs) = U := by
  ext z
  rw [mem_sectionSpace]
  change E z.2 = E (Classical.choose (hs z.1)) ↔ z ∈ U
  constructor
  · intro he
    let y := Classical.choose (hs z.1)
    have hy : (z.1,y) ∈ U := Classical.choose_spec (hs z.1)
    have hh : E (z.2-y) = 0 := by rw [map_sub, sub_eq_zero]; exact he
    have hm := U.add_mem ((hk (z.2-y)).mpr hh) hy
    change ((0+z.1,z.2-y+y) : X × Y) ∈ U at hm
    simpa only [zero_add, sub_add_cancel, Prod.eta] using hm
  · intro h
    exact lift_eval_unique E U hk h (Classical.choose_spec (hs z.1))

theorem sectionSpace_injective (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit))
    (hE : Function.Surjective E) : Function.Injective (sectionSpace E) := by
  intro L L' h
  ext x
  obtain ⟨y,hy⟩ := hE (L x)
  have hm : (x,y) ∈ sectionSpace E L := (mem_sectionSpace _).mpr hy
  rw [h,mem_sectionSpace] at hm
  exact congrArg (fun z : X →ₗ[Bit] Bit => z _) (hy.symm.trans hm)

def OrdinaryFullVertical (f : X → Bit) (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) :=
  {U : Submodule Bit (X × Y) // OrdinaryOn f E U ∧
    (∀ y, ((0,y) : X × Y) ∈ U ↔ E y = 0) ∧
    (∀ x : X, ∃ y : Y, (x,y) ∈ U)}

noncomputable def ordinaryOfSection (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E)
    (L : {L : X →ₗ[Bit] (X →ₗ[Bit] Bit) // SymmetricSection f L}) :
    OrdinaryFullVertical f E :=
  ⟨sectionSpace E L.val, (ordinary_section_iff f E L.val hE).mpr L.property,
    (fun y => by simp),
    fun x => let ⟨y,hy⟩ := hE (L.val x); ⟨y,(mem_sectionSpace _).2 hy⟩⟩

/-- Exact bijection of ordinary subspaces, with fixed full vertical kernel
and surjective first projection, and their evaluation sections. -/
noncomputable def ordinaryFullVerticalEquiv (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (hE : Function.Surjective E) :
    {L : X →ₗ[Bit] (X →ₗ[Bit] Bit) // SymmetricSection f L} ≃ OrdinaryFullVertical f E where
  toFun := ordinaryOfSection f E hE
  invFun U :=
    ⟨chosenSection E U.val U.property.2.1 U.property.2.2,
     (ordinary_section_iff f E _ hE).mp
       ((sectionSpace_chosen E U.val U.property.2.1 U.property.2.2).symm ▸ U.property.1)⟩
  left_inv L := by
    apply Subtype.ext
    apply sectionSpace_injective E hE
    let U := ordinaryOfSection f E hE L
    exact sectionSpace_chosen E U.val U.property.2.1 U.property.2.2
  right_inv U := by
    apply Subtype.ext
    exact sectionSpace_chosen E U.val U.property.2.1 U.property.2.2

theorem ordinary_vertical_le_ker (f : X → Bit)
    (E : Y →ₗ[Bit] (X →ₗ[Bit] Bit)) (U : Submodule Bit (X × Y))
    (hU : OrdinaryOn f E U) (hs : ∀ x : X, ∃ y : Y, (x,y) ∈ U)
    (y : Y) (hy : ((0,y) : X × Y) ∈ U) : E y = 0 := by
  ext x
  obtain ⟨t,ht⟩ := hs x
  have hh := hU (0,y) hy (x,t) ht (0,0)
  rw [mixed_completed, mixed_zero_left] at hh
  simpa using hh

#print axioms ordinaryFullVerticalEquiv
#print axioms ordinary_vertical_le_ker
#print axioms sectionSpace_chosen
#print axioms sectionSpace_injective
#print axioms mixed_completed
#print axioms ordinary_section_iff
#print axioms ordinary_section_iff_symmetric_of_zero
end GuardedCubic.Completion
