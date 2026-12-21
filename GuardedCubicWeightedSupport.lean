module

public import GuardedCubicLineEquiv
public import CubicShadowFiniteWeight
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Dimension
variable {I : Type*} [Fintype I] [DecidableEq I]

def goodSupport (T : Finset (I × I × I)) : Type _ :=
  {S : Finset I // ∀ t ∈ T, (¬ (t.1 ∈ S ∧ t.2.1 ∈ S)) ∧
    (¬ (t.1 ∈ S ∧ t.2.2 ∈ S)) ∧ (¬ (t.2.1 ∈ S ∧ t.2.2 ∈ S))}

def lineSupport (g : I → Block) : Finset I :=
  Finset.univ.filter (fun i => (g i).1 = 1)

omit [DecidableEq I] in
@[simp] theorem mem_lineSupport {g : I → Block} {i : I} :
    i ∈ lineSupport g ↔ (g i).1 = 1 := by simp [lineSupport]

def supportOf (T : Finset (I × I × I)) (g : LineChoice I T) : goodSupport T :=
  ⟨lineSupport g.val, fun t ht => by simpa only [mem_lineSupport, noActivePair] using g.property.2 t ht⟩

def literalLineFiber (S : Finset I) : Type _ :=
  {g : I → Block // (∀ i, g i ≠ 0) ∧ (∀ i, i ∈ S ↔ (g i).1 = 1)}

def literalFiberEquiv (T : Finset (I × I × I)) (S : goodSupport T) :
    {g : LineChoice I T // supportOf T g = S} ≃ literalLineFiber S.val where
  toFun g := ⟨g.val.val, g.val.property.1, fun i => by
    have hh : lineSupport g.val.val = S.val := congrArg Subtype.val g.property
    rw [← hh, mem_lineSupport]⟩
  invFun g := ⟨⟨g.val, g.property.1,fun t ht => by
    simpa only [noActivePair, ← g.property.2] using S.property t ht⟩, by
      apply Subtype.ext
      ext i
      exact mem_lineSupport.trans (g.property.2 i).symm⟩
  left_inv := by intro g; rfl
  right_inv := by intro g; rfl

def literalSupportEquiv (T : Finset (I × I × I)) :
    LineChoice I T ≃ Σ S : goodSupport T, literalLineFiber S.val :=
  (Equiv.sigmaFiberEquiv (supportOf T)).symm.trans
    (Equiv.sigmaCongrRight (literalFiberEquiv T))

noncomputable instance goodSupportFintype (T : Finset (I × I × I)) :
    Fintype (goodSupport T) := by
  classical
  unfold goodSupport
  infer_instance

instance literalLineFiberFinite (S : Finset I) : Finite (literalLineFiber S) := by
  unfold literalLineFiber
  infer_instance

theorem card_lineChoice_eq_sum_fiber (T : Finset (I × I × I)) :
    Nat.card (LineChoice I T) =
      ∑ S : goodSupport T, Nat.card (literalLineFiber S.val) := by
  rw [Nat.card_congr (literalSupportEquiv T), Nat.card_sigma]

theorem card_top_eq_sum_fiber [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    Nat.card (TopRelaxed I T) =
      ∑ S : goodSupport T, Nat.card (literalLineFiber S.val) := by
  rw [topRelaxed_card_eq_lineChoice T hT, card_lineChoice_eq_sum_fiber]

def bitBoolEquiv : Bit ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by
    rcases bit_zero_or_one b with h | h
    · subst b; decide
    · subst b; decide
  right_inv b := by cases b <;> decide

def blockBoolEquiv : Block ≃ (Bool × Bool × Bool) :=
  Equiv.prodCongr bitBoolEquiv (Equiv.prodCongr bitBoolEquiv bitBoolEquiv)

theorem blockBool_zero : blockBoolEquiv 0 = (false,false,false) := by decide

theorem blockBool_fst (b : Block) : (blockBoolEquiv b).1 = decide (b.1 = 1) := rfl

def literalLineFiberEquivBool (S : Finset I) :
    literalLineFiber S ≃ CubicShadowFinite.Fixed S where
  toFun g i := ⟨⟨blockBoolEquiv (g.val i), by
      intro hn
      exact g.property.1 i (blockBoolEquiv.injective (hn.trans blockBool_zero.symm))⟩,
    by
      rw [blockBool_fst]
      exact decide_eq_decide.mpr (g.property.2 i).symm⟩
  invFun g := ⟨fun i => blockBoolEquiv.symm (g i).val.val, by
    constructor
    · intro i hz
      apply (g i).val.property
      exact (blockBoolEquiv.apply_symm_apply _).symm.trans
        ((congrArg blockBoolEquiv hz).trans blockBool_zero)
    · intro i
      have h' : decide ((blockBoolEquiv.symm (g i).val.val).1 = 1) = decide (i ∈ S) := by
        rw [← blockBool_fst, Equiv.apply_symm_apply]
        exact (g i).property
      exact (decide_eq_decide.mp h').symm⟩
  left_inv g := by apply Subtype.ext; funext i; exact blockBoolEquiv.symm_apply_apply _
  right_inv g := by
    funext i
    apply Subtype.ext
    apply Subtype.ext
    exact blockBoolEquiv.apply_symm_apply _

theorem card_literalLineFiber (S : Finset I) :
    Nat.card (literalLineFiber S) = 4 ^ S.card * 3 ^ (Fintype.card I - S.card) := by
  rw [Nat.card_congr (literalLineFiberEquivBool S), Nat.card_eq_fintype_card,
    CubicShadowFinite.fixed_card]

theorem card_top_eq_weighted_support [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    Nat.card (TopRelaxed I T) =
      ∑ S : goodSupport T, 4 ^ S.val.card * 3 ^ (Fintype.card I - S.val.card) := by
  rw [card_top_eq_sum_fiber T hT]
  exact Finset.sum_congr rfl (fun S _ => card_literalLineFiber S.val)

#print axioms literalLineFiberEquivBool
#print axioms card_top_eq_weighted_support
#print axioms card_top_eq_sum_fiber
end GuardedCubic.Dimension
