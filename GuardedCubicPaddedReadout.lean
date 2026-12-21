module

public import GuardedCubicPaddedEndpoint
public import CubicPaddedRadixCore
public import CubicBentSubspaceGradeCard

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Completion

variable {X : Type*} [AddCommGroup X] [Module Bit X] [Finite X]

noncomputable def gradeCount (f : X → Bit) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun W : RelaxedSubspace f => Module.finrank Bit W.val = j)).card

theorem gradeCount_eq_card (f : X → Bit) (j : ℕ) :
    gradeCount f j =
      Nat.card {W : Submodule Bit X // Module.finrank Bit W = j ∧ RelaxedProjection f W} := by
  classical
  let s := (Finset.univ : Finset (RelaxedSubspace f)).filter
    (fun W => Module.finrank Bit W.val = j)
  let e : (↥s) ≃ {W : Submodule Bit X // Module.finrank Bit W = j ∧ RelaxedProjection f W} :=
    { toFun := fun w => ⟨w.val.val, (Finset.mem_filter.mp w.property).2, w.val.property⟩
      invFun := fun w => ⟨⟨w.val,w.property.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property.1⟩⟩
      left_inv := fun w => Subtype.ext (Subtype.ext rfl)
      right_inv := fun w => Subtype.ext rfl }
  change s.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

theorem gradeCount_le (f : X → Bit) (j : ℕ) :
    gradeCount f j ≤ 2^(Module.finrank Bit X*j) := by
  rw [gradeCount_eq_card]
  exact CubicBent.subspace_grade_card_le X (RelaxedProjection f) j

theorem gradeCount_vanishes (f : X → Bit) (b j : ℕ)
    (hb : ∀ W : RelaxedSubspace f, Module.finrank Bit W.val ≤ b) (hj : b < j) :
    gradeCount f j = 0 := by
  classical
  unfold gradeCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  have h := (Finset.mem_filter.mp hW).2
  exact (Nat.not_le_of_lt hj) (h ▸ hb W)

theorem sum_by_grade (f : X → Bit) (e : ℕ)
    (he : ∀ W : RelaxedSubspace f, Module.finrank Bit W.val ≤ e)
    (w : ℕ → ℕ) :
    (∑ W : RelaxedSubspace f, w (Module.finrank Bit W.val)) =
      ∑ j ∈ Finset.range (e+1), gradeCount f j * w j := by
  classical
  have hm (W : RelaxedSubspace f) (_ : W ∈ Finset.univ) :
      Module.finrank Bit W.val ∈ Finset.range (e+1) := by
    simp only [Finset.mem_range]; exact Nat.lt_succ_of_le (he W)
  rw [← Finset.sum_fiberwise_of_maps_to' hm w]
  apply Finset.sum_congr rfl
  intro j _
  simp [gradeCount]

def radixPadLength (e b : ℕ) := e*b+b*(b+1)/2+2

def paddingProduct (r : ℕ) := ∏ i ∈ Finset.range r, (1+2^(i+1))

/-- Exact highest rank coefficient from a single literal padded ordinary
count, whenever an independently proved rank bound b for f is supplied.
No evaluation oracle or algorithmic resource claim is assumed. -/
theorem extract_from_paddedDot (ι : Type*) [Fintype ι] (f : (ι → Bit) → Bit) (b : ℕ)
    (hb : b ≤ Fintype.card ι)
    (hcap : ∀ W : RelaxedSubspace f, Module.finrank Bit W.val ≤ b) :
    let r := radixPadLength (Fintype.card ι) b
    Nat.card (CompletedOrdinary (padSource (Z := (Fin r → Bit)) f) (paddedDot ι (Fin r))) /
      paddingProduct r / (2^r)^b / 2 ^ (b*(b+1)/2) = gradeCount f b := by
  classical
  dsimp only
  let e := Fintype.card ι
  let r := radixPadLength e b
  let N := Nat.card (CompletedOrdinary (padSource (Z := (Fin r → Bit)) f) (paddedDot ι (Fin r)))
  change N / paddingProduct r / (2^r)^b / 2^(b*(b+1)/2) = _
  have hL : 0 < paddingProduct r := Finset.prod_pos (fun _ _ => by positivity)
  apply CubicPaddedRadixCore.padded_radix_extract e b (paddingProduct r) N (gradeCount f) hb hL
  · intro j hj
    exact gradeCount_vanishes f b j hcap hj
  · intro j hj
    have h := gradeCount_le f j
    rw [Module.finrank_pi] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e (Nat.le_of_lt hj)))
  · have ha : ∀ W : RelaxedSubspace f, Module.finrank Bit W.val ≤ e :=
      fun W => (hcap W).trans hb
    change N = paddingProduct r * _
    rw [show N = paddingProduct r *
      ∑ A : RelaxedSubspace f,
        2^(triangle (Module.finrank Bit A.val) + Module.finrank Bit A.val*r) from
      card_paddedDot_product ι r f]
    rw [sum_by_grade f e ha (fun j => 2^(triangle j+j*r))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change gradeCount f j * 2 ^ (triangle j + j*r) =
      (gradeCount f j * 2 ^ (j*(j+1)/2)) * (2^r)^j
    rw [← pow_mul, mul_comm r j, mul_assoc, ← pow_add]
    rfl

#print axioms extract_from_paddedDot
#print axioms gradeCount_le
end GuardedCubic.Completion
