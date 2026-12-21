module

public import GuardedCubicLiteralDimension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Dimension
open GuardedCubic.Symbol
variable {I : Type*}

theorem bit_zero_or_one : ∀ z : Bit, z = 0 ∨ z = 1 := by decide

theorem surj_of_inj_finrank {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : V →ₗ[K] W)
    (hj : Function.Injective f) (he : Module.finrank K V = Module.finrank K W) :
    Function.Surjective f := by
  let _ : FiniteDimensional K V := Module.Finite.of_injective f hj
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) he).mp hj

theorem compressed_surj_of_symbol [Fintype I] (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullSymbol terms a.val b.val w = 0)
    (hd : Module.finrank Bit A = Fintype.card I) :
    Function.Surjective (compressed A) := by
  classical
  have hh : Module.finrank Bit A = Module.finrank Bit (I → Bit) := by
    rw [Module.finrank_pi]
    exact hd
  suffices hj : Function.Injective (compressed A) by
    exact surj_of_inj_finrank (K := Bit) (V := A) (W := I → Bit) (compressed A) hj hh
  apply compress_injective
  · intro i hi a hx
    obtain ⟨b,hb⟩ := hi
    have hb1 := (bit_zero_or_one _).resolve_left hb
    apply zero_inactive_pair (b.val i) (a.val i) hb1 (hx i)
    · rw [← fullSymbol_atBlock terms b.val a.val i (0,1,0) (Or.inr rfl)]
      exact h b a _
    · rw [← fullSymbol_atBlock terms b.val a.val i (0,0,1) (Or.inr rfl)]
      exact h b a _
  · intro i a b ha _
    apply projected_kernel_line
    rw [← fullSymbol_atBlock terms a.val b.val i (1,0,0) (Or.inl ha)]
    exact h a b _

def oneHot [DecidableEq I] (i : I) : I → Bit := fun j => if j = i then 1 else 0

theorem active_fst (A : Submodule Bit (I → Block)) (a : A) (i : I)
    (h : active A i) : (compressed A a) i = (a.val i).1 := by
  classical
  simp [compressed, h]

theorem inactive_fst (A : Submodule Bit (I → Block)) (a : A) (i : I)
    (h : ¬ active A i) : (a.val i).1 = 0 := by
  by_contra hn
  exact h ⟨a, hn⟩

noncomputable def inactiveRead (A : Submodule Bit (I → Block)) (a : A) (i : I) : Bit := by
  classical
  exact if kernelHasY A i then (a.val i).2.1 else (a.val i).2.2

theorem inactive_bit (A : Submodule Bit (I → Block)) (a : A) (i : I)
    (h : ¬ active A i) :
    (compressed A a) i =
      inactiveRead A a i := by
  classical
  simp [compressed, h, inactiveRead]

theorem of_hot_inactive_baseZero [DecidableEq I]
    (A : Submodule Bit (I → Block)) (a : A) (i : I)
    (ha : compressed A a = oneHot i) (hi : ¬ active A i) :
    baseZero a := by
  intro j
  by_cases hj : active A j
  · have hji : j ≠ i := fun he => hi (he ▸ hj)
    rw [← active_fst A a j hj, ha]
    simp [oneHot, hji]
  · exact inactive_fst A a j hj

theorem oneHot_support [Fintype I] [DecidableEq I] (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullSymbol terms a.val b.val w = 0)
    (a b : A) (i j : I) (hne : j ≠ i)
    (ha : compressed A a = oneHot i) (hb : compressed A b = oneHot j) :
    a.val j = 0 := by
  have hca : (compressed A a) j = 0 := by simp [ha, oneHot, hne]
  have hcb : (compressed A b) j = 1 := by simp [hb, oneHot]
  by_cases hj : active A j
  · have hax := (active_fst A a j hj).symm.trans hca
    have hbx := (active_fst A b j hj).symm.trans hcb
    apply Prod.ext hax
    apply zero_inactive_pair (b.val j) (a.val j) hbx hax
    · rw [← fullSymbol_atBlock terms b.val a.val j (0,1,0) (Or.inr rfl)]
      exact h b a _
    · rw [← fullSymbol_atBlock terms b.val a.val j (0,0,1) (Or.inr rfl)]
      exact h b a _
  · have hbx := of_hot_inactive_baseZero A b j hb hj
    have hs := h b a (atBlock j (1,0,0))
    rw [fullSymbol_atBlock terms b.val a.val j (1,0,0) (Or.inl hbx)] at hs
    have hca' := (inactive_bit A a j hj).symm.trans hca
    have hcb' := (inactive_bit A b j hj).symm.trans hcb
    apply Prod.ext (inactive_fst A a j hj)
    unfold inactiveRead at hca' hcb'
    rcases projected_kernel_line (b.val j) (a.val j) hs with hzero | hzero | heq
    · rw [hzero] at hcb'
      split at hcb' <;> exact False.elim (zero_ne_one hcb')
    · exact hzero
    · rw [heq, hca'] at hcb'
      exact False.elim (zero_ne_one hcb')

theorem target_line [Fintype I] [DecidableEq I] (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullSymbol terms a.val b.val w = 0)
    (a b : A) (j : I)
    (hb : compressed A b = oneHot j) :
    a.val j = 0 ∨ a.val j = b.val j := by
  have hcb : (compressed A b) j = 1 := by simp [hb, oneHot]
  by_cases hj : active A j
  · have hbx := (active_fst A b j hj).symm.trans hcb
    have hz (c : A) (hcx : (c.val j).1 = 0) : c.val j = 0 := by
      apply Prod.ext hcx
      apply zero_inactive_pair (b.val j) (c.val j) hbx hcx
      · rw [← fullSymbol_atBlock terms b.val c.val j (0,1,0) (Or.inr rfl)]
        exact h b c _
      · rw [← fullSymbol_atBlock terms b.val c.val j (0,0,1) (Or.inr rfl)]
        exact h b c _
    rcases bit_zero_or_one (a.val j).1 with hax | hax
    · exact Or.inl (hz a hax)
    · have hac : ((a-b).val j).1 = 0 := by
        change (a.val j).1 - (b.val j).1 = 0
        rw [hax,hbx,sub_self]
      have hzero := hz (a-b) hac
      change a.val j - b.val j = 0 at hzero
      exact Or.inr (sub_eq_zero.mp hzero)
  · have hbx := of_hot_inactive_baseZero A b j hb hj
    have hs := h b a (atBlock j (1,0,0))
    rw [fullSymbol_atBlock terms b.val a.val j (1,0,0) (Or.inl hbx)] at hs
    have hcb' := (inactive_bit A b j hj).symm.trans hcb
    unfold inactiveRead at hcb'
    rcases projected_kernel_line (b.val j) (a.val j) hs with hzero | hzero | heq
    · rw [hzero] at hcb'
      split at hcb' <;> exact False.elim (zero_ne_one hcb')
    · exact Or.inl (Prod.ext (inactive_fst A a j hj) hzero)
    · exact Or.inr (Prod.ext ((inactive_fst A a j hj).trans (hbx j).symm) heq.symm)

/-- Equality gives exactly a direct product of one nonzero binary line per block. -/
theorem top_product_of_symbol [Fintype I] (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullSymbol terms a.val b.val w = 0)
    (hd : Module.finrank Bit A = Fintype.card I) :
    ∃ g : I → Block, (∀ i, g i ≠ 0) ∧
      ∀ x : I → Block, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i := by
  classical
  have hs := compressed_surj_of_symbol A terms h hd
  choose q hq using fun i : I => hs (oneHot i)
  refine ⟨fun i => (q i).val i, ?_, ?_⟩
  · intro i hz
    change (q i).val i = 0 at hz
    have hc : (compressed A (q i)) i = 1 := by simp [hq, oneHot]
    by_cases hi : active A i
    · rw [active_fst A (q i) i hi, hz] at hc
      exact zero_ne_one hc
    · rw [inactive_bit A (q i) i hi] at hc
      unfold inactiveRead at hc
      split at hc <;> rw [hz] at hc <;> exact zero_ne_one hc
  · intro x
    constructor
    · intro hx i
      exact target_line A terms h ⟨x,hx⟩ (q i) i (hq i)
    · intro hx
      let piece (i : I) : I → Block := if x i = 0 then 0 else (q i).val
      have hm : ∀ i, piece i ∈ A := by
        intro i
        by_cases hi : x i = 0
        · simp [piece, hi]
        · simp [piece, hi]
      have hsumm := A.sum_mem (t := Finset.univ) (fun i _ => hm i)
      have he : (∑ i, piece i) = x := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rcases hx j with hz | hg
          · simp [piece, hz]
          · by_cases hj : x j = 0
            · simp [piece, hj]
            · simpa [piece, hj] using hg.symm
        · intro i _ hij
          have hh := oneHot_support A terms h (q i) (q j) i j (Ne.symm hij) (hq i) (hq j)
          by_cases hi : x i = 0 <;> simp [piece, hi, hh]
        · simp
      exact he ▸ hsumm

theorem top_product_of_guardedValue [Fintype I] (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w,
       guardedValue terms (w + a.val + b.val) + guardedValue terms (w + a.val) +
       guardedValue terms (w + b.val) + guardedValue terms w =
       guardedValue terms (0 + a.val + b.val) + guardedValue terms (0 + a.val) +
       guardedValue terms (0 + b.val) + guardedValue terms 0)
    (hd : Module.finrank Bit A = Fintype.card I) :
    ∃ g : I → Block, (∀ i, g i ≠ 0) ∧
      ∀ x : I → Block, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i := by
  apply top_product_of_symbol A terms _ hd
  intro a b w
  have hw := h a b w
  rw [← fullMixed_eq_literal terms a.val b.val w,
      ← fullMixed_eq_literal terms a.val b.val 0,
      fullMixed_affine, add_eq_left] at hw
  exact hw

theorem top_product_generator_unique {A : Submodule Bit (I → Block)}
    (g g' : I → Block) (hg : ∀ i, g i ≠ 0)
    (hp : ∀ x : I → Block, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i)
    (hp' : ∀ x : I → Block, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g' i) : g = g' := by
  have hmem := (hp g).mpr (fun _ => Or.inr rfl)
  funext i
  exact ((hp' g).mp hmem i).resolve_left (hg i)

#print axioms top_product_generator_unique
#print axioms top_product_of_guardedValue
#print axioms top_product_of_symbol
#print axioms target_line
#print axioms oneHot_support
end GuardedCubic.Dimension
