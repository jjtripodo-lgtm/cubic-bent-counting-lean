module

public import GuardedCubicDimension
public import GuardedCubicSymbol
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Dimension

variable {I : Type*} [Fintype I]
open GuardedCubic.Symbol in
def fullSymbol (terms : Finset (I × I × I)) (u v w : I → Block) : Bit :=
  (∑ j, triSymbol (u j) (v j) (w j)) +
  ∑ t ∈ terms, triSymbol ((u t.1).1,(u t.2.1).1,(u t.2.2).1)
                         ((v t.1).1,(v t.2.1).1,(v t.2.2).1)
                         ((w t.1).1,(w t.2.1).1,(w t.2.2).1)

def atBlock [DecidableEq I] (i : I) (x : Block) : I → Block :=
  fun j => if j = i then x else 0

open GuardedCubic.Symbol in
theorem fullSymbol_atBlock [DecidableEq I]
    (terms : Finset (I × I × I)) (u v : I → Block) (i : I) (x : Block)
    (hg : (∀ j, (u j).1 = 0) ∨ x.1 = 0) :
    fullSymbol terms u v (atBlock i x) = triSymbol (u i) (v i) x := by
  unfold fullSymbol
  have hlocal :
      (∑ j, triSymbol (u j) (v j) (atBlock i x j)) = triSymbol (u i) (v i) x := by
    rw [Finset.sum_eq_single i]
    · simp [atBlock]
    · intro j _ hji
      simp [atBlock, hji, triSymbol]
    · simp
  rw [hlocal, add_eq_left]
  apply Finset.sum_eq_zero
  intro t _
  rcases hg with hu | hx
  · simp [triSymbol, hu]
  · simp [atBlock, apply_ite Prod.fst, hx, triSymbol]

open GuardedCubic.Symbol in
theorem finrank_le_blocks_of_symbol (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullSymbol terms a.val b.val w = 0) :
    Module.finrank Bit A ≤ Fintype.card I := by
  classical
  apply finrank_le_blocks A
  · intro i hi a hx
    obtain ⟨b,hb⟩ := hi
    have hb1 : (b.val i).1 = 1 := by
      have hh : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
      exact (hh _).resolve_left hb
    apply zero_inactive_pair (b.val i) (a.val i) hb1 (hx i)
    · rw [← fullSymbol_atBlock terms b.val a.val i (0,1,0) (Or.inr rfl)]
      exact h b a _
    · rw [← fullSymbol_atBlock terms b.val a.val i (0,0,1) (Or.inr rfl)]
      exact h b a _
  · intro i a b ha _
    apply projected_kernel_line
    rw [← fullSymbol_atBlock terms a.val b.val i (1,0,0) (Or.inl ha)]
    exact h a b _

open GuardedCubic.Symbol in
def fullMixed (terms : Finset (I × I × I)) (u v w : I → Block) : Bit :=
  (∑ j, triMixed (u j) (v j) (w j)) +
  ∑ t ∈ terms, triMixed ((u t.1).1,(u t.2.1).1,(u t.2.2).1)
                        ((v t.1).1,(v t.2.1).1,(v t.2.2).1)
                        ((w t.1).1,(w t.2.1).1,(w t.2.2).1)

open GuardedCubic.Symbol in
theorem fullMixed_affine (terms : Finset (I × I × I)) (u v w : I → Block) :
    fullMixed terms u v w = fullMixed terms u v 0 + fullSymbol terms u v w := by
  unfold fullMixed fullSymbol
  apply Eq.trans (congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun i _ => triMixed_affine (u i) (v i) (w i)))
    (Finset.sum_congr rfl (fun t _ => triMixed_affine
      ((u t.1).1,(u t.2.1).1,(u t.2.2).1)
      ((v t.1).1,(v t.2.1).1,(v t.2.2).1)
      ((w t.1).1,(w t.2.1).1,(w t.2.2).1))))
  simp only [Finset.sum_add_distrib, Pi.zero_apply, Prod.fst_zero]
  ac_rfl

/-- A submodule on which all the guarded second differences are constant
has dimension at most the number of cubic guard blocks. -/
theorem finrank_le_blocks_of_relaxed (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w, fullMixed terms a.val b.val w = fullMixed terms a.val b.val 0) :
    Module.finrank Bit A ≤ Fintype.card I := by
  apply finrank_le_blocks_of_symbol A terms
  intro a b w
  have hw := h a b w
  rw [fullMixed_affine, add_eq_left] at hw
  exact hw

def cubicValue (x : Block) : Bit := x.1 * x.2.1 * x.2.2

def guardedValue (terms : Finset (I × I × I)) (w : I → Block) : Bit :=
  (∑ j, cubicValue (w j)) +
    ∑ t ∈ terms, cubicValue ((w t.1).1,(w t.2.1).1,(w t.2.2).1)

theorem fullMixed_eq_literal (terms : Finset (I × I × I)) (u v w : I → Block) :
    fullMixed terms u v w =
      guardedValue terms (w + u + v) + guardedValue terms (w + u) +
      guardedValue terms (w + v) + guardedValue terms w := by
  simp only [fullMixed, guardedValue, cubicValue, GuardedCubic.Symbol.triMixed,
    Pi.add_apply, Prod.fst_add, Prod.snd_add, Finset.sum_add_distrib]
  ac_rfl

theorem finrank_le_blocks_of_guardedValue (A : Submodule Bit (I → Block))
    (terms : Finset (I × I × I))
    (h : ∀ a b : A, ∀ w,
       guardedValue terms (w + a.val + b.val) + guardedValue terms (w + a.val) +
       guardedValue terms (w + b.val) + guardedValue terms w =
       guardedValue terms (0 + a.val + b.val) + guardedValue terms (0 + a.val) +
       guardedValue terms (0 + b.val) + guardedValue terms 0) :
    Module.finrank Bit A ≤ Fintype.card I := by
  apply finrank_le_blocks_of_relaxed A terms
  intro a b w
  rw [fullMixed_eq_literal, fullMixed_eq_literal]
  exact h a b w

#print axioms fullMixed_eq_literal
#print axioms finrank_le_blocks_of_guardedValue
#print axioms fullMixed_affine
#print axioms finrank_le_blocks_of_relaxed
#print axioms fullSymbol_atBlock
#print axioms finrank_le_blocks_of_symbol
end GuardedCubic.Dimension
