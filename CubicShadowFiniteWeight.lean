module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace CubicShadowFinite
open scoped BigOperators
abbrev Line := {p : Bool × Bool × Bool // p ≠ (false,false,false)}
abbrev Fiber (a : Bool) := {p : Line // p.val.1 = a}

theorem fiber_card_true : Fintype.card (Fiber true) = 4 := by decide
theorem fiber_card_false : Fintype.card (Fiber false) = 3 := by decide

noncomputable def activeEquiv : Fiber true ≃ Fin 4 :=
  Fintype.equivFinOfCardEq fiber_card_true

noncomputable def inactiveEquiv : Fiber false ≃ Fin 3 :=
  Fintype.equivFinOfCardEq fiber_card_false

theorem fiber_card (a : Bool) : Fintype.card (Fiber a) = if a then 4 else 3 := by
  cases a
  · exact fiber_card_false
  · exact fiber_card_true

abbrev Fixed {I : Type*} [DecidableEq I] (S : Finset I) :=
  (i : I) → Fiber (decide (i ∈ S))

noncomputable def fixedEquiv {I : Type*} [DecidableEq I] (S : Finset I) :
    Fixed S ≃ ((i : I) → Fin (if i ∈ S then 4 else 3)) :=
  Equiv.piCongrRight fun i => by
    by_cases h : i ∈ S
    · simpa only [h, decide_true, ite_true] using activeEquiv
    · simpa only [h, decide_false, ite_false] using inactiveEquiv

theorem fixed_card {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) :
    Fintype.card (Fixed S) = 4 ^ S.card * 3 ^ (Fintype.card I - S.card) := by
  rw [Fintype.card_pi]
  simp only [fiber_card, decide_eq_true_eq, Finset.prod_ite]
  have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have hother : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [hfilter, hother, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

#print axioms fiber_card_true
#print axioms fiber_card_false
#print axioms activeEquiv
#print axioms inactiveEquiv
#print axioms fixedEquiv
#print axioms fixed_card
end CubicShadowFinite
