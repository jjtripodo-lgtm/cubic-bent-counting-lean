module

public import GuardedCubicConeShadow
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace GuardedCubic

variable {V : Type*}

/-- Emit one interaction monomial per original unordered edge, using i<j. -/
def coneSupportList [Fintype V] [LinearOrder V] (A : V → V → Prop)
    [DecidableRel A] : Finset (Finset (Option V)) :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
      (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2)).image
        (fun ij => coneTriple ij.1 ij.2)

theorem mem_coneSupportList_iff [Fintype V] [LinearOrder V] (A : V → V → Prop)
    [DecidableRel A] (hs : ∀ {i j}, A i j → A j i) (hirr : ∀ i, ¬ A i i)
    (t : Finset (Option V)) : t ∈ coneSupportList A ↔ ConeMonomial A t := by
  unfold coneSupportList
  constructor
  · intro ht
    obtain ⟨⟨i,j⟩, hm, heq⟩ := Finset.mem_image.mp ht
    exact ⟨i,j,(Finset.mem_filter.mp hm).2.2,heq.symm⟩
  · rintro ⟨i,j,h,rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · refine Finset.mem_image.mpr ⟨(i,j), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt,h⟩
    · exact (hirr i h).elim
    · refine Finset.mem_image.mpr ⟨(j,i), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt,hs h⟩
      · ext u
        cases u with
        | none => simp
        | some u => simp only [some_mem_coneTriple, or_comm]

/-- A guard occupies x, y and z at one block. -/
def guardMonomial [DecidableEq V] (v : Option V) : Finset (Option V × Fin 3) :=
  {(v,0), (v,1), (v,2)}

/-- Every graph-interaction coordinate is an x-coordinate. -/
def interactionMonomial [DecidableEq V] (i j : V) : Finset (Option V × Fin 3) :=
  (coneTriple i j).image fun v => (v,0)

theorem guardMonomial_ne_interaction [DecidableEq V]
    (v : Option V) (i j : V) : guardMonomial v ≠ interactionMonomial i j := by
  intro he
  have h : (v,(1 : Fin 3)) ∈ guardMonomial v := by simp [guardMonomial]
  rw [he] at h
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
  exact (show (0 : Fin 3) ≠ 1 by decide) (congrArg Prod.snd ht)

#print axioms mem_coneSupportList_iff
#print axioms guardMonomial_ne_interaction
end GuardedCubic
