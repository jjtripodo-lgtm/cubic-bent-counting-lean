module

public import GuardedCubicConeProducer
public import GuardedCubicLiteralReadout
public import GuardedCubicLiteralApexEnumeration
public import Mathlib.Data.Option.Basic
public import Mathlib.Order.WithBot

@[expose] public section

open scoped BigOperators
namespace GuardedCubic

variable {V : Type*} [Fintype V] [LinearOrder V]

def orderedCone (E : V → V → Prop) [DecidableRel E] :
    Finset (Option V × Option V × Option V) :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
    (fun e => e.1 < e.2 ∧ E e.1 e.2)).image
    (fun e => (none,some e.1,some e.2))

theorem mem_orderedCone (E : V → V → Prop) [DecidableRel E]
    (t : Option V × Option V × Option V) :
    t ∈ orderedCone E ↔ ∃ i j, i < j ∧ E i j ∧ t = (none,some i,some j) := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,j,(Finset.mem_filter.mp hm).2.1,(Finset.mem_filter.mp hm).2.2,rfl⟩
  · rintro ⟨i,j,hij,he,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨by simp,hij,he⟩,rfl⟩

theorem orderedCone_normalized (E : V → V → Prop) [DecidableRel E] :
    ∀ t ∈ orderedCone E, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  intro t ht
  obtain ⟨i,j,hij,_,rfl⟩ := (mem_orderedCone E t).mp ht
  exact ⟨by simp,by simpa using hij⟩

def eraseOrder (t : Option V × Option V × Option V) : Finset (Option V) :=
  {t.1,t.2.1,t.2.2}

theorem eraseOrder_orderedCone (E : V → V → Prop) [DecidableRel E] :
    (orderedCone E).image eraseOrder = coneSupportList E := by
  ext S
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨i,j,hij,he,rfl⟩ := (mem_orderedCone E t).mp ht
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨by simp,hij,he⟩,rfl⟩
  · intro h
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
    have hh := (Finset.mem_filter.mp hm).2
    refine ⟨(none,some i,some j),?_,rfl⟩
    exact (mem_orderedCone E _).mpr ⟨i,j,hh.1,hh.2,rfl⟩

theorem goodSupport_cone_iff (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i)
    (S : Finset (Option V)) :
    (∀ t ∈ orderedCone E, (¬ (t.1 ∈ S ∧ t.2.1 ∈ S)) ∧
      (¬ (t.1 ∈ S ∧ t.2.2 ∈ S)) ∧ (¬ (t.2.1 ∈ S ∧ t.2.2 ∈ S))) ↔
       Independent (ApexAdj E) (fun v => v ∈ S) := by
  constructor
  · intro h u v hu hv hne hedge
    obtain ⟨_,Q,hQ,huQ,hvQ⟩ := (cone_shadow_iff E hs hirr u v).mpr hedge
    have hQ' := (mem_coneSupportList_iff E hs hirr Q).mpr hQ
    rw [← eraseOrder_orderedCone E] at hQ'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hQ'
    obtain ⟨h₁,h₂,h₃⟩ := h t ht
    have hu' : u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by simpa [eraseOrder] using huQ
    have hv' : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by simpa [eraseOrder] using hvQ
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
    · exact hne rfl
    · exact h₁ ⟨hu,hv⟩
    · exact h₂ ⟨hu,hv⟩
    · exact h₁ ⟨hv,hu⟩
    · exact hne rfl
    · exact h₃ ⟨hu,hv⟩
    · exact h₂ ⟨hv,hu⟩
    · exact h₃ ⟨hv,hu⟩
    · exact hne rfl
  · intro h t ht
    obtain ⟨i,j,hij,he,rfl⟩ := (mem_orderedCone E t).mp ht
    refine ⟨?_,?_,?_⟩
    · rintro ⟨hn,hi⟩
      exact h hn hi (by simp) ⟨j,he⟩
    · rintro ⟨hn,hj⟩
      exact h hn hj (by simp) ⟨i,hs he⟩
    · rintro ⟨hi,hj⟩
      exact h hi hj (by simpa using hij.ne) he

open GuardedCubic.Dimension in
theorem guardedCoordinate_cone_eq (E : V → V → Prop) [DecidableRel E]
    (x : (Option V × Fin 3) → Bit) :
    guardedCoordinateValue (orderedCone E) x =
      (∑ i : Option V, x (i,0) * x (i,1) * x (i,2)) +
        x (none,0) * ∑ e ∈ (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
          (fun e => e.1 < e.2 ∧ E e.1 e.2)), x (some e.1,0) * x (some e.2,0) := by
  unfold guardedCoordinateValue orderedCone
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply congrArg (_+ ·)
    apply Finset.sum_congr rfl
    intro e _
    simp only [mul_assoc]
  · intro a _ b _ h
    exact Prod.ext (Option.some.inj (congrArg (fun t => t.2.1) h))
      (Option.some.inj (congrArg (fun t => t.2.2) h))

def ConeIndependentSets (E : V → V → Prop) : Type _ :=
  {S : Finset (Option V) // Independent (ApexAdj E) (fun v => v ∈ S)}

noncomputable instance coneIndependentSetsFintype (E : V → V → Prop) :
    Fintype (ConeIndependentSets E) := by
  classical
  unfold ConeIndependentSets
  infer_instance

open GuardedCubic.Dimension in
def coneSupportEquiv (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i) :
    goodSupport (orderedCone E) ≃ ConeIndependentSets E :=
  (Equiv.refl _).subtypeEquiv (goodSupport_cone_iff E hs hirr)

open GuardedCubic.Dimension GuardedCubic.Completion in
theorem extract_cone_from_single_count (E : V → V → Prop) [DecidableRel E]
    (hs : ∀ {i j}, E i j → E j i) (hirr : ∀ i, ¬ E i i) :
    let b := Fintype.card (Option V)
    let r := radixPadLength (Fintype.card (Option V × Fin 3)) b
    Nat.card (CompletedOrdinary
      (padSource (Z := (Fin r → Bit)) (guardedCoordinateValue (orderedCone E)))
      (paddedDot (Option V × Fin 3) (Fin r))) /
        paddingProduct r / (2^r)^b / 2^(b*(b+1)/2) =
          ∑ S : ConeIndependentSets E, 4^S.val.card * 3^(b-S.val.card) := by
  let lo : LinearOrder (Option V) := inferInstanceAs (LinearOrder (WithBot V))
  dsimp only
  have hh := @extract_guarded_from_single_count (Option V) _ lo (orderedCone E) (by
    intro t ht
    obtain ⟨i,j,hij,_,rfl⟩ := (mem_orderedCone E t).mp ht
    exact ⟨(show (⊥ : WithBot V) < (i : WithBot V) by simp),
      (show (i : WithBot V) < (j : WithBot V) by exact_mod_cast hij)⟩)
  rw [hh]
  exact Fintype.sum_equiv (coneSupportEquiv E hs hirr) _ _ (by intro S; rfl)

#print axioms guardedCoordinate_cone_eq
#print axioms extract_cone_from_single_count
#print axioms orderedCone_normalized
#print axioms eraseOrder_orderedCone
#print axioms goodSupport_cone_iff
end GuardedCubic
