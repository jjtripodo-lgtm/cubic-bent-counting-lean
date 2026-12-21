module

public import GuardedCubicConeIsolate
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators Classical
namespace GuardedCubic
variable {V W : Type*} [Fintype V] [Fintype W]

def twinRelation (E : V → V → Prop) (x y : V × W) := E x.1 y.1

noncomputable def twinFiber (U : Finset (V × W)) (v : V) : Finset W :=
  Finset.univ.filter (fun w => (v,w) ∈ U)

omit [Fintype V] in
@[simp] theorem twinFiber_mem (U : Finset (V × W)) (v : V) (w : W) :
    w ∈ twinFiber U v ↔ (v,w) ∈ U := by simp [twinFiber]

noncomputable def assembleTwins (B : V → Finset W) : Finset (V × W) :=
  Finset.univ.biUnion (fun v => ({v} : Finset V) ×ˢ B v)

omit [Fintype W] in
@[simp] theorem assembleTwins_mem (B : V → Finset W) (v : V) (w : W) :
    (v,w) ∈ assembleTwins B ↔ w ∈ B v := by
  simp [assembleTwins]

omit [Fintype W] in
theorem assembleTwins_card (B : V → Finset W) :
    (assembleTwins B).card = ∑ v, (B v).card := by
  unfold assembleTwins
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    change Disjoint (({i} : Finset V) ×ˢ B i) (({j} : Finset V) ×ˢ B j)
    rw [Finset.disjoint_left]
    intro p hi hj
    exact hij ((Finset.mem_singleton.mp (Finset.mem_product.mp hi).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hj).1))

noncomputable def twinProjection (U : Finset (V × W)) : Finset V :=
  U.image Prod.fst

omit [Fintype V] in
theorem twinProjection_mem (U : Finset (V × W)) (v : V) :
    v ∈ twinProjection U ↔ (twinFiber U v).Nonempty := by
  unfold twinProjection
  constructor
  · rintro h
    obtain ⟨⟨u,w⟩,hu,rfl⟩ := Finset.mem_image.mp h
    exact ⟨w,(twinFiber_mem U u w).2 hu⟩
  · rintro ⟨w,hw⟩
    exact Finset.mem_image.mpr ⟨(v,w),(twinFiber_mem U v w).1 hw,rfl⟩

omit [Fintype V] in
theorem twinIndependence_iff (E : V → V → Prop) (hirr : ∀ v, ¬ E v v)
    (U : Finset (V × W)) :
    Independent (twinRelation E) (fun p => p ∈ U) ↔
      Independent E (fun v => v ∈ twinProjection U) := by
  constructor
  · intro h u v hu hv hne
    obtain ⟨a,ha⟩ := (twinProjection_mem U u).mp hu
    obtain ⟨b,hb⟩ := (twinProjection_mem U v).mp hv
    exact h ((twinFiber_mem U u a).mp ha) ((twinFiber_mem U v b).mp hb)
      (fun h => hne (congrArg Prod.fst h))
  · intro h p q hp hq _ he
    have hne : p.1 ≠ q.1 := by
      intro h
      exact hirr p.1 (by simpa only [twinRelation, ← h] using he)
    apply h (Finset.mem_image.mpr ⟨p,hp,rfl⟩) (Finset.mem_image.mpr ⟨q,hq,rfl⟩) hne
    exact he

abbrev NonemptyCloneSet (W : Type*) := {S : Finset W // S.Nonempty}

noncomputable def twinExactFiber (S : Finset V) :
    {U : Finset (V × W) // twinProjection U = S} ≃ (S → NonemptyCloneSet W) where
  toFun U v := ⟨twinFiber U.val v.val, (twinProjection_mem U.val v.val).mp
    (U.property.symm ▸ v.property)⟩
  invFun f := ⟨assembleTwins (fun v => if hv : v ∈ S then (f ⟨v,hv⟩).val else ∅), by
    ext v
    rw [twinProjection_mem]
    by_cases hv : v ∈ S
    · simp only [hv, iff_true]
      obtain ⟨w,hw⟩ := (f ⟨v,hv⟩).property
      exact ⟨w,by simpa only [twinFiber_mem,assembleTwins_mem,dite_eq_left hv] using hw⟩
    · simp only [hv, iff_false]
      rintro ⟨w,hw⟩
      simp only [twinFiber_mem,assembleTwins_mem,dite_eq_right hv,Finset.notMem_empty] at hw⟩
  left_inv U := by
    apply Subtype.ext
    ext p
    rcases p with ⟨v,w⟩
    simp only [assembleTwins_mem]
    by_cases hv : v ∈ S
    · simp [hv]
    · have hno : ¬ (v,w) ∈ U.val := fun h =>
        hv (U.property ▸ Finset.mem_image.mpr ⟨(v,w),h,rfl⟩)
      simp [hv,hno]
  right_inv f := by
    funext v
    apply Subtype.ext
    ext w
    simp [v.property]

theorem twinExactFiber_card (S : Finset V)
    (f : S → NonemptyCloneSet W) :
    ((twinExactFiber (W := W) S).symm f).val.card = ∑ i : S, (f i).val.card := by
  change (assembleTwins (fun v => if hv : v ∈ S then (f ⟨v,hv⟩).val else ∅)).card = _
  rw [assembleTwins_card]
  let term (v : V) := (if hv : v ∈ S then (f ⟨v,hv⟩).val else ∅).card
  change (∑ v, term v) = _
  calc
    (∑ v, term v) = ∑ v ∈ S, term v := (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by simp [term,hi])).symm
    _ = ∑ i : S, (f i).val.card := by
      rw [Finset.sum_subtype S (fun _ => Iff.rfl) term]
      exact Finset.sum_congr rfl (fun i _ => by simp [term,i.property])

noncomputable instance nonemptyCloneSetFintype : Fintype (NonemptyCloneSet W) := by
  unfold NonemptyCloneSet
  infer_instance

noncomputable instance exactTwinFiberFintype (S : Finset V) :
    Fintype {U : Finset (V × W) // twinProjection U = S} := by
  infer_instance

theorem twinWeightedFiber (z : ℚ) (S : Finset V) :
    (∑ U : {U : Finset (V × W) // twinProjection U = S}, z ^ U.val.card) =
      (∑ B : NonemptyCloneSet W, z ^ B.val.card)^S.card := by
  let E := twinExactFiber (W := W) S
  calc
    _ = ∑ f : S → NonemptyCloneSet W, ∏ i : S, z^(f i).val.card := by
      refine Fintype.sum_equiv E _ _ ?_
      intro U
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hh := twinExactFiber_card S (E U)
      rwa [Equiv.symm_apply_apply] at hh
    _ = _ := by
      have h := Fintype.prod_sum (ι := S) (κ := fun _ => NonemptyCloneSet W)
        (fun _ B => z^B.val.card)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using h.symm

theorem nonempty_clone_weight (z : ℚ) :
    (∑ B : NonemptyCloneSet W, z^B.val.card) = (1+z)^(Fintype.card W)-1 := by
  have hsum : (∑ S : Finset W, z^S.card) = (1+z)^(Fintype.card W) := by
    have hh := Fintype.prod_add (ι := W) (fun _ => z) (fun _ => (1 : ℚ))
    simpa [add_comm z 1] using hh.symm
  have he : (∑ B : NonemptyCloneSet W, z^B.val.card) =
      ∑ S ∈ (Finset.univ : Finset (Finset W)).erase ∅, z^S.card := by
    symm
    exact Finset.sum_subtype _ (by intro S; simp [Finset.nonempty_iff_ne_empty]) _
  rw [he, ← hsum]
  have hh := Finset.sum_erase_add (Finset.univ : Finset (Finset W))
    (fun S => z^S.card) (Finset.mem_univ (∅ : Finset W))
  simp only [Finset.card_empty,pow_zero] at hh
  linarith

theorem twin_weight_substitution (E : V → V → Prop) (hirr : ∀ v, ¬ E v v)
    (z : ℚ) :
    independentWeight (Finset.univ : Finset (V × W)) (twinRelation E) z =
      independentWeight (Finset.univ : Finset V) E ((1+z)^(Fintype.card W)-1) := by
  classical
  unfold independentWeight
  simp only [Finset.powerset_univ]
  let F := (Equiv.sigmaFiberEquiv (twinProjection (V := V) (W := W))).symm
  trans ∑ p : (Σ S : Finset V, {U : Finset (V × W) // twinProjection U = S}),
    (if Independent E (fun v => v ∈ p.1) then z^p.2.val.card else 0)
  · refine Fintype.sum_equiv F _ _ ?_
    intro U
    change (if Independent (twinRelation E) (fun v => v ∈ U) then z^U.card else 0) =
      (if Independent E (fun v => v ∈ twinProjection U) then z^U.card else 0)
    rw [twinIndependence_iff E hirr U]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : Independent E (fun v => v ∈ S)
    · simp only [hS, ite_true, twinWeightedFiber, nonempty_clone_weight]
    · simp [hS]

theorem twin_isolate_product (E : V → V → Prop) :
    isolateSet (Finset.univ : Finset (V × W)) (twinRelation E) =
      isolateSet (Finset.univ : Finset V) E ×ˢ (Finset.univ : Finset W) := by
  classical
  ext p
  rcases p with ⟨v,w⟩
  simp only [isolateSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,and_true]
  change (¬ ∃ u : V × W, E v u.1) ↔ ¬ ∃ u : V, E v u
  constructor
  · intro h ⟨u,hu⟩
    exact h ⟨(u,w),hu⟩
  · intro h ⟨u,hu⟩
    exact h ⟨u.1,hu⟩

theorem twin_isolate_card (E : V → V → Prop) :
    (isolateSet (Finset.univ : Finset (V × W)) (twinRelation E)).card =
      (isolateSet (Finset.univ : Finset V) E).card * Fintype.card W := by
  rw [twin_isolate_product,Finset.card_product,Finset.card_univ]

#print axioms twin_isolate_card
#print axioms twin_weight_substitution
#print axioms twinWeightedFiber
#print axioms twinExactFiber_card
#print axioms twinIndependence_iff
end GuardedCubic
