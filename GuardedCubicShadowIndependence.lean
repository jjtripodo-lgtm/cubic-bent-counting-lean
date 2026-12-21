module

public import GuardedCubicTopProduct
public import GuardedCubicOrdinaryVanish

@[expose] public section

open scoped BigOperators
namespace GuardedCubic.Dimension
open GuardedCubic.Symbol
variable {I : Type*} [LinearOrder I]

def deltaBit (i p : I) : Bit := if p = i then 1 else 0

theorem deltaTripleMul (i j k p q r : I) :
    deltaBit i p * deltaBit j q * deltaBit k r =
      (if p = i ∧ q = j ∧ r = k then 1 else 0) := by
  by_cases e₁ : p = i <;> by_cases e₂ : q = j <;> by_cases e₃ : r = k <;>
    simp [deltaBit, e₁,e₂,e₃]

theorem tri_delta_sorted (i j k p q r : I)
    (hij : i < j) (hjk : j < k) (hpq : p < q) (hqr : q < r) :
    triSymbol (deltaBit i p,deltaBit i q,deltaBit i r)
              (deltaBit j p,deltaBit j q,deltaBit j r)
              (deltaBit k p,deltaBit k q,deltaBit k r) =
      (if p = i ∧ q = j ∧ r = k then 1 else 0) := by
  have e₂ : ¬ (p=i ∧ q=k ∧ r=j) := by rintro ⟨_,rfl,rfl⟩; exact (not_lt_of_gt hjk) hqr
  have e₃ : ¬ (p=j ∧ q=i ∧ r=k) := by rintro ⟨rfl,rfl,_⟩; exact (not_lt_of_gt hij) hpq
  have e₄ : ¬ (p=j ∧ q=k ∧ r=i) := by
    rintro ⟨_,rfl,rfl⟩; exact (not_lt_of_gt (hij.trans hjk)) hqr
  have e₅ : ¬ (p=k ∧ q=i ∧ r=j) := by
    rintro ⟨rfl,rfl,_⟩; exact (not_lt_of_gt (hij.trans hjk)) hpq
  have e₆ : ¬ (p=k ∧ q=j ∧ r=i) := by rintro ⟨rfl,rfl,_⟩; exact (not_lt_of_gt hjk) hpq
  simp [triSymbol, deltaTripleMul, e₂,e₃,e₄,e₅,e₆]

theorem triSymbol_swap₁₂ (u v w : Block) : triSymbol u v w = triSymbol v u w := by
  simp only [triSymbol]
  ac_rfl

theorem triSymbol_swap₂₃ (u v w : Block) : triSymbol u v w = triSymbol u w v := by
  simp only [triSymbol]
  ac_rfl

omit [LinearOrder I] in
theorem fullSymbol_swap₁₂ [Fintype I] (T : Finset (I × I × I)) (u v w : I → Block) :
    fullSymbol T u v w = fullSymbol T v u w := by
  unfold fullSymbol
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => triSymbol_swap₁₂ _ _ _)
  · exact Finset.sum_congr rfl (fun _ _ => triSymbol_swap₁₂ _ _ _)

omit [LinearOrder I] in
theorem fullSymbol_swap₂₃ [Fintype I] (T : Finset (I × I × I)) (u v w : I → Block) :
    fullSymbol T u v w = fullSymbol T u w v := by
  unfold fullSymbol
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => triSymbol_swap₂₃ _ _ _)
  · exact Finset.sum_congr rfl (fun _ _ => triSymbol_swap₂₃ _ _ _)

theorem atBlock_fst_eq_delta (i : I) (u : Block) (hu : u.1 = 1) (j : I) :
    (atBlock i u j).1 = deltaBit i j := by
  by_cases h : j = i <;> simp [atBlock, deltaBit, hu, h]

theorem fullSymbol_sorted_endpoint [Fintype I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (i j k : I) (hij : i < j) (hjk : j < k) (ht : (i,j,k) ∈ T)
    (u v w : Block) (hu : u.1 = 1) (hv : v.1 = 1) (hw : w.1 = 1) :
    fullSymbol T (atBlock i u) (atBlock j v) (atBlock k w) = 1 := by
  unfold fullSymbol
  have hguards : (∑ p, triSymbol (atBlock i u p) (atBlock j v p) (atBlock k w p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = i
    · subst p
      simp [atBlock, hij.ne, triSymbol]
    · simp [atBlock, hp, triSymbol]
  rw [hguards, zero_add]
  have hterm (t : I × I × I) (hmem : t ∈ T) :
      triSymbol ((atBlock i u t.1).1,(atBlock i u t.2.1).1,(atBlock i u t.2.2).1)
                ((atBlock j v t.1).1,(atBlock j v t.2.1).1,(atBlock j v t.2.2).1)
                ((atBlock k w t.1).1,(atBlock k w t.2.1).1,(atBlock k w t.2.2).1)
      = (if t = (i,j,k) then 1 else 0) := by
    rw [atBlock_fst_eq_delta i u hu, atBlock_fst_eq_delta i u hu, atBlock_fst_eq_delta i u hu,
        atBlock_fst_eq_delta j v hv, atBlock_fst_eq_delta j v hv, atBlock_fst_eq_delta j v hv,
        atBlock_fst_eq_delta k w hw, atBlock_fst_eq_delta k w hw, atBlock_fst_eq_delta k w hw,
        tri_delta_sorted i j k t.1 t.2.1 t.2.2 hij hjk (hT t hmem).1 (hT t hmem).2]
    simp [Prod.ext_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (i,j,k)]
  · simp
  · intro t _ hne
    simp [hne]
  · simp [ht]

def noActivePair (g : I → Block) (t : I × I × I) : Prop :=
  (¬ ((g t.1).1 = 1 ∧ (g t.2.1).1 = 1)) ∧
  (¬ ((g t.1).1 = 1 ∧ (g t.2.2).1 = 1)) ∧
  (¬ ((g t.2.1).1 = 1 ∧ (g t.2.2).1 = 1))

theorem product_shadow_independent [Fintype I] (A : Submodule Bit (I → Block))
    (T : Finset (I × I × I)) (g : I → Block)
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (h : ∀ a b : A, ∀ w, fullSymbol T a.val b.val w = 0)
    (hp : ∀ x : I → Block, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i) :
    ∀ t ∈ T, noActivePair g t := by
  have liftMem (i) : atBlock i (g i) ∈ A := by
    apply (hp _).mpr
    intro j
    by_cases hij : j = i
    · subst j
      exact Or.inr (by simp [atBlock])
    · exact Or.inl (by simp [atBlock, hij])
  have hzero (i j) (w : I → Block) :
      fullSymbol T (atBlock i (g i)) (atBlock j (g j)) w = 0 :=
    h ⟨_,liftMem i⟩ ⟨_,liftMem j⟩ w
  rintro ⟨i,j,k⟩ ht
  obtain ⟨hij,hjk⟩ := hT (i,j,k) ht
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hi,hj⟩
    have he := fullSymbol_sorted_endpoint T hT i j k hij hjk ht (g i) (g j) (1,0,0) hi hj rfl
    rw [hzero] at he
    exact zero_ne_one he
  · rintro ⟨hi,hk⟩
    have he := fullSymbol_sorted_endpoint T hT i j k hij hjk ht (g i) (1,0,0) (g k) hi rfl hk
    rw [fullSymbol_swap₂₃, hzero] at he
    exact zero_ne_one he
  · rintro ⟨hj,hk⟩
    have he := fullSymbol_sorted_endpoint T hT i j k hij hjk ht (1,0,0) (g j) (g k) rfl hj hk
    rw [fullSymbol_swap₁₂, fullSymbol_swap₂₃, hzero] at he
    exact zero_ne_one he

omit [LinearOrder I] in
theorem product_ordinary [Fintype I] (T : Finset (I × I × I)) (g u v w : I → Block)
    (hu : ∀ i, u i = 0 ∨ u i = g i) (hv : ∀ i, v i = 0 ∨ v i = g i)
    (hg : ∀ t ∈ T, noActivePair g t) :
    GuardedCubic.mixed (guardedValue T) u v w = 0 := by
  let p (i : I) : (I → Block) →+ Block :=
    { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let q (t : I × I × I) : (I → Block) →+ Block :=
    { toFun := fun x => ((x t.1).1,(x t.2.1).1,(x t.2.2).1),
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have valEq : guardedValue T =
      fun y => (∑ i ∈ Finset.univ, GuardedCubic.tri (p i y)) +
        ∑ t ∈ T, GuardedCubic.tri (q t y) := rfl
  rw [valEq]
  apply GuardedCubic.mixed_guarded_vanish
  · intro i _
    rcases hu i with h | h <;> rcases hv i with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h.trans h'.symm))
  · intro t ht
    have hz (i : I) (hz : (g i).1 = 0) : (u i).1 = 0 ∧ (v i).1 = 0 := by
      rcases hu i with hx | hx <;> rcases hv i with hy | hy <;> simp [hx,hy,hz]
    obtain ⟨hab,hac,hbc⟩ := hg t ht
    rcases bit_zero_or_one (g t.1).1 with ha | ha
    · rcases bit_zero_or_one (g t.2.1).1 with hb | hb
      · exact Or.inr (Or.inr ⟨(hz _ ha).1,(hz _ hb).1,(hz _ ha).2,(hz _ hb).2⟩)
      · have hc := (bit_zero_or_one (g t.2.2).1).resolve_right (fun hc => hbc ⟨hb,hc⟩)
        exact Or.inr (Or.inl ⟨(hz _ ha).1,(hz _ hc).1,(hz _ ha).2,(hz _ hc).2⟩)
    · have hb := (bit_zero_or_one (g t.2.1).1).resolve_right (fun hb => hab ⟨ha,hb⟩)
      have hc := (bit_zero_or_one (g t.2.2).1).resolve_right (fun hc => hac ⟨ha,hc⟩)
      exact Or.inl ⟨(hz _ hb).1,(hz _ hc).1,(hz _ hb).2,(hz _ hc).2⟩

theorem top_guarded_product_and_independent [Fintype I]
    (A : Submodule Bit (I → Block)) (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (h : ∀ a b : A, ∀ w, GuardedCubic.mixed (guardedValue T) a.val b.val w =
                          GuardedCubic.mixed (guardedValue T) a.val b.val 0)
    (hd : Module.finrank Bit A = Fintype.card I) :
    ∃ g : I → Block, (∀ i, g i ≠ 0) ∧
       (∀ x, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i) ∧
       (∀ t ∈ T, noActivePair g t) ∧
       ∀ a b : A, ∀ w, GuardedCubic.mixed (guardedValue T) a.val b.val w = 0 := by
  have hs (a b : A) (w) : fullSymbol T a.val b.val w = 0 := by
    have hh := h a b w
    unfold GuardedCubic.mixed at hh
    rw [← fullMixed_eq_literal T a.val b.val w, ← fullMixed_eq_literal T a.val b.val 0,
        fullMixed_affine, add_eq_left] at hh
    exact hh
  obtain ⟨g,hg,hp⟩ := top_product_of_symbol A T hs hd
  have hshadow := product_shadow_independent A T g hT hs hp
  exact ⟨g,hg,hp,hshadow,fun a b w =>
      product_ordinary T g a.val b.val w ((hp _).mp a.property)
        ((hp _).mp b.property) hshadow⟩

#print axioms top_guarded_product_and_independent
#print axioms product_ordinary
#print axioms product_shadow_independent
#print axioms fullSymbol_sorted_endpoint
#print axioms tri_delta_sorted
end GuardedCubic.Dimension
