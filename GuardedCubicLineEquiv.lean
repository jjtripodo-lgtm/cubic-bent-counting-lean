module

public import GuardedCubicShadowIndependence

@[expose] public section

namespace GuardedCubic.Dimension
variable {I : Type*}

def productParam (g : I → Block) : (I → Bit) →ₗ[Bit] (I → Block) where
  toFun x i := x i • g i
  map_add' := by
    intro a b
    funext i
    exact add_smul (a i) (b i) (g i)
  map_smul' := by
    intro t a
    funext i
    exact mul_smul t (a i) (g i)

theorem productParam_injective (g : I → Block) (hg : ∀ i, g i ≠ 0) :
    Function.Injective (productParam g) := by
  classical
  intro a b h
  funext i
  have h' := congrFun h i
  change a i • g i = b i • g i at h'
  rcases bit_zero_or_one (a i) with ha | ha <;> rcases bit_zero_or_one (b i) with hb | hb
  · exact ha.trans hb.symm
  · simp [ha,hb] at h'
    exact False.elim (hg i h'.symm)
  · simp [ha,hb,hg i] at h'
  · exact ha.trans hb.symm

theorem mem_productParam_range (g x : I → Block) :
    x ∈ LinearMap.range (productParam g) ↔ ∀ i, x i = 0 ∨ x i = g i := by
  classical
  constructor
  · rintro ⟨y,rfl⟩ i
    rcases bit_zero_or_one (y i) with hy | hy
    · exact Or.inl (show y i • g i = 0 by simp [hy])
    · exact Or.inr (show y i • g i = g i by simp [hy])
  · intro h
    refine ⟨fun i => if x i = 0 then 0 else 1, ?_⟩
    funext i
    change (if x i = 0 then (0 : Bit) else 1) • g i = x i
    by_cases hi : x i = 0
    · simp [hi]
    · simpa [hi] using ((h i).resolve_left hi).symm

theorem finrank_product [Fintype I] (g : I → Block) (hg : ∀ i, g i ≠ 0) :
    Module.finrank Bit (LinearMap.range (productParam g)) = Fintype.card I := by
  rw [LinearMap.finrank_range_of_inj (productParam_injective g hg), Module.finrank_pi]

theorem product_reverse [Fintype I] (T : Finset (I × I × I)) (g : I → Block)
    (hg : ∀ i, g i ≠ 0) (hT : ∀ t ∈ T, noActivePair g t) :
    ∃ A : Submodule Bit (I → Block),
      Module.finrank Bit A = Fintype.card I ∧
      (∀ x, x ∈ A ↔ ∀ i, x i = 0 ∨ x i = g i) ∧
      ∀ a b : A, ∀ w, GuardedCubic.mixed (guardedValue T) a.val b.val w = 0 := by
  let A := LinearMap.range (productParam g)
  refine ⟨A,finrank_product g hg,mem_productParam_range g,?_⟩
  intro a b w
  exact product_ordinary T g a.val b.val w ((mem_productParam_range g _).mp a.property)
    ((mem_productParam_range g _).mp b.property) hT

def LineChoice (I : Type*) (T : Finset (I × I × I)) :=
  {g : I → Block // (∀ i, g i ≠ 0) ∧ ∀ t ∈ T, noActivePair g t}

def TopRelaxed (I : Type*) [Fintype I] (T : Finset (I × I × I)) :=
  {A : Submodule Bit (I → Block) // Module.finrank Bit A = Fintype.card I ∧
    ∀ a b : A, ∀ w, GuardedCubic.mixed (guardedValue T) a.val b.val w =
                      GuardedCubic.mixed (guardedValue T) a.val b.val 0}

noncomputable def lineChoiceToTop [Fintype I] (T : Finset (I × I × I)) :
    LineChoice I T → TopRelaxed I T := fun g =>
  ⟨LinearMap.range (productParam g.val), finrank_product g.val g.property.1,
    fun a b w => (product_ordinary T g.val a.val b.val w
      ((mem_productParam_range g.val _).mp a.property)
      ((mem_productParam_range g.val _).mp b.property) g.property.2).trans
      (product_ordinary T g.val a.val b.val 0
      ((mem_productParam_range g.val _).mp a.property)
      ((mem_productParam_range g.val _).mp b.property) g.property.2).symm⟩

theorem lineChoiceToTop_injective [Fintype I] (T : Finset (I × I × I)) :
    Function.Injective (lineChoiceToTop T) := by
  intro g g' h
  have he : LinearMap.range (productParam g.val) = LinearMap.range (productParam g'.val) :=
    congrArg Subtype.val h
  apply Subtype.ext
  apply top_product_generator_unique g.val g'.val g.property.1
    (mem_productParam_range g.val)
  rw [he]
  exact mem_productParam_range g'.val

theorem lineChoiceToTop_surjective [Fintype I] [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    Function.Surjective (lineChoiceToTop T) := by
  intro A
  obtain ⟨g,hg,hp,hs,_⟩ := top_guarded_product_and_independent A.val T hT A.property.2 A.property.1
  refine ⟨⟨g,hg,hs⟩,Subtype.ext ?_⟩
  change LinearMap.range (productParam g) = A.val
  ext x
  rw [mem_productParam_range, hp]

noncomputable def topRelaxedEquivLineChoice [Fintype I] [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    TopRelaxed I T ≃ LineChoice I T :=
  (Equiv.ofBijective (lineChoiceToTop T)
     ⟨lineChoiceToTop_injective T,lineChoiceToTop_surjective T hT⟩).symm

theorem topRelaxed_card_eq_lineChoice [Fintype I] [LinearOrder I] (T : Finset (I × I × I))
    (hT : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    Nat.card (TopRelaxed I T) = Nat.card (LineChoice I T) :=
  Nat.card_congr (topRelaxedEquivLineChoice T hT)

#print axioms topRelaxed_card_eq_lineChoice
#print axioms product_reverse
end GuardedCubic.Dimension
