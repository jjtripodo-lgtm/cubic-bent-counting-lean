module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace GuardedCubic

abbrev Bit := ZMod 2

def mixed {V : Type*} [AddCommGroup V] (f : V → Bit) (u v x : V) : Bit :=
  f (x + u + v) + f (x + u) + f (x + v) + f x

theorem bit_add_self (a : Bit) : a + a = 0 := by
  rw [← two_mul]
  exact (ZMod.natCast_self 2 ▸ zero_mul a)

theorem mixed_zero_left {V : Type*} [AddCommGroup V]
    (f : V → Bit) (v x : V) : mixed f 0 v x = 0 := by
  simp only [mixed, add_zero]
  calc
    _ = (f (x + v) + f (x + v)) + (f x + f x) := by ring
    _ = 0 := by simp only [bit_add_self, add_zero]

theorem mixed_swap {V : Type*} [AddCommGroup V]
    (f : V → Bit) (u v x : V) : mixed f u v x = mixed f v u x := by
  simp only [mixed]
  rw [show x + u + v = x + v + u by ac_rfl]
  ring

theorem mixed_same {V : Type*} [AddCommGroup V]
    (f : V → Bit) (u x : V) (hu : u + u = 0) : mixed f u u x = 0 := by
  rw [mixed, add_assoc x u u, hu, add_zero]
  calc
    _ = (f x + f x) + (f (x + u) + f (x + u)) := by ring
    _ = 0 := by simp only [bit_add_self, add_zero]

theorem mixed_line {V : Type*} [AddCommGroup V]
    (f : V → Bit) (a u v x : V)
    (ha : a + a = 0) (hu : u = 0 ∨ u = a) (hv : v = 0 ∨ v = a) : mixed f u v x = 0 := by
  rcases hu with rfl | rfl
  · exact mixed_zero_left _ _ _
  rcases hv with rfl | rfl
  · rw [mixed_swap]
    exact mixed_zero_left _ _ _
  · exact mixed_same _ _ _ ha

def tri (x : Bit × Bit × Bit) : Bit := x.1 * x.2.1 * x.2.2

theorem mixed_tri_only_first (u v x : Bit × Bit × Bit)
    (hu₂ : u.2.1 = 0) (hu₃ : u.2.2 = 0)
    (hv₂ : v.2.1 = 0) (hv₃ : v.2.2 = 0) : mixed tri u v x = 0 := by
  simp only [mixed, tri, Prod.fst_add, Prod.snd_add, hu₂, hu₃, hv₂, hv₃, add_zero]
  let a := x.1 * x.2.1 * x.2.2
  let b := u.1 * x.2.1 * x.2.2
  let c := v.1 * x.2.1 * x.2.2
  calc
    _ = (a+a) + (a+a) + (b+b) + (c+c) := by dsimp [a,b,c]; ring
    _ = 0 := by simp only [bit_add_self, add_zero]

theorem mixed_sum {V : Type*} [AddCommGroup V] {I : Type*}
    (s : Finset I) (f : I → V → Bit) (u v x : V)
    (h : ∀ i ∈ s, mixed (f i) u v x = 0) :
    mixed (fun y => ∑ i ∈ s, f i y) u v x = 0 := by
  simp only [mixed, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero h

theorem mixed_tri_one_coordinate (u v x : Bit × Bit × Bit)
    (h : (u.2.1 = 0 ∧ u.2.2 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) ∨
         (u.1 = 0 ∧ u.2.2 = 0 ∧ v.1 = 0 ∧ v.2.2 = 0) ∨
         (u.1 = 0 ∧ u.2.1 = 0 ∧ v.1 = 0 ∧ v.2.1 = 0)) :
    mixed tri u v x = 0 := by
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact mixed_tri_only_first _ _ _ a b c d
  · let f : Bit × Bit × Bit → Bit × Bit × Bit := fun y => (y.2.1,y.1,y.2.2)
    have h0 := mixed_tri_only_first (f u) (f v) (f x) a b c d
    simpa only [f, mixed, tri, Prod.fst_add, Prod.snd_add, mul_comm x.2.1,
      mul_comm (x.2.1 + u.2.1), mul_comm (x.2.1 + v.2.1),
      mul_comm (x.2.1 + u.2.1 + v.2.1)] using h0
  · let f : Bit × Bit × Bit → Bit × Bit × Bit := fun y => (y.2.2,y.2.1,y.1)
    have h0 := mixed_tri_only_first (f u) (f v) (f x) b a d c
    simpa only [f, mixed, tri, Prod.fst_add, Prod.snd_add, mul_left_comm,
      mul_comm, mul_assoc] using h0

theorem mixed_tri_map {V : Type*} [AddCommGroup V]
    (p : V →+ (Bit × Bit × Bit)) (u v x : V) :
    mixed (fun y => tri (p y)) u v x = mixed tri (p u) (p v) (p x) := by
  simp only [mixed, map_add]

/-- The direct block-product, independent-support form forces all second
differences to vanish, not merely to be constant. -/
theorem mixed_guarded_vanish {V : Type*} [AddCommGroup V]
    {I J : Type*} (blocks : Finset I) (terms : Finset J)
    (p : I → V →+ (Bit × Bit × Bit)) (q : J → V →+ (Bit × Bit × Bit))
    (u v x : V)
    (hblock : ∀ i ∈ blocks, p i u = 0 ∨ p i v = 0 ∨ p i u = p i v)
    (hterm : ∀ j ∈ terms, let a := q j u; let b := q j v
       (a.2.1 = 0 ∧ a.2.2 = 0 ∧ b.2.1 = 0 ∧ b.2.2 = 0) ∨
       (a.1 = 0 ∧ a.2.2 = 0 ∧ b.1 = 0 ∧ b.2.2 = 0) ∨
       (a.1 = 0 ∧ a.2.1 = 0 ∧ b.1 = 0 ∧ b.2.1 = 0)) :
    mixed (fun y => (∑ i ∈ blocks, tri (p i y)) +
       (∑ j ∈ terms, tri (q j y))) u v x = 0 := by
  have hp := mixed_sum blocks (fun i y => tri (p i y)) u v x (by
    intro i hi
    rw [mixed_tri_map]
    rcases hblock i hi with h | h | h
    · rw [h]; exact mixed_zero_left _ _ _
    · rw [h, mixed_swap]; exact mixed_zero_left _ _ _
    · rw [h]
      apply mixed_same
      ext <;> exact bit_add_self _)
  have hq := mixed_sum terms (fun j y => tri (q j y)) u v x (by
    intro j hj
    rw [mixed_tri_map]
    exact mixed_tri_one_coordinate _ _ _ (hterm j hj))
  calc
    _ = mixed (fun y => ∑ i ∈ blocks, tri (p i y)) u v x +
        mixed (fun y => ∑ j ∈ terms, tri (q j y)) u v x := by simp only [mixed]; ring
    _ = 0 := by rw [hp, hq, add_zero]

#print axioms mixed_guarded_vanish
#print axioms mixed_sum
#print axioms mixed_tri_one_coordinate
#print axioms mixed_line
#print axioms mixed_tri_only_first
end GuardedCubic
