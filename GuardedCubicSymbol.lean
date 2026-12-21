module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GuardedCubic.Symbol

abbrev Bit := ZMod 2
abbrev Block := Bit × Bit × Bit

def triSymbol (u v w : Block) : Bit :=
  u.1*v.2.1*w.2.2 + u.1*w.2.1*v.2.2 +
  v.1*u.2.1*w.2.2 + v.1*w.2.1*u.2.2 +
  w.1*u.2.1*v.2.2 + w.1*v.2.1*u.2.2

def triMixed (u v x : Block) : Bit :=
  (x.1+u.1+v.1)*(x.2.1+u.2.1+v.2.1)*(x.2.2+u.2.2+v.2.2) +
  (x.1+u.1)*(x.2.1+u.2.1)*(x.2.2+u.2.2) +
  (x.1+v.1)*(x.2.1+v.2.1)*(x.2.2+v.2.2) +
  x.1*x.2.1*x.2.2

theorem triMixed_affine (u v x : Block) :
    triMixed u v x = triMixed u v 0 + triSymbol u v x := by
  simp only [triMixed, triSymbol, Prod.fst_zero, Prod.snd_zero, zero_add,
    mul_zero, add_zero]
  ring_nf
  have h2 : (2 : Bit) = 0 := by decide
  have h4 : (4 : Bit) = 0 := by decide
  simp only [h2, h4, mul_zero, zero_add, add_zero]

theorem triSymbol_basis_first (u v : Block) :
    triSymbol u v (1,0,0) = u.2.1 * v.2.2 + v.2.1 * u.2.2 := by
  simp [triSymbol]

theorem triSymbol_basis_second (u v : Block) :
    triSymbol u v (0,1,0) = u.1 * v.2.2 + v.1 * u.2.2 := by
  simp [triSymbol]

theorem triSymbol_basis_third (u v : Block) :
    triSymbol u v (0,0,1) = u.1 * v.2.1 + v.1 * u.2.1 := by
  simp [triSymbol]

theorem zero_inactive_pair (u v : Block) (ha : u.1 = 1) (hv : v.1 = 0)
    (h₂ : triSymbol u v (0,1,0) = 0) (h₃ : triSymbol u v (0,0,1) = 0) :
    v.2 = 0 := by
  rw [triSymbol_basis_second] at h₂
  rw [triSymbol_basis_third] at h₃
  simp [ha, hv] at h₂ h₃
  exact Prod.ext h₃ h₂

theorem determinant_zero_iff_line :
    ∀ u v : Bit × Bit, u.1*v.2 + v.1*u.2 = 0 ↔ u = 0 ∨ v = 0 ∨ u = v := by
  decide

theorem projected_kernel_line (u v : Block)
    (h : triSymbol u v (1,0,0) = 0) :
    u.2 = 0 ∨ v.2 = 0 ∨ u.2 = v.2 := by
  rw [triSymbol_basis_first] at h
  exact (determinant_zero_iff_line u.2 v.2).mp h

#print axioms determinant_zero_iff_line
#print axioms projected_kernel_line
#print axioms zero_inactive_pair
#print axioms triMixed_affine
end GuardedCubic.Symbol
