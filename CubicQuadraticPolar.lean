module

public import CubicANFWitness

@[expose] public section
namespace CubicANFWitness
open scoped BigOperators
abbrev QTerm (n : ℕ) := Option (Fin n) × Option (Fin n)
def QTerm.toTerm {n : ℕ} (q : QTerm n) : Term n := (q.1,q.2,none)
def evalQuadratic {n : ℕ} (p : List (QTerm n)) : V n → Bit :=
  evalANF (p.map QTerm.toTerm)
theorem quadraticTerm_constant {n : ℕ} (q : QTerm n) (u v x : V n) :
    d₂ (evalTerm q.toTerm) u v x = d₂ (evalTerm q.toTerm) u v 0 := by
  rcases q with ⟨a,b⟩
  have h2 : (2 : Bit) = 0 := by decide
  cases a <;> cases b <;> simp [d₂,evalTerm,QTerm.toTerm,factor] <;> ring_nf <;> simp [h2]

theorem quadratic_constant {n : ℕ} (p : List (QTerm n)) (u v x : V n) :
    d₂ (evalQuadratic p) u v x = d₂ (evalQuadratic p) u v 0 := by
  induction p with
  | nil => simp [evalQuadratic,evalANF,d₂]
  | cons t p ih =>
    have hs (y : V n) : d₂ (evalQuadratic (t::p)) u v y =
        d₂ (evalTerm t.toTerm) u v y + d₂ (evalQuadratic p) u v y := by
      simp only [evalQuadratic,evalANF,d₂,List.map_cons,List.sum_cons]
      ring
    rw [hs x,hs 0,quadraticTerm_constant,ih]

def quadraticPolar {n : ℕ} (p : List (QTerm n)) : V n →ₗ[Bit] (V n →ₗ[Bit] Bit) where
  toFun u := {
    toFun v := d₂ (evalQuadratic p) u v 0
    map_add' a b := by
      rw [d₂_swap _ u (a+b),d₂_add_direction,quadratic_constant,
        d₂_swap _ a u,d₂_swap _ b u]
    map_smul' c a := by
      rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c with rfl | rfl
      · have hz (x : Bit) : x+x=0 := by
          have h2 : (2 : Bit) = 0 := by decide
          rw [← two_mul,h2,zero_mul]
        simp [d₂,hz]
      · simp }
  map_add' a b := by
    apply LinearMap.ext
    intro v
    change d₂ (evalQuadratic p) (a+b) v 0 =
      d₂ (evalQuadratic p) a v 0 + d₂ (evalQuadratic p) b v 0
    rw [d₂_add_direction,quadratic_constant]
  map_smul' c a := by
    apply LinearMap.ext
    intro v
    change d₂ (evalQuadratic p) (c • a) v 0 = c • d₂ (evalQuadratic p) a v 0
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c with rfl | rfl
    · have hz (x : Bit) : x+x=0 := by
        have h2 : (2 : Bit) = 0 := by decide
        rw [← two_mul,h2,zero_mul]
      simp [d₂,hz]
    · simp

theorem quadraticPolar_alt {n : ℕ} (p : List (QTerm n)) (u : V n) :
    quadraticPolar p u u = 0 := by
  have h (x : Bit) : x+x=0 := by
    have h2 : (2 : Bit) = 0 := by decide
    rw [← two_mul,h2,zero_mul]
  have hu : u+u=0 := by funext j; exact h (u j)
  change d₂ (evalQuadratic p) u u 0 = 0
  unfold d₂
  rw [zero_add,hu]
  rw [sub_sub, h, sub_zero, h]

theorem quadratic_isotropic_iff {n : ℕ} (p : List (QTerm n))
    (W : Submodule Bit (V n)) :
    (∀ u ∈ W, ∀ v ∈ W, ∀ x, d₂ (evalQuadratic p) u v x = 0) ↔
      ∀ u ∈ W, ∀ v ∈ W, quadraticPolar p u v = 0 := by
  constructor
  · intro h u hu v hv
    exact h u hu v hv 0
  · intro h u hu v hv x
    rw [quadratic_constant]
    exact h u hu v hv

def quadraticPolarMatrix {n : ℕ} (p : List (QTerm n)) : Matrix (Fin n) (Fin n) Bit :=
  fun i j => d₂ (evalQuadratic p) (e i) (e j) 0

theorem quadraticPolar_right_coords {n : ℕ} (p : List (QTerm n))
    (u v : V n) :
    quadraticPolar p u v = ∑ j, v j * quadraticPolar p u (e j) := by
  have he : (∑ j, v j • (e j : V n)) = v := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
      (Pi.basisFun Bit (Fin n)).sum_repr v
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem quadraticRadical_iff {n : ℕ} (p : List (QTerm n)) (u : V n) :
    u ∈ (quadraticPolar p).ker ↔ ∀ j, quadraticPolar p u (e j) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    exact congrArg (fun g : V n →ₗ[Bit] Bit => g (e j)) h
  · intro h
    apply LinearMap.ext
    intro v
    rw [quadraticPolar_right_coords]
    simp [h]

theorem quadraticPolarMatrix_mulVec {n : ℕ} (p : List (QTerm n))
    (u : V n) (j : Fin n) :
    (quadraticPolarMatrix p).mulVec u j = quadraticPolar p u (e j) := by
  rw [show quadraticPolar p u (e j) = quadraticPolar p (e j) u from d₂_swap _ u (e j) 0]
  rw [quadraticPolar_right_coords]
  simp only [Matrix.mulVec, dotProduct, quadraticPolarMatrix]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

#print axioms quadraticPolar_alt
#print axioms quadratic_isotropic_iff
#print axioms quadraticRadical_iff
#print axioms quadraticPolarMatrix_mulVec
end CubicANFWitness
