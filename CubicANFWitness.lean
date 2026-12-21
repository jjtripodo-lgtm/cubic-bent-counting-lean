module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace CubicANFWitness
open scoped BigOperators
abbrev Bit := ZMod 2
abbrev V (n : ℕ) := Fin n → Bit

def factor {n : ℕ} (i : Option (Fin n)) (x : V n) : Bit :=
  i.elim 1 x

abbrev Term (n : ℕ) := Option (Fin n) × Option (Fin n) × Option (Fin n)

def evalTerm {n : ℕ} (t : Term n) (x : V n) : Bit :=
  factor t.1 x * factor t.2.1 x * factor t.2.2 x

def evalANF {n : ℕ} (p : List (Term n)) (x : V n) : Bit :=
  (p.map (fun t => evalTerm t x)).sum

def d₂ {n : ℕ} (f : V n → Bit) (u v x : V n) : Bit :=
  f (x + u + v) - f (x + u) - f (x + v) + f x

theorem d₂_swap {n : ℕ} (f : V n → Bit) (u v x : V n) :
    d₂ f u v x = d₂ f v u x := by
  unfold d₂
  rw [show x+u+v=x+v+u by abel]
  ring

theorem d₂_add_direction {n : ℕ} (f : V n → Bit) (u w v x : V n) :
    d₂ f (u+w) v x = d₂ f u v (x+w) + d₂ f w v x := by
  unfold d₂
  rw [show x+(u+w)=x+w+u by abel]
  ring

theorem factor_add {n : ℕ} (i : Option (Fin n)) (x y : V n) :
    factor i (x + y) = factor i x + factor i y - factor i 0 := by
  cases i <;> simp [factor]

theorem term_affine {n : ℕ} (t : Term n) (u v x y : V n) :
    d₂ (evalTerm t) u v (x+y) =
      d₂ (evalTerm t) u v x + d₂ (evalTerm t) u v y - d₂ (evalTerm t) u v 0 := by
  unfold d₂ evalTerm
  rw [zero_add, zero_add]
  simp only [factor_add]
  ring

theorem anf_affine {n : ℕ} (p : List (Term n)) (u v x y : V n) :
    d₂ (evalANF p) u v (x+y) =
      d₂ (evalANF p) u v x + d₂ (evalANF p) u v y - d₂ (evalANF p) u v 0 := by
  induction p with
  | nil => simp [evalANF, d₂]
  | cons t p ih =>
    have hf : ∀ z, d₂ (evalANF (t::p)) u v z =
        d₂ (evalTerm t) u v z + d₂ (evalANF p) u v z := by
      intro z
      simp only [d₂, evalANF, List.map_cons, List.sum_cons]
      ring
    simp only [hf, ih, term_affine]
    ring

def zeroDirections {n : ℕ} (f : V n → Bit) (v : V n) : Submodule Bit (V n) where
  carrier := {u | ∀ x, d₂ f u v x = 0}
  zero_mem' := by
    intro x
    unfold d₂
    rw [add_zero]
    ring
  add_mem' := by
    intro a b ha hb x
    rw [d₂_add_direction, ha, hb, add_zero]
  smul_mem' := by
    intro c u hu
    fin_cases c
    · change ∀ x, d₂ f ((0 : Bit) • u) v x = 0
      rw [zero_smul]
      intro x
      unfold d₂
      rw [add_zero]
      ring
    · change ∀ x, d₂ f ((1 : Bit) • u) v x = 0
      rwa [one_smul]

abbrev e {n : ℕ} (i : Fin n) : V n := Pi.single i 1

theorem basis_test {n k : ℕ} (p : List (Term n)) (rows : Fin k → V n)
    (h0 : ∀ i j, d₂ (evalANF p) (rows i) (rows j) 0 = 0)
    (he : ∀ i j s, d₂ (evalANF p) (rows i) (rows j) (e s) = 0) :
    ∀ u ∈ Submodule.span Bit (Set.range rows),
      ∀ v ∈ Submodule.span Bit (Set.range rows), ∀ x, d₂ (evalANF p) u v x = 0 := by
  have hrow (i j) (x : V n) : d₂ (evalANF p) (rows i) (rows j) x = 0 := by
    let A : V n →ₗ[Bit] Bit :=
      { toFun := d₂ (evalANF p) (rows i) (rows j)
        map_add' := by intros; simp [anf_affine, h0]
        map_smul' := by
          intro c z
          fin_cases c
          · change d₂ (evalANF p) (rows i) (rows j) ((0 : Bit) • z) =
              (0 : Bit) • d₂ (evalANF p) (rows i) (rows j) z
            rw [zero_smul, zero_smul, h0]
          · change d₂ (evalANF p) (rows i) (rows j) ((1 : Bit) • z) =
              (1 : Bit) • d₂ (evalANF p) (rows i) (rows j) z
            rw [one_smul, one_smul] }
    change A x = 0
    have hz : ∀ s : Fin n, A (e s) = 0 := he i j
    have hx : (∑ s : Fin n, x s • e s) = x := by
      ext z
      rw [Finset.sum_apply, Finset.sum_eq_single z]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj.symm]
      · simp
    rw [← hx, map_sum]
    simp [hz]
  have hspan (j : Fin k) : Submodule.span Bit (Set.range rows) ≤
      zeroDirections (evalANF p) (rows j) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hrow i j)
  intro u hu v hv
  have hspan' : Submodule.span Bit (Set.range rows) ≤
      zeroDirections (evalANF p) u := Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩ x
    rw [d₂_swap]
    exact hspan j hu x)
  intro x
  rw [d₂_swap]
  exact hspan' hv x

/-- The executable geometric test, using at most k²(n+1) second differences. -/
def verify {n k : ℕ} (p : List (Term n)) (rows : Fin k → V n) : Bool :=
  (List.finRange k).all (fun i => (List.finRange k).all (fun j =>
    decide (d₂ (evalANF p) (rows i) (rows j) 0 = 0) &&
      (List.finRange n).all (fun a => decide (d₂ (evalANF p) (rows i) (rows j) (e a) = 0))))

theorem verify_spec {n k : ℕ} (p : List (Term n)) (rows : Fin k → V n) :
    verify p rows = true ↔
      ∀ u ∈ Submodule.span Bit (Set.range rows),
        ∀ v ∈ Submodule.span Bit (Set.range rows), ∀ x, d₂ (evalANF p) u v x = 0 := by
  simp only [verify, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact basis_test p rows (fun i j => (h i j).1) (fun i j => (h i j).2)
  · intro h i j
    have hr (a : Fin k) : rows a ∈ Submodule.span Bit (Set.range rows) := Submodule.subset_span (Set.mem_range_self a)
    exact ⟨h _ (hr i) _ (hr j) 0, fun a => h _ (hr i) _ (hr j) (e a)⟩

end CubicANFWitness

#print axioms CubicANFWitness.basis_test

#print axioms CubicANFWitness.verify_spec
