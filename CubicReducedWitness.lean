module

public import CubicANFWitness

@[expose] public section

namespace CubicANFWitness
open scoped BigOperators

/-- Nonzero vectors in RREF order, with their leading pivot coordinates. -/
structure ReducedRows (n k : ℕ) where
  row : Fin k → V n
  pivot : Fin k → Fin n
  sorted : StrictMono pivot
  entries : ∀ i j, row i (pivot j) = if i = j then 1 else 0
  left_zero : ∀ i s, s < pivot i → row i s = 0

def ReducedRows.space {n k} (M : ReducedRows n k) : Submodule Bit (V n) :=
  Submodule.span Bit (Set.range M.row)

theorem ReducedRows.expand {n k} (M : ReducedRows n k) {x : V n}
    (hx : x ∈ M.space) : (∑ i, x (M.pivot i) • M.row i) = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j,rfl⟩
    rw [Finset.sum_eq_single j]
    · simp [M.entries]
    · intro i _ hi
      simp [M.entries, hi.symm]
    · simp
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  · intro c x _ hx
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx]

/-- The pivot set is determined by the span: a coordinate occurs as a
    pivot iff it is the leftmost nonzero coordinate of a vector in that span. -/
theorem ReducedRows.pivot_intrinsic {n k} (M : ReducedRows n k) (j : Fin n) :
    j ∈ Set.range M.pivot ↔ ∃ x ∈ M.space, x j = 1 ∧ ∀ s < j, x s = 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨M.row i, Submodule.subset_span (Set.mem_range_self i), by simp [M.entries],
      M.left_zero i⟩
  · rintro ⟨x,hx,hj,hl⟩
    by_contra h
    have hxj := congrFun (M.expand hx) j
    rw [Finset.sum_apply, hj] at hxj
    have ha : ∀ i ∈ (Finset.univ : Finset (Fin k)), (x (M.pivot i) • M.row i) j = 0 := by
      intro i _
      rcases lt_trichotomy (M.pivot i) j with hi|he|hi
      · simp [hl _ hi]
      · exact False.elim (h ⟨i,he⟩)
      · simp [M.left_zero _ _ hi]
    rw [Finset.sum_eq_zero ha] at hxj
    exact zero_ne_one hxj

/-- Equal spans have exactly the same row at each common pivot. -/
theorem ReducedRows.row_at_pivot {n k l} (M : ReducedRows n k) (N : ReducedRows n l)
    (hW : M.space = N.space) (i : Fin k) (j : Fin l)
    (hp : M.pivot i = N.pivot j) : M.row i = N.row j := by
  have hs : Set.range M.pivot = Set.range N.pivot := by
    ext s
    rw [M.pivot_intrinsic, N.pivot_intrinsic, hW]
  have hmem : M.row i ∈ N.space := hW ▸ Submodule.subset_span (Set.mem_range_self i)
  rw [← N.expand hmem, Finset.sum_eq_single j]
  · simp [← hp, M.entries]
  · intro a _ ha
    obtain ⟨b,hb⟩ := (show N.pivot a ∈ Set.range M.pivot by rw [hs]; exact Set.mem_range_self a)
    have hbi : i ≠ b := by
      intro eq
      apply ha
      exact N.sorted.injective (hb.symm.trans (eq.symm ▸ hp))
    simp [← hb, M.entries, hbi]
  · simp

theorem ReducedRows.row_eq_of_space_eq {n k} (M N : ReducedRows n k)
    (hW : M.space = N.space) : M.row = N.row := by
  have hr : Set.range M.pivot = Set.range N.pivot := by
    ext s
    rw [M.pivot_intrinsic, N.pivot_intrinsic, hW]
  have hp : M.pivot = N.pivot := (M.sorted.range_inj_of_wellFoundedLT N.sorted).mp hr
  funext i
  exact M.row_at_pivot N hW i i (congrFun hp i)

theorem ReducedRows.independent {n k} (M : ReducedRows n k) :
    LinearIndependent Bit M.row := by
  rw [Fintype.linearIndependent_iffₛ]
  intro f g eq j
  have h (c : Fin k → Bit) : (∑ i, c i • M.row i) (M.pivot j) = c j := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [M.entries]
    · intro i _ hi
      simp [M.entries, hi]
    · simp
  simpa only [h] using congrFun eq (M.pivot j)

theorem ReducedRows.dimension {n k} (M : ReducedRows n k) :
    Module.finrank Bit M.space = k := by
  rw [ReducedRows.space, finrank_span_eq_card M.independent, Fintype.card_fin]

/-- A candidate carries pivots explicitly. They are uniquely determined by
    the rows, so allowing them in the certificate adds no accepting witnesses. -/
def verifyReduced {n k} (rows : Fin k → V n) (pivot : Fin k → Fin n) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all (fun j =>
      decide (i < j → pivot i < pivot j) &&
      decide (rows i (pivot j) = if i = j then 1 else 0)) &&
    (List.finRange n).all (fun s => decide (s < pivot i → rows i s = 0))

theorem verifyReduced_spec {n k} (rows : Fin k → V n) (pivot : Fin k → Fin n) :
    verifyReduced rows pivot = true ↔ ∃ M : ReducedRows n k, M.row = rows ∧ M.pivot = pivot := by
  simp only [verifyReduced, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hmono : StrictMono pivot := fun i j hij => ((h i).1 j).1 hij
    exact ⟨⟨rows, pivot, hmono, fun i j => ((h i).1 j).2, fun i s => (h i).2 s⟩, rfl, rfl⟩
  · rintro ⟨M,rfl,rfl⟩ i
    exact ⟨fun j => ⟨fun h => M.sorted h, M.entries i j⟩, M.left_zero i⟩

end CubicANFWitness

#print axioms CubicANFWitness.ReducedRows.row_at_pivot

#print axioms CubicANFWitness.ReducedRows.row_eq_of_space_eq

#print axioms CubicANFWitness.ReducedRows.dimension
#print axioms CubicANFWitness.verifyReduced_spec
