module

public import CubicReducedWitness

@[expose] public section
namespace CubicANFWitness
open scoped BigOperators

def prependZero (n : ℕ) : V n →ₗ[Bit] V (n+1) where
  toFun x := Fin.cons (α := fun _ : Fin (n+1) => Bit) (0 : Bit) x
  map_add' a b := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem prepend_zero_apply (n : ℕ) (x : V n) :
    prependZero n x 0 = 0 := rfl
@[simp] theorem prepend_succ_apply (n : ℕ) (x : V n) (i : Fin n) :
    prependZero n x i.succ = x i := rfl

def ReducedRows.shift {n k : ℕ} (M : ReducedRows n k) : ReducedRows (n+1) k where
  row i := prependZero n (M.row i)
  pivot i := (M.pivot i).succ
  sorted := fun _ _ h => Fin.succ_lt_succ_iff.mpr (M.sorted h)
  entries i j := M.entries i j
  left_zero i j h := by
    refine Fin.cases ?_ (fun q => ?_) j h
    · intro _; rfl
    · intro hq
      exact M.left_zero i q (Fin.succ_lt_succ_iff.mp hq)

theorem ReducedRows.shift_space {n k : ℕ} (M : ReducedRows n k) :
    M.shift.space = M.space.map (prependZero n) := by
  unfold ReducedRows.space
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨M.row i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

def ReducedRows.push {n k : ℕ} (M : ReducedRows n k) (v : V (n+1))
    (hv : v 0 = 1) (hz : ∀ j, v (M.pivot j).succ = 0) :
    ReducedRows (n+1) (k+1) where
  row := Fin.cons v M.shift.row
  pivot := Fin.cons 0 M.shift.pivot
  sorted := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact fun h => False.elim ((lt_irrefl _) h)
    · intro _; simp [ReducedRows.shift]
    · intro h; exact False.elim (Fin.not_lt_zero _ h)
    · intro h
      exact M.shift.sorted (Fin.succ_lt_succ_iff.mp h)
  entries := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simpa using hv
    · simp [ReducedRows.shift, hz, Ne.symm (Fin.succ_ne_zero j')]
    · simp [ReducedRows.shift]
    · simpa using M.shift.entries i' j'
  left_zero := by
    intro i s
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro h; exact False.elim (Fin.not_lt_zero _ h)
    · exact M.shift.left_zero i' s

theorem ReducedRows.mem_push_of_shift {n k : ℕ} (M : ReducedRows n k) (v : V (n+1))
    (hv : v 0 = 1) (hz : ∀ j, v (M.pivot j).succ = 0)
    {x} (hx : x ∈ M.shift.space) : x ∈ (M.push v hv hz).space := by
  apply (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.succ,rfl⟩

theorem exists_reducedRows (n : ℕ) (W : Submodule Bit (V n)) :
    ∃ k, ∃ M : ReducedRows n k, M.space = W := by
  classical
  induction n with
  | zero =>
    let M : ReducedRows 0 0 := ⟨Fin.elim0,Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    exact ⟨0,M,Subsingleton.elim _ _⟩
  | succ n ih =>
    let W₀ : Submodule Bit (V n) := W.comap (prependZero n)
    obtain ⟨k,M,hM⟩ := ih W₀
    have htail (x : V (n+1)) (h : x 0 = 0) : prependZero n (Fin.tail x) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h.symm
      · rfl
    have hshift (x : V (n+1)) (h : x ∈ W) (hx : x 0 = 0) : x ∈ M.shift.space := by
      rw [M.shift_space,hM]
      exact ⟨Fin.tail x, by change prependZero n (Fin.tail x) ∈ W; rwa [htail x hx],
        htail x hx⟩
    have hsub : M.shift.space ≤ W := by
      rw [M.shift_space,hM,Submodule.map_le_iff_le_comap]
    by_cases hv0 : ∀ x ∈ W, x 0 = 0
    · exact ⟨k,M.shift,le_antisymm hsub (fun x hx => hshift x hx (hv0 x hx))⟩
    · push Not at hv0
      obtain ⟨v,hv,hv0⟩ := hv0
      have hv1 : v 0 = 1 :=
        ((show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (v 0)).resolve_left hv0
      let t : V (n+1) := ∑ i, v (M.pivot i).succ • M.shift.row i
      have ht : t ∈ M.shift.space := Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      have ht0 : t 0 = 0 := by
        unfold t
        rw [Finset.sum_apply]
        simp [ReducedRows.shift]
      have htj (j : Fin k) : t (M.pivot j).succ = v (M.pivot j).succ := by
        unfold t
        rw [Finset.sum_apply,Finset.sum_eq_single j]
        · simp [ReducedRows.shift,M.entries]
        · intro i _ hi
          simp [ReducedRows.shift,M.entries,hi]
        · simp
      let u := v-t
      have hu : u ∈ W := W.sub_mem hv (hsub ht)
      have hu0 : u 0 = 1 := by simp [u,hv1,ht0]
      have huz (j : Fin k) : u (M.pivot j).succ = 0 := by simp [u,htj]
      let N := M.push u hu0 huz
      have hNu : u ∈ N.space := Submodule.subset_span ⟨0,rfl⟩
      refine ⟨k+1,N,le_antisymm ?_ ?_⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hu
        · exact hsub (Submodule.subset_span (Set.mem_range_self j))
      · intro x hx
        have hx' : x - x 0 • u ∈ W := W.sub_mem hx (W.smul_mem _ hu)
        have hx0 : (x - x 0 • u) 0 = 0 := by simp [hu0]
        have hn := M.mem_push_of_shift u hu0 huz (hshift _ hx' hx0)
        have ha := N.space.add_mem hn (N.space.smul_mem (x 0) hNu)
        simpa using ha

theorem exists_reducedRows_finrank (n : ℕ) (W : Submodule Bit (V n)) :
    ∃ M : ReducedRows n (Module.finrank Bit W), M.space = W := by
  obtain ⟨k,M,hM⟩ := exists_reducedRows n W
  have h := M.dimension
  rw [hM] at h
  subst k
  exact ⟨M,hM⟩

theorem ReducedRows.eq_of_space_eq {n k} (M N : ReducedRows n k)
    (h : M.space = N.space) : M = N := by
  have he := M.row_eq_of_space_eq N h
  have hr : Set.range M.pivot = Set.range N.pivot := by
    ext s
    rw [M.pivot_intrinsic, N.pivot_intrinsic, h]
  have hp := (M.sorted.range_inj_of_wellFoundedLT N.sorted).mp hr
  cases M; cases N
  cases he; cases hp
  rfl

noncomputable def reducedRowsEquivRankSubspace (n k : ℕ) :
    ReducedRows n k ≃ { W : Submodule Bit (V n) // Module.finrank Bit W = k } :=
  Equiv.ofBijective (fun M => ⟨M.space,M.dimension⟩) ⟨
    fun M N h => M.eq_of_space_eq N (congrArg Subtype.val h),
    by
      rintro ⟨W,hW⟩
      obtain ⟨l,M,hM⟩ := exists_reducedRows n W
      have h : l = k := M.dimension.symm.trans (hM ▸ hW)
      subst l
      exact ⟨M,Subtype.ext hM⟩⟩

#print axioms exists_reducedRows_finrank
#print axioms reducedRowsEquivRankSubspace
end CubicANFWitness
