module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

@[expose] public section

namespace BinaryListRank
abbrev B := ZMod 2
abbrev V (n : ℕ) := Fin n → B

def clear {n : ℕ} (v : V (n+1)) : V (n+1) →ₗ[B] V n where
  toFun r j := r j.succ - r 0 * v j.succ
  map_add' r s := by ext j; simp only [Pi.add_apply]; ring
  map_smul' a r := by ext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def materialize {n : ℕ} (r : V n) : V n :=
  let a := Array.ofFn r
  fun i => a[i.val]!

theorem materialize_eq {n : ℕ} (r : V n) : materialize r = r := by
  funext i
  simp [materialize, getElem!_pos]

def run : (n : ℕ) → List (V n) → ℕ
  | 0, _ => 0
  | n+1, l =>
    match l.find? (fun v => decide (v 0 = 1)) with
    | none => run n (l.map (fun r => materialize (clear 0 r)))
    | some v => 1 + run n (l.map (fun r => materialize (clear v r)))

abbrev span {n : ℕ} (l : List (V n)) :=
  Submodule.span B {x | x ∈ l}

theorem rank_step {n : ℕ} (l : List (V (n+1))) (v : V (n+1)) :
    Module.finrank B (span l) =
      Module.finrank B (span (l.map (clear v))) +
      Module.finrank B (LinearMap.ker ((clear v).domRestrict (span l))) := by
  have hr : LinearMap.range ((clear v).domRestrict (span l)) =
      span (l.map (clear v)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  rw [← hr, LinearMap.finrank_range_add_finrank_ker]

theorem clear_eq_zero_iff {n : ℕ} (v r : V (n+1)) (hv : v 0 = 1) :
    clear v r = 0 ↔ r = r 0 • v := by
  constructor
  · intro h
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hv]
    · have e := congrFun h j
      change r j.succ - r 0 * v j.succ = 0 at e
      exact sub_eq_zero.mp e
  · intro h
    ext j
    change r j.succ - r 0 * v j.succ = 0
    exact sub_eq_zero.mpr (congrFun h j.succ)

theorem ker_pivot {n : ℕ} (l : List (V (n+1))) (v : V (n+1))
    (hv : v 0 = 1) (hm : v ∈ l) :
    Module.finrank B (LinearMap.ker ((clear v).domRestrict (span l))) = 1 := by
  let w : span l := ⟨v, Submodule.subset_span hm⟩
  have hk : LinearMap.ker ((clear v).domRestrict (span l)) =
      Submodule.span B {w} := by
    ext r
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change clear v r.val = 0 ↔ _
    rw [clear_eq_zero_iff _ _ hv]
    constructor
    · intro h
      exact ⟨r.val 0, Subtype.ext h.symm⟩
    · rintro ⟨a, ha⟩
      have he : a • v = r.val := congrArg Subtype.val ha
      have h0 : a = r.val 0 := by simpa [hv] using congrFun he 0
      rw [← h0, he]
  rw [hk]
  apply finrank_span_singleton
  intro hz
  have h0 : v 0 = 0 := congrFun (congrArg Subtype.val hz) 0
  exact one_ne_zero (hv.symm.trans h0)

theorem ker_no_pivot {n : ℕ} (l : List (V (n+1)))
    (h : ∀ r ∈ l, r 0 = 0) :
    Module.finrank B (LinearMap.ker ((clear 0).domRestrict (span l))) = 0 := by
  have hh : ∀ r : span l, r.val 0 = 0 := by
    intro r
    exact Submodule.span_induction (fun x hx => h x hx) rfl
      (fun x y _ _ hx hy => by simp [hx,hy])
      (fun a x _ hx => by simp [hx]) r.property
  have hk : LinearMap.ker ((clear 0).domRestrict (span l)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    apply Subtype.ext
    ext i
    refine Fin.cases (hh r) (fun j => ?_) i
    have htail := congrFun (LinearMap.mem_ker.mp hr) j
    change r.val j.succ - r.val 0 * 0 = 0 at htail
    simpa using htail
  rw [hk, finrank_bot]

theorem run_eq : ∀ (n : ℕ) (l : List (V n)), run n l = Module.finrank B (span l)
  | 0, l => by
    change 0 = _
    have hs : span l = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x _
      exact Subsingleton.elim _ _
    rw [hs,finrank_bot]
  | n+1, l => by
    rw [run]
    simp only [materialize_eq]
    split
    · rename_i hh
      have hn : ∀ r ∈ l, r 0 = 0 := by
        intro r hr
        have h1 : r 0 ≠ 1 := by
          have hf := (List.find?_eq_none.mp hh) r hr
          simpa using hf
        have hb : ∀ x : B, x = 0 ∨ x = 1 := by decide
        exact (hb _).resolve_right h1
      calc
        _ = Module.finrank B (span (l.map (clear 0))) := run_eq n _
        _ = _ := by simpa only [ker_no_pivot l hn, Nat.add_zero] using (rank_step l 0).symm
    · rename_i v hv
      have hm := List.mem_of_find?_eq_some hv
      have h1 : v 0 = 1 := by
        have hf : (fun z : V (n+1) => decide (z 0 = 1)) v = true := List.find?_some (p := fun z : V (n+1) => decide (z 0 = 1)) hv
        exact of_decide_eq_true hf
      calc
        _ = 1 + Module.finrank B (span (l.map (clear v))) := congrArg (1 + ·) (run_eq n _)
        _ = _ := by simpa only [ker_pivot l v h1 hm, Nat.add_comm] using (rank_step l v).symm

theorem matrix_run_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) B) :
    run n (List.ofFn A.col) = A.rank := by
  rw [run_eq, Matrix.rank_eq_finrank_span_cols]
  have hs : {x | x ∈ List.ofFn A.col} = Set.range A.col := by
    ext x
    simp [List.mem_ofFn, Set.mem_range]
  unfold span
  rw [hs]

example : run 0 [] = 0 := by decide
example : run 2 [![1, 1], ![1, 1]] = 1 := by decide
example : run 3 [![0, 1, 1], ![0, 1, 0], ![0, 0, 1]] = 2 := by decide

#print axioms run_eq
#print axioms matrix_run_eq
end BinaryListRank
