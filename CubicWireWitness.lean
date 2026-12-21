module

public import CubicCanonicalAcceptance
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace CubicANFWitness

def wireWidth (n k : ℕ) : ℕ := k*n+k*n

def rowIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (wireWidth n k) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i,j)))

def pivotIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (wireWidth n k) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (i,j)))

def bitOfBool (b : Bool) : Bit := if b then 1 else 0

theorem bitOfBool_decide (v : Bit) : bitOfBool (decide (v = 1)) = v := by decide +revert

def wireTable {n k : ℕ} (c : (Fin k → V n) × (Fin k → Fin n)) :
    Fin (wireWidth n k) → Bool :=
  fun t => match finSumFinEquiv.symm t with
    | .inl u => let p := finProdFinEquiv.symm u; decide (c.1 p.1 p.2 = 1)
    | .inr u => let p := finProdFinEquiv.symm u; decide (c.2 p.1 = p.2)

@[simp] theorem wireTable_row {n k} (c : (Fin k → V n) × (Fin k → Fin n)) (i) (j) :
    wireTable c (rowIndex i j) = decide (c.1 i j = 1) := by
  simp [wireTable, rowIndex]

@[simp] theorem wireTable_pivot {n k} (c : (Fin k → V n) × (Fin k → Fin n)) (i) (j) :
    wireTable c (pivotIndex i j) = decide (c.2 i = j) := by
  unfold wireTable pivotIndex
  rw [Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_apply]

def wireEncode {n k : ℕ} (c : (Fin k → V n) × (Fin k → Fin n)) : List Bool :=
  List.ofFn (wireTable c)

@[simp] theorem wireEncode_length {n k} (c : (Fin k → V n) × (Fin k → Fin n)) :
    (wireEncode c).length = wireWidth n k := by simp [wireEncode]

def readRows {n k : ℕ} (b : Fin (wireWidth n k) → Bool) : Fin k → V n :=
  fun i j => bitOfBool (b (rowIndex i j))

def findPivot {n k : ℕ} (b : Fin (wireWidth n k) → Bool) (i : Fin k) : Option (Fin n) :=
  (List.finRange n).find? (fun j => b (pivotIndex i j))

@[simp] theorem readRows_encode {n k} (c : (Fin k → V n) × (Fin k → Fin n)) :
    readRows (wireTable c) = c.1 := by
  funext i j
  simp [readRows, bitOfBool_decide]

@[simp] theorem findPivot_encode {n k} (c : (Fin k → V n) × (Fin k → Fin n)) (i) :
    findPivot (wireTable c) i = some (c.2 i) := by
  unfold findPivot
  simp only [wireTable_pivot]
  apply List.find?_eq_some_iff_append.mpr
  obtain ⟨as,bs,hab⟩ := List.append_of_mem (List.mem_finRange (c.2 i))
  refine ⟨by simp, as, bs, hab, ?_⟩
  have hnd := List.nodup_finRange n
  rw [hab, List.nodup_append] at hnd
  intro a ha
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro h
  exact hnd.2.2 a ha (c.2 i) (by simp) h.symm

def wireTest {n : ℕ} (p : List (Term n)) (k : ℕ)
    (b : Fin (wireWidth n k) → Bool) : Bool :=
  if hp : ∀ i, (findPivot b i).isSome then
    let c := (readRows b, fun i => (findPivot b i).get (hp i))
    (List.finRange (wireWidth n k)).all (fun t => b t == wireTable c t) &&
      (verifyReduced c.1 c.2 && verify p c.1)
  else false

def wireVerify {n : ℕ} (p : List (Term n)) (k : ℕ) (l : List Bool) : Bool :=
  if h : l.length = wireWidth n k then
    wireTest p k (fun t => l.get (Fin.cast h.symm t))
  else false

theorem wireTest_encode {n k} (p : List (Term n))
    (c : (Fin k → V n) × (Fin k → Fin n)) :
    wireTest p k (wireTable c) = (verifyReduced c.1 c.2 && verify p c.1) := by
  have hp : ∀ i, (findPivot (wireTable c) i).isSome := by simp
  unfold wireTest
  rw [dite_eq_left hp]
  simp

theorem wireVerify_encode {n k} (p : List (Term n))
    (c : (Fin k → V n) × (Fin k → Fin n)) :
    wireVerify p k (wireEncode c) = (verifyReduced c.1 c.2 && verify p c.1) := by
  unfold wireVerify
  rw [dite_eq_left (wireEncode_length c)]
  have hg : (fun t => (wireEncode c).get (Fin.cast (wireEncode_length c).symm t)) =
      wireTable c := by funext t; simp [wireEncode]; rfl
  rw [hg, wireTest_encode]

theorem wireEncode_injective {n k} :
    Function.Injective (wireEncode : ((Fin k → V n) × (Fin k → Fin n)) → List Bool) := by
  intro c d h
  have hw : wireTable c = wireTable d := by
    funext t
    have hh := congrArg (fun l : List Bool => l[t.val]?) h
    simpa [wireEncode, List.getElem?_ofFn, t.isLt] using hh
  apply Prod.ext
  · rw [← readRows_encode c, ← readRows_encode d, hw]
  · funext i
    have hx := congrArg (fun b => findPivot b i) hw
    simpa using hx

theorem wireVerify_sound {n : ℕ} (p : List (Term n)) (k : ℕ) (l : List Bool)
    (h : wireVerify p k l = true) :
    ∃ c : AcceptedCertificate p k, wireEncode c.val = l := by
  unfold wireVerify at h
  split at h
  next hn =>
    let b := fun t : Fin (wireWidth n k) => l.get (Fin.cast hn.symm t)
    change wireTest p k b = true at h
    unfold wireTest at h
    split at h
    next hp =>
      let c := (readRows b, fun i => (findPivot b i).get (hp i))
      rw [Bool.and_eq_true] at h
      have he : wireTable c = b := by
        funext t
        have ht := (List.all_eq_true.mp h.1) t (List.mem_finRange t)
        have hEq : b t = wireTable c t := by simpa [c] using ht
        exact hEq.symm
      refine ⟨⟨c,h.2⟩,?_⟩
      unfold wireEncode
      rw [he]
      apply List.ext_get
      · simp [hn]
      · intro j hj hj'
        simp [b]
    next => contradiction
  next => contradiction

noncomputable def acceptedWiresEquiv {n : ℕ} (p : List (Term n)) (k : ℕ) :
    {l : List Bool // wireVerify p k l = true} ≃ AcceptedSpace p k :=
  (Equiv.ofBijective
    (fun c : AcceptedCertificate p k => (⟨wireEncode c.val, by
      rw [wireVerify_encode]; exact c.property⟩ :
        {l : List Bool // wireVerify p k l = true}))
    ⟨fun _ _ h => Subtype.ext (wireEncode_injective (congrArg Subtype.val h)),
      fun l => by
        obtain ⟨c,hc⟩ := wireVerify_sound p k l.val l.property
        exact ⟨c, Subtype.ext hc⟩⟩).symm.trans (acceptedCertificatesEquiv p k)

theorem wire_width_bound {n k : ℕ} (hk : k ≤ n) : wireWidth n k ≤ 2*n^2 := by
  unfold wireWidth
  have h := Nat.mul_le_mul_right n hk
  simpa [pow_two, two_mul] using Nat.add_le_add h h

theorem wireVerify_length {n : ℕ} (p : List (Term n)) (k : ℕ) (l : List Bool)
    (h : wireVerify p k l = true) : l.length = wireWidth n k := by
  by_contra hn
  simp [wireVerify, hn] at h

theorem accepted_wire_length_le {n k : ℕ} (p : List (Term n)) (hk : k ≤ n)
    (l : List Bool) (h : wireVerify p k l = true) :
    l.length ≤ 2*n^2 := by rw [wireVerify_length p k l h]; exact wire_width_bound hk

#print axioms acceptedWiresEquiv
#print axioms accepted_wire_length_le
#print axioms wire_width_bound
end CubicANFWitness
