module

public import QuadraticRadicalGrade
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QuadraticCensus

structure GaussianState where
  row : Array Nat
  pow2 : Array Nat

/-- Computes one table row and the initial powers of two in tandem. The
recursion carries only the immediately preceding row, not a Pascal tree. -/
def gaussianState : Nat → GaussianState
  | 0 => ⟨#[1],#[1]⟩
  | n+1 =>
      let previous := gaussianState n
      { row := Array.ofFn (n := n+2) (fun j =>
          match j.val with
          | 0 => 1
          | k+1 => previous.row.getD (k+1) 0 +
                    previous.pow2.getD (n-k) 0 * previous.row.getD k 0)
        pow2 := previous.pow2.push (2*previous.pow2.getD n 0) }

def gaussianFast (n k : Nat) : Nat :=
  (gaussianState n).row.getD k 0

@[simp] theorem gaussianState_row_size (n : Nat) : (gaussianState n).row.size = n+1 := by
  cases n <;> simp [gaussianState]

@[simp] theorem gaussianState_pow_size (n : Nat) : (gaussianState n).pow2.size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussianState,ih]

theorem gaussRank_eq_zero_of_lt {n k : Nat} (h : n<k) : gaussRank n k=0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k =>
      change gaussRank n (k+1) + 2^(n-k)*gaussRank n k = 0
      rw [ih (by omega : n<k+1),ih (by omega : n<k),mul_zero,add_zero]

theorem arrayGetD_in {A : Array Nat} {k : Nat} (hk : k<A.size) : A.getD k 0 = A[k] := by
  simp [Array.getD_eq_getD_getElem?,getElem?_pos,hk]

theorem arrayGetD_out {A : Array Nat} {k : Nat} (hk : A.size≤k) : A.getD k 0=0 := by
  simp [Array.getD_eq_getD_getElem?,getElem?_neg,not_lt.mpr hk]

theorem arrayGetD_push_lt {A : Array Nat} {k v : Nat} (hk : k<A.size) :
    (A.push v).getD k 0 = A.getD k 0 := by
  rw [arrayGetD_in (by simpa only [Array.size_push] using Nat.lt_succ_of_lt hk),
    Array.getElem_push_lt hk, ← arrayGetD_in hk]

theorem arrayGetD_push_end (A : Array Nat) (v : Nat) : (A.push v).getD A.size 0 = v := by
  rw [arrayGetD_in (by simp),Array.getElem_push_eq]

theorem arrayGetD_ofFn {n k : Nat} (f : Fin n → Nat) (hk : k<n) :
    (Array.ofFn f).getD k 0 = f ⟨k,hk⟩ := by
  simp [Array.getD_eq_getD_getElem?,hk]

theorem gaussianState_pow_correct (n k : Nat) (hk : k≤n) :
    (gaussianState n).pow2.getD k 0=2^k := by
  induction n generalizing k with
  | zero => have : k=0 := by omega
            subst k
            rfl
  | succ n ih =>
    by_cases h : k≤n
    · change ((gaussianState n).pow2.push (2*(gaussianState n).pow2.getD n 0)).getD k 0 = _
      have hlt : k < (gaussianState n).pow2.size := by simpa using h
      rw [arrayGetD_push_lt hlt, ih k h]
    · have he : k=n+1 := by omega
      subst k
      change ((gaussianState n).pow2.push (2*(gaussianState n).pow2.getD n 0)).getD (n+1) 0 = _
      have hh := arrayGetD_push_end (gaussianState n).pow2 (2*(gaussianState n).pow2.getD n 0)
      rw [gaussianState_pow_size] at hh
      rw [hh,ih n le_rfl,pow_succ,mul_comm]

theorem gaussianFast_eq (n k : Nat) : gaussianFast n k = gaussRank n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      unfold gaussianFast
      rw [arrayGetD_out (by simp [gaussianState])]
      rfl
  | succ n ih =>
    by_cases h : k ≤ n+1
    · unfold gaussianFast
      change (Array.ofFn (n:=n+2) (fun j =>
        match j.val with
        | 0 => 1
        | l+1 => (gaussianState n).row.getD (l+1) 0 +
          (gaussianState n).pow2.getD (n-l) 0 * (gaussianState n).row.getD l 0)).getD k 0 = _
      rw [arrayGetD_ofFn _ (by omega)]
      cases k with
      | zero => rfl
      | succ k =>
        change gaussianFast n (k+1) + (gaussianState n).pow2.getD (n-k) 0 *
          gaussianFast n k = _
        rw [ih,ih,gaussianState_pow_correct n (n-k) (Nat.sub_le _ _)]
        rfl
    · unfold gaussianFast
      rw [arrayGetD_out (by simp; omega),gaussRank_eq_zero_of_lt (by omega)]

/-- Counts only additions and multiplications of whole Nat values, not bit
ops or machine time: each nonzero-index recurrence cell has two operations,
and the new precomputed power requires one doubling. -/
def gaussianArithmeticOps : Nat → Nat
  | 0 => 0
  | n+1 => gaussianArithmeticOps n + 2*(n+1)+1

theorem gaussianArithmeticOps_eq (n : Nat) : gaussianArithmeticOps n = n*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gaussianArithmeticOps,ih]; ring

theorem gaussRank_magnitude (n k : Nat) : gaussRank n k ≤ 2^(n*n) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussRank]
  | succ n ih =>
    cases k with
    | zero => exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      change gaussRank n (k+1) + 2^(n-k)*gaussRank n k ≤ _
      have hn : 1 ≤ (2 : Nat)^n := Nat.one_le_pow _ _ (by decide)
      have hh : (2 : Nat)^(n-k) ≤ 2^n :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      calc
        _ ≤ 2^n * 2^(n*n) + 2^n * 2^(n*n) := Nat.add_le_add
          ((ih _).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2^(n*n)) hn))
          (Nat.mul_le_mul hh (ih _))
        _ = 2^(n*n+n+1) := by rw [pow_succ,pow_add]; ring
        _ ≤ 2^((n+1)*(n+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem gaussianFast_resource (n k : Nat) :
    (gaussianState n).row.size + (gaussianState n).pow2.size = 2*(n+1) ∧
      gaussianFast n k ≤ 2^(n*n) ∧ gaussianArithmeticOps n = n*(n+2) := by
  refine ⟨?_,?_,gaussianArithmeticOps_eq n⟩
  · rw [gaussianState_row_size,gaussianState_pow_size,two_mul]
  · rw [gaussianFast_eq]
    exact gaussRank_magnitude n k

example : gaussianFast 4 2 = 35 := by decide
example : gaussianFast 4 5 = 0 := by decide

#print axioms gaussianFast_resource
#print axioms gaussianFast_eq
#print axioms gaussianArithmeticOps_eq
end QuadraticCensus
