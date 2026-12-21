module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section
/-!
# Finite sums and products over `range n`, core Lean only

Mathlib is not available on this machine, so `∑ j in range n, f j` is replaced by
`sumTo f n`, defined by recursion: `sumTo f 0 = 0`, `sumTo f (n+1) = sumTo f n + f n`.
Hence `sumTo f n = f 0 + f 1 + ⋯ + f (n-1)`, exactly `∑ j ∈ range n, f j`.
Likewise `prodTo f n = ∏ j ∈ range n, f j`.
-/

namespace CubicPaddedRadixCore

/-- `sumTo f n = ∑ j ∈ range n, f j`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `prodTo f n = ∏ j ∈ range n, f j`. -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

@[simp] theorem sumTo_zero (f : Nat → Nat) : sumTo f 0 = 0 := rfl
@[simp] theorem sumTo_succ (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = sumTo f n + f n := rfl
@[simp] theorem prodTo_zero (f : Nat → Nat) : prodTo f 0 = 1 := rfl
@[simp] theorem prodTo_succ (f : Nat → Nat) (n : Nat) :
    prodTo f (n + 1) = prodTo f n * f n := rfl

theorem sumTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem prodTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    prodTo f n = prodTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodTo_succ]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun j => f j + g j) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumTo (fun j => c * f j) n = c * sumTo f n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumTo_succ, ih, Nat.mul_add]

/-- Peel off the first term: `∑_{j<n+1} f j = f 0 + ∑_{m<n} f (m+1)`. -/
theorem sumTo_succ' (f : Nat → Nat) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun m => f (m + 1)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumTo_succ, ih, sumTo_succ]; omega

/-- Peel off the first factor: `∏_{j<n+1} f j = f 0 * ∏_{m<n} f (m+1)`. -/
theorem prodTo_succ' (f : Nat → Nat) (n : Nat) :
    prodTo f (n + 1) = f 0 * prodTo (fun m => f (m + 1)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prodTo_succ, ih, prodTo_succ, Nat.mul_assoc]

end CubicPaddedRadixCore


/-!
# Radix extraction (manuscript Lemma `lem:extract`, final step)

If `0 < B` and every lower coefficient satisfies `c j < B` for `j < b`, then
`(∑_{j=0}^{b} c j * B^j) / B^b = c b` (natural-number floor division).
The top coefficient `c b` is unrestricted, so no bound on it is assumed.
-/

namespace CubicPaddedRadixCore

/-- Helper: `∑_{j<b} c j * B^j < B^b` when all `c j < B` for `j < b`. -/
theorem radix_lower_lt {B : Nat} (c : Nat → Nat) :
    ∀ b : Nat, (∀ j, j < b → c j < B) → sumTo (fun j => c j * B ^ j) b < B ^ b := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ n ih =>
    intro hc
    have h1 : sumTo (fun j => c j * B ^ j) n < B ^ n := ih (fun j hj => hc j (by omega))
    have h2 : c n + 1 ≤ B := hc n (by omega)
    have h3 : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
    rw [sumTo_succ, Nat.pow_succ, Nat.mul_comm (B ^ n) B]
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

/-- Main radix extraction: `(∑_{j=0}^{b} c j * B^j) / B^b = c b`. -/
theorem radix_extract {B b : Nat} (c : Nat → Nat) (hB : 0 < B)
    (hc : ∀ j, j < b → c j < B) :
    sumTo (fun j => c j * B ^ j) (b + 1) / B ^ b = c b := by
  have hpos : 0 < B ^ b := Nat.pow_pos hB
  rw [sumTo_succ, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt (radix_lower_lt c b hc), Nat.zero_add]

/-- Exact form of the full statement, also giving the remainder:
`P % B^b = ∑_{j<b} c j * B^j`. -/
theorem radix_extract_mod {B b : Nat} (c : Nat → Nat) (hc : ∀ j, j < b → c j < B) :
    sumTo (fun j => c j * B ^ j) (b + 1) % B ^ b = sumTo (fun j => c j * B ^ j) b := by
  rw [sumTo_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (radix_lower_lt c b hc)]

/-- The manuscript's last step: if `c b = R * 2^(b(b+1)/2)` then dividing the extracted
top digit by `2^(b(b+1)/2)` returns `R` exactly. -/
theorem radix_extract_R {B b R : Nat} (c : Nat → Nat) (hB : 0 < B)
    (hc : ∀ j, j < b → c j < B) (htop : c b = R * 2 ^ (b * (b + 1) / 2)) :
    sumTo (fun j => c j * B ^ j) (b + 1) / B ^ b / 2 ^ (b * (b + 1) / 2) = R := by
  rw [radix_extract c hB hc, htop,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

end CubicPaddedRadixCore

namespace CubicPaddedRadixCore
open scoped BigOperators

theorem sumTo_eq_sum_range (f : Nat → Nat) (n : Nat) :
    sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumTo_succ, Finset.sum_range_succ, ih]

private theorem padded_radix_coeff_lt (e b j : Nat) (R : Nat → Nat)
    (hj : j ≤ b) (hR : R j ≤ 2 ^ (e * b)) :
    R j * 2 ^ (j*(j+1)/2) < 2 ^ (e*b + b*(b+1)/2 + 2) := by
  have hm : j*(j+1) ≤ b*(b+1) :=
    Nat.mul_le_mul hj (Nat.add_le_add_right hj 1)
  have ht : j*(j+1)/2 ≤ b*(b+1)/2 := Nat.div_le_div_right hm
  calc
    _ ≤ 2 ^ (e*b) * 2 ^ (b*(b+1)/2) :=
      Nat.mul_le_mul hR (Nat.pow_le_pow_right (by decide) ht)
    _ = 2 ^ (e*b + b*(b+1)/2) := (Nat.pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem padded_radix_extract (e b L N : Nat) (R : Nat → Nat)
    (hb : b ≤ e) (hL : 0 < L)
    (hzero : ∀ j, b < j → R j = 0)
    (hcount : ∀ j, j < b → R j ≤ 2 ^ (e*b))
    (hN : N = L * ∑ j ∈ Finset.range (e+1),
      (R j * 2 ^ (j*(j+1)/2)) * (2 ^ (e*b + b*(b+1)/2 + 2)) ^ j) :
    N / L / (2 ^ (e*b + b*(b+1)/2 + 2)) ^ b / 2 ^ (b*(b+1)/2) = R b := by
  let B : Nat := 2 ^ (e*b + b*(b+1)/2 + 2)
  let c : Nat → Nat := fun j => R j * 2 ^ (j*(j+1)/2)
  have hpart : (∑ j ∈ Finset.range (b+1), c j * B^j) =
      ∑ j ∈ Finset.range (e+1), c j * B^j := by
    apply Finset.sum_subset
    · exact Finset.range_subset_range.mpr (by omega)
    · intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [c, hzero j (by omega)]
  rw [hN, Nat.mul_div_cancel_left _ hL]
  change (∑ j ∈ Finset.range (e+1), c j * B^j) / B^b / 2 ^ (b*(b+1)/2) = _
  rw [← hpart, ← sumTo_eq_sum_range]
  exact radix_extract_R c (Nat.pow_pos (by decide)) (fun j hj =>
    padded_radix_coeff_lt e b j R (Nat.le_of_lt hj) (hcount j hj)) rfl

#print axioms radix_lower_lt
#print axioms radix_extract
#print axioms radix_extract_R
#print axioms sumTo_eq_sum_range
#print axioms padded_radix_extract
end CubicPaddedRadixCore
