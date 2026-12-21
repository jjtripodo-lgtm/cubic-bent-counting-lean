module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace CubicBentEuclideanDecode

def digit (A D k W : Nat) : Nat :=
  (((W : Int) * (Nat.gcdA D A)^k) % (A : Int)).toNat

theorem digit_correct (A D k L i : Nat)
    (hcop : Nat.Coprime D A) (hi : i < A) :
    digit A D k (A*L+i*D^k) = i := by
  have bez := Nat.gcd_eq_gcd_ab D A
  rw [hcop] at bez
  have hd : (D : Int) * Nat.gcdA D A ≡ 1 [ZMOD (A : Int)] := by
    exact Int.modEq_iff_add_fac.mpr ⟨Nat.gcdB D A, bez⟩
  have hw : ((A*L+i*D^k : Nat) : Int) ≡ (i : Int)*(D : Int)^k [ZMOD (A : Int)] := by
    push_cast
    exact Int.modEq_iff_add_fac.mpr ⟨-(L : Int), by ring⟩
  have h := hw.mul_right ((Nat.gcdA D A)^k)
  have hp := (hd.pow k).mul_left (i : Int)
  rw [mul_pow, one_pow, mul_one] at hp
  have h' : ((A*L+i*D^k : Nat) : Int) * Nat.gcdA D A ^ k ≡ (i : Int) [ZMOD (A : Int)] :=
    h.trans (by convert hp using 1; ring)
  change _ % _ = _ % _ at h'
  unfold digit
  rw [h', Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hi), Int.toNat_natCast]

def packed (A D : Nat) (i : Nat → Nat) : Nat → Nat
  | 0 => i 0
  | k+1 => A * packed A D i k + i (k+1) * D^(k+1)

def recover (A D : Nat) : Nat → Nat → Nat → Nat
  | 0, W, _ => W
  | k+1, W, j =>
    let x := digit A D (k+1) W
    if j = k+1 then x else recover A D k ((W-x*D^(k+1))/A) j

theorem recover_correct (A D : Nat) (hA : 0 < A) (hcop : Nat.Coprime D A)
    (i : Nat → Nat) : ∀ k j, (∀ t ≤ k, i t < A) → j ≤ k →
      recover A D k (packed A D i k) j = i j := by
  intro k
  induction k with
  | zero =>
    intro j _ hj
    have : j=0 := by omega
    subst j
    rfl
  | succ k ih =>
    intro j hi hj
    have hd := digit_correct A D (k+1) (packed A D i k) (i (k+1)) hcop (hi _ (by omega))
    simp only [recover, packed, hd]
    split
    · rename_i e
      rw [e]
    · rename_i ne
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hA]
      exact ih j (fun t ht => hi t (by omega)) (by omega)

open scoped BigOperators

theorem packed_eq_sum (A D : Nat) (i : Nat → Nat) (k : Nat) :
    packed A D i k = ∑ j ∈ Finset.range (k+1), i j * A^(k-j) * D^j := by
  induction k with
  | zero => simp [packed]
  | succ k ih =>
    rw [packed, Finset.sum_range_succ, ih, Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k + 1 - j = k - j + 1 by omega, Nat.pow_succ]
    ring

theorem recover_sum_correct (A D : Nat) (hA : 0 < A) (hcop : Nat.Coprime D A)
    (i : Nat → Nat) (k j : Nat) (hi : ∀ t ≤ k, i t < A) (hj : j ≤ k) :
    recover A D k (∑ t ∈ Finset.range (k+1), i t * A^(k-t) * D^t) j = i j := by
  rw [← packed_eq_sum]
  exact recover_correct A D hA hcop i k j hi hj

theorem graph_radix_coprime (a : Nat) : Nat.Coprime (7^a-3^a) (3^a) := by
  apply (Nat.coprime_sub_self_left (Nat.pow_le_pow_left (by decide : 3 ≤ 7) a)).2
  exact ((by decide : Nat.Coprime 7 3).pow_left a).pow_right a

theorem graph_radix_recover (a j : Nat) (ha : 0 < a) (hj : j ≤ a)
    (i : Nat → Nat) (hi : ∀ t ≤ a, i t ≤ 2^a) :
    recover (3^a) (7^a-3^a) a
      (∑ t ∈ Finset.range (a+1), i t * (3^a)^(a-t) * (7^a-3^a)^t) j = i j := by
  apply recover_sum_correct _ _ (Nat.pow_pos (by decide)) (graph_radix_coprime a) i a j _ hj
  intro t ht
  exact (hi t ht).trans_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.ne_of_gt ha))

#print axioms graph_radix_recover
#print axioms packed_eq_sum
#print axioms recover_sum_correct
#print axioms digit_correct
#print axioms recover_correct
end CubicBentEuclideanDecode
