module

public import CubicWireWitness

@[expose] public section
namespace CubicFixedWitness
open CubicANFWitness
def paddedVerify {n : Nat} (p : List (Term n)) (k B : Nat) (w : List Bool) : Bool :=
  decide (w.length = B) && (wireVerify p k (w.take (wireWidth n k)) &&
    decide (w.drop (wireWidth n k) = List.replicate (B - wireWidth n k) false))

def equiv {n : Nat} (p : List (Term n)) (k B : Nat)
    (hB : wireWidth n k ≤ B) :
    {l : List Bool // paddedVerify p k B l = true} ≃
    {l : List Bool // wireVerify p k l = true} where
  toFun w := ⟨w.val.take (wireWidth n k), by
    have h := w.property
    simp only [paddedVerify, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.1⟩
  invFun w := ⟨w.val ++ List.replicate (B - wireWidth n k) false, by
    have hw : w.val.length = wireWidth n k := by
      have h := w.property
      unfold wireVerify at h
      split at h <;> simp_all
    simp [paddedVerify, ← hw, List.length_append, Nat.add_sub_of_le (hw ▸ hB), w.property]⟩
  left_inv w := by
    apply Subtype.ext
    have h := w.property
    simp only [paddedVerify, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd := h.2.2
    change w.val.take (wireWidth n k) ++ _ = w.val
    rw [← hd, List.take_append_drop]
  right_inv w := by
    apply Subtype.ext
    have hw : w.val.length = wireWidth n k := by
      have h := w.property
      unfold wireVerify at h
      split at h <;> simp_all
    change (w.val ++ _).take (wireWidth n k) = w.val
    simp [← hw]
noncomputable def fixedLengthAcceptedEquiv {n : Nat} (p : List (Term n)) (k B : Nat)
    (hB : wireWidth n k ≤ B) :
    {l : List Bool // paddedVerify p k B l = true} ≃ AcceptedSpace p k :=
  (equiv p k B hB).trans (acceptedWiresEquiv p k)
noncomputable def inputLengthAcceptedEquiv {n : Nat} (p : List (Term n)) (k L : Nat)
    (hn : n ≤ L) (hk : k ≤ n) :
    {l : List Bool // paddedVerify p k (2*L^2) l = true} ≃ AcceptedSpace p k := by
  apply fixedLengthAcceptedEquiv
  exact (wire_width_bound hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
end CubicFixedWitness
#print axioms CubicFixedWitness.fixedLengthAcceptedEquiv
#print axioms CubicFixedWitness.equiv
#print axioms CubicFixedWitness.inputLengthAcceptedEquiv
