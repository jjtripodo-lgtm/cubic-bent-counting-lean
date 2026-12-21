module

public import CubicWireWitness
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CubicSerialWire
open CubicANFWitness

/-- An addressed read implemented by passing one cell at a time. The
address itself is a unary cursor; the second component counts source reads. -/
def serialRead : List Unit → List Bool → Option Bool × Nat
  | _, [] => (none,0)
  | [], b :: _ => (some b,1)
  | _ :: is, _ :: bs =>
    let r := serialRead is bs
    (r.1,r.2+1)

theorem serialRead_correct (is : List Unit) (bs : List Bool) :
    (serialRead is bs).1 = bs[is.length]? ∧
      (serialRead is bs).2 = min (is.length + 1) bs.length := by
  induction is generalizing bs with
  | nil => cases bs <;> simp [serialRead]
  | cons i is ih =>
    cases bs with
    | nil => simp [serialRead]
    | cons b bs =>
      rcases ih bs with ⟨ha,hb⟩
      constructor
      · simpa [serialRead] using ha
      · simp only [serialRead,List.length_cons,hb]
        omega

/-- Initialize the cursor by writing one unit per address unit. -/
def readBit (bs : List Bool) (i : Nat) : Option Bool × Nat :=
  let r := serialRead (List.replicate i ()) bs
  (r.1, i + r.2)

theorem readBit_value (bs : List Bool) (i : Nat) :
    (readBit bs i).1 = bs[i]? := by
  simpa [readBit] using (serialRead_correct (List.replicate i ()) bs).1

theorem readBit_cost (bs : List Bool) (i : Nat) :
    (readBit bs i).2 = i + min (i+1) bs.length := by
  simpa [readBit] using congrArg (fun x : Nat => i+x)
    (serialRead_correct (List.replicate i ()) bs).2

def wireVerifySerial {n : Nat} (p : List (Term n)) (k : Nat) (bits : List Bool) : Bool :=
  if _h : bits.length = wireWidth n k then
    wireTest p k fun i => ((readBit bits i.val).1).getD false
  else false

theorem wireVerifySerial_exact {n : Nat} (p : List (Term n)) (k : Nat)
    (bits : List Bool) : wireVerifySerial p k bits = wireVerify p k bits := by
  unfold wireVerifySerial wireVerify
  split
  · rename_i h
    congr 1
    funext i
    have hi : i.val < bits.length := by rw [h]; exact i.isLt
    simp [readBit_value, List.getElem?_eq_getElem hi, List.get_eq_getElem]
  · rfl

/-- Actual charge for a fixed list of bounded address requests. An address
is taken as an input to this stage; computations choosing addresses are not charged here. -/
def batchCharge {width : Nat} (bits : List Bool) (requests : List (Fin width)) : Nat :=
  (requests.map fun i => (readBit bits i.val).2).sum

theorem batchCharge_bound {width : Nat} (bits : List Bool) (requests : List (Fin width))
    (hw : bits.length = width) : batchCharge bits requests ≤ 2 * width * requests.length := by
  induction requests with
  | nil => simp [batchCharge]
  | cons i requests ih =>
    have hcost : (readBit bits i.val).2 ≤ 2 * width := by
      rw [readBit_cost, hw]
      have hi := i.isLt
      omega
    change (readBit bits i.val).2 + batchCharge bits requests ≤
      2 * width * (requests.length + 1)
    rw [Nat.mul_succ]
    omega

end CubicSerialWire
#print axioms CubicSerialWire.serialRead_correct
#print axioms CubicSerialWire.wireVerifySerial_exact
#print axioms CubicSerialWire.batchCharge_bound
