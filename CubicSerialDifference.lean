module

public import CubicSerialWire
public import CubicVerifierSchedule

@[expose] public section

namespace CubicSerialDifference
open CubicANFWitness CubicSerialWire

def serialRow {n k : Nat} (bits : List Bool) (i : Fin k) (j : Fin n) : Bit × Nat :=
  let r := readBit bits (rowIndex i j).val
  (bitOfBool (r.1.getD false), r.2)

def factorAt {n k : Nat} (bits : List Bool) (i j : Fin k) (x : V n)
    (u v : Bool) : Option (Fin n) → Bit × Nat
  | none => (1,0)
  | some z =>
    let a := if u then serialRow bits i z else (0,0)
    let b := if v then serialRow bits j z else (0,0)
    (x z + a.1 + b.1, a.2 + b.2)

def evalSerial {n k : Nat} (bits : List Bool) (i j : Fin k) (x : V n)
    (u v : Bool) : List (Term n) → Bit × Nat
  | [] => (0,0)
  | t :: ts =>
    let a := factorAt bits i j x u v t.1
    let b := factorAt bits i j x u v t.2.1
    let c := factorAt bits i j x u v t.2.2
    let tail := evalSerial bits i j x u v ts
    (a.1*b.1*c.1+tail.1, a.2+b.2+c.2+tail.2)

theorem evalSerial_value {n k : Nat} (bits : List Bool) (i j : Fin k) (x : V n)
    (u v : Bool) (p : List (Term n)) :
    (evalSerial bits i j x u v p).1 =
      evalANF p (fun z => x z +
        (if u then (serialRow bits i z).1 else 0) +
        (if v then (serialRow bits j z).1 else 0)) := by
  have fac (q : Option (Fin n)) :
      (factorAt bits i j x u v q).1 =
        factor q (fun z => x z + (if u then (serialRow bits i z).1 else 0) +
          (if v then (serialRow bits j z).1 else 0)) := by
    cases q <;> cases u <;> cases v <;> rfl
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalSerial, fac, ih]
    rfl

theorem evalSerial_cost {n k : Nat} (bits : List Bool) (i j : Fin k) (x : V n)
    (u v : Bool) (p : List (Term n)) (hw : bits.length = wireWidth n k) :
    (evalSerial bits i j x u v p).2 ≤ p.length * (12 * wireWidth n k) := by
  have row (a : Fin k) (z : Fin n) :
      (serialRow bits a z).2 ≤ 2 * wireWidth n k := by
    simp only [serialRow, readBit_cost, hw]
    have hi := (rowIndex a z).isLt
    omega
  have fac (q : Option (Fin n)) :
      (factorAt bits i j x u v q).2 ≤ 4 * wireWidth n k := by
    cases q with
    | none => simp [factorAt]
    | some z =>
      have hi := row i z
      have hj := row j z
      cases u <;> cases v <;> simp only [factorAt, Bool.false_eq_true,
        ite_false, ite_true, zero_add, add_zero] <;> omega
  induction p with
  | nil => simp [evalSerial]
  | cons t ts ih =>
    have a := fac t.1
    have b := fac t.2.1
    have c := fac t.2.2
    change (factorAt bits i j x u v t.1).2 + (factorAt bits i j x u v t.2.1).2 +
      (factorAt bits i j x u v t.2.2).2 + (evalSerial bits i j x u v ts).2 ≤
      (ts.length + 1) * (12 * wireWidth n k)
    rw [Nat.succ_mul]
    omega

/-- The four real ANF evaluations used in one geometric test. -/
def testDifference {n k : Nat} (bits : List Bool) (i j : Fin k)
    (x : V n) (p : List (Term n)) : Bool × Nat :=
  let a := evalSerial bits i j x true true p
  let b := evalSerial bits i j x true false p
  let c := evalSerial bits i j x false true p
  let d := evalSerial bits i j x false false p
  (decide (a.1-b.1-c.1+d.1=0), a.2+b.2+c.2+d.2)

theorem testDifference_value {n k : Nat} (bits : List Bool) (i j : Fin k)
    (x : V n) (p : List (Term n)) :
    (testDifference bits i j x p).1 =
      decide (d₂ (evalANF p) (fun z => (serialRow bits i z).1)
        (fun z => (serialRow bits j z).1) x = 0) := by
  simp only [testDifference,evalSerial_value,d₂]
  simp
  rfl

theorem testDifference_cost {n k : Nat} (bits : List Bool) (i j : Fin k)
    (x : V n) (p : List (Term n)) (hw : bits.length = wireWidth n k) :
    (testDifference bits i j x p).2 ≤ 4 * (p.length * (12 * wireWidth n k)) := by
  have a := evalSerial_cost bits i j x true true p hw
  have b := evalSerial_cost bits i j x true false p hw
  have c := evalSerial_cost bits i j x false true p hw
  have d := evalSerial_cost bits i j x false false p hw
  simp only [testDifference]
  omega

/-- Entire geometric basis-test pass, charging the actual cursor writes
and source reads. Parser and reduced-form checking have their own costs. -/
def scanGeometry {n : Nat} (k : Nat) (bits : List Bool) (p : List (Term n)) :
    Bool × Nat :=
  let runs := (CubicWireCharged.testSchedule n k).map fun (i,j,x) =>
    testDifference bits i j x p
  (runs.all Prod.fst, (runs.map Prod.snd).sum)

theorem scanGeometry_value {n : Nat} (k : Nat) (bits : List Bool) (p : List (Term n)) :
    (scanGeometry k bits p).1 = verify p (fun i z => (serialRow (n:=n) (k:=k) bits i z).1) := by
  rw [← CubicWireCharged.runSchedule_exact]
  simp only [scanGeometry, List.all_map, CubicWireCharged.runSchedule,
    Function.comp_def, testDifference_value]

private theorem sumMap_le {α : Type*} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ a, f a ≤ b) : (l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a
    change f a + (l.map f).sum ≤ (l.length+1)*b
    rw [Nat.succ_mul]
    omega

theorem scanGeometry_cost {n : Nat} (k : Nat) (bits : List Bool) (p : List (Term n))
    (hw : bits.length = wireWidth n k) :
    (scanGeometry k bits p).2 ≤ ((k*k*(n+1))*4)*(p.length*(12*wireWidth n k)) := by
  simp only [scanGeometry,List.map_map,Function.comp_def]
  have hh := sumMap_le (CubicWireCharged.testSchedule n k)
    (fun a => (testDifference bits a.1 a.2.1 a.2.2 p).2)
    (4*(p.length*(12*wireWidth n k)))
    (fun a => testDifference_cost bits a.1 a.2.1 a.2.2 p hw)
  rw [CubicWireCharged.testSchedule_length, ← Nat.mul_assoc] at hh
  exact hh

theorem serialRow_eq {n k : Nat} (bits : List Bool) (i : Fin k)
    (z : Fin n) (h : bits.length = wireWidth n k) :
    (serialRow bits i z).1 =
      readRows (fun t => bits.get (Fin.cast h.symm t)) i z := by
  unfold serialRow readRows
  have hz : (rowIndex i z).val < bits.length := by rw [h]; exact (rowIndex i z).isLt
  simp [readBit_value,List.getElem?_eq_getElem hz,List.get_eq_getElem]

/-- End-to-end exact Boolean decision with a serial geometric pass, checked
against the original explicit-wire verifier. This does not certify the runtime
of address generation, pivot reduction, or an operating-system/compiler model. -/
def wireVerifyGeometrySerial {n : Nat} (p : List (Term n)) (k : Nat)
    (bits : List Bool) : Bool :=
  if h : bits.length = wireWidth n k then
    let b := fun t : Fin (wireWidth n k) => bits.get (Fin.cast h.symm t)
    if hp : ∀ i, (findPivot b i).isSome then
      let c := (readRows b, fun i => (findPivot b i).get (hp i))
      (List.finRange (wireWidth n k)).all (fun t => b t == wireTable c t) &&
        (verifyReduced c.1 c.2 && (scanGeometry k bits p).1)
    else false
  else false

theorem wireVerifyGeometrySerial_exact {n : Nat} (p : List (Term n)) (k : Nat)
    (bits : List Bool) : wireVerifyGeometrySerial p k bits = wireVerify p k bits := by
  unfold wireVerifyGeometrySerial wireVerify
  split
  · rename_i h
    unfold wireTest
    rw [scanGeometry_value]
    have hh : (fun (i : Fin k) (z : Fin n) => (serialRow bits i z).1) =
        readRows (fun t => bits.get (Fin.cast h.symm t)) := by
      funext i z
      exact serialRow_eq bits i z h
    rw [hh]
  · rfl

end CubicSerialDifference
#print axioms CubicSerialDifference.evalSerial_value
#print axioms CubicSerialDifference.evalSerial_cost

#print axioms CubicSerialDifference.scanGeometry_value
#print axioms CubicSerialDifference.scanGeometry_cost

#print axioms CubicSerialDifference.wireVerifyGeometrySerial_exact
