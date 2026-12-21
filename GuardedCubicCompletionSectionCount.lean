module

public import GuardedCubicCompletionAmbient
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GuardedCubic.Completion
open GuardedCubic

theorem mixed_add_dir_clean {X : Type*} [AddCommGroup X] (f : X → Bit) (a b c z : X) :
    mixed f (a+b) c z = mixed f a c (z+b) + mixed f b c z := by
  unfold mixed
  simp only [← add_assoc]
  rw [show z+a+b = z+b+a by ac_rfl]
  have hz₁ := bit_add_self (f (z+b+c))
  have hz₂ := bit_add_self (f (z+b))
  calc
    _ = f (z+b+a+c) + f (z+b+a) + f (z+c) + f z := rfl
    _ = f (z+b+a+c) + f (z+b+a) + f (z+c) + f z +
      ((f (z+b+c) + f (z+b+c)) + (f (z+b) + f (z+b))) := by simp only [hz₁,hz₂,add_zero]
    _ = _ := by ring

theorem completion_bit_zero_or_one : ∀ z : Bit, z = 0 ∨ z = 1 := by decide

variable {X : Type*} [AddCommGroup X] [Module Bit X]

theorem bit_smul_self_add (x : X) : x + x = 0 := by
  rw [← two_smul ℕ x, ← Nat.cast_smul_eq_nsmul Bit]
  have h : ((2 : ℕ) : Bit) = 0 := ZMod.natCast_self 2
  rw [h,zero_smul]

def relaxedForm (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A) :
    A →ₗ[Bit] (A →ₗ[Bit] Bit) where
  toFun a := {
    toFun := fun b => mixed f a.val b.val 0
    map_add' b c := by
      change mixed f a.val (b.val+c.val) 0 = mixed f a.val b.val 0 + mixed f a.val c.val 0
      rw [mixed_swap f a.val (b.val+c.val), mixed_add_dir_clean, zero_add, hA b a c.val,
        mixed_swap f b.val a.val, mixed_swap f c.val a.val]
    map_smul' r b := by
      rcases completion_bit_zero_or_one r with rfl | rfl
      · simp [mixed_swap f a.val 0, mixed_zero_left]
      · simp }
  map_add' a b := by
    ext c
    change mixed f (a.val+b.val) c.val 0 = mixed f a.val c.val 0 + mixed f b.val c.val 0
    rw [mixed_add_dir_clean, zero_add, hA a c b.val]
  map_smul' r a := by
    ext c
    rcases completion_bit_zero_or_one r with rfl | rfl
    · simp [mixed_zero_left]
    · simp

theorem relaxedForm_diag (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (a : A) : relaxedForm f A hA a a = 0 :=
  mixed_same f a.val 0 (bit_smul_self_add a.val)

theorem relaxedForm_symm (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (a b : A) : relaxedForm f A hA a b = relaxedForm f A hA b a :=
  mixed_swap f a.val b.val 0

def AffineMatrix {I : Type*} (C : Matrix I I Bit) :=
  {M : Matrix I I Bit // ∀ i j, M i j + M j i = C i j}

abbrev Upper {I : Type*} [LE I] := {ij : I × I // ij.1 ≤ ij.2}

def fillMatrix {I : Type*} [LinearOrder I] (C : Matrix I I Bit) (a : Upper (I := I) → Bit) :
    Matrix I I Bit := fun i j =>
  if h : i ≤ j then a ⟨(i,j),h⟩ else a ⟨(j,i),(le_of_not_ge h)⟩ + C i j

theorem fillMatrix_pair {I : Type*} [LinearOrder I] (C : Matrix I I Bit)
    (hdiag : ∀ i, C i i = 0) (hsymm : ∀ i j, C i j = C j i)
    (a : Upper (I := I) → Bit) (i j : I) :
    fillMatrix C a i j + fillMatrix C a j i = C i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [fillMatrix, dite_eq_left h.le, fillMatrix, dite_eq_right (not_le_of_gt h),
      ← add_assoc, bit_add_self, zero_add, hsymm]
  · simp only [fillMatrix, le_refl, dite_true, bit_add_self, hdiag]
  · rw [fillMatrix, dite_eq_right (not_le_of_gt h), fillMatrix, dite_eq_left h.le]
    rw [add_right_comm, bit_add_self, zero_add]

def affineMatrixEquiv {I : Type*} [LinearOrder I] (C : Matrix I I Bit)
    (hdiag : ∀ i, C i i = 0) (hsymm : ∀ i j, C i j = C j i) :
    AffineMatrix C ≃ (Upper (I := I) → Bit) where
  toFun M q := M.val q.val.1 q.val.2
  invFun a := ⟨fillMatrix C a, fillMatrix_pair C hdiag hsymm a⟩
  left_inv M := by
    apply Subtype.ext
    funext i j
    change fillMatrix C (fun q => M.val q.val.1 q.val.2) i j = M.val i j
    by_cases h : i ≤ j
    · exact dite_eq_left h
    · rw [fillMatrix, dite_eq_right h]
      change M.val j i + C i j = M.val i j
      rw [← M.property i j, add_left_comm, bit_add_self, add_zero]
  right_inv a := by
    funext q
    exact dite_eq_left q.property

open LinearMap in
theorem section_iff_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (B : Module.Basis I Bit A) (L : A →ₗ[Bit] (A →ₗ[Bit] Bit)) :
    SymmetricSection (fun x : A => f x.val) L ↔
      ∀ i j, BilinForm.toMatrix B L i j + BilinForm.toMatrix B L j i =
        BilinForm.toMatrix B (relaxedForm f A hA) i j := by
  constructor
  · intro h i j
    simpa only [BilinForm.toMatrix_apply, relaxedForm, LinearMap.coe_mk, AddHom.coe_mk,
      mixed_restriction, Submodule.coe_zero, add_comm] using (h (B i) (B j) 0).symm
  · intro h
    have he : L + L.flip = relaxedForm f A hA := by
      apply (BilinForm.toMatrix B).injective
      ext i j
      simpa only [BilinForm.toMatrix_apply, LinearMap.add_apply, LinearMap.flip_apply] using h i j
    intro a b z
    rw [mixed_restriction, hA]
    have hh : L a b + L b a = relaxedForm f A hA a b :=
      congrArg (fun H : A →ₗ[Bit] (A →ₗ[Bit] Bit) => H a b) he
    exact hh.symm.trans (add_comm _ _)

open LinearMap in
noncomputable def sectionEquivMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (B : Module.Basis I Bit A) :
    {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} ≃
      AffineMatrix (BilinForm.toMatrix B (relaxedForm f A hA)) where
  toFun L := ⟨BilinForm.toMatrix B L.val, (section_iff_matrix f A hA B L.val).mp L.property⟩
  invFun M := ⟨(BilinForm.toMatrix B).symm M.val, (section_iff_matrix f A hA B _).mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact M.property)⟩
  left_inv L := Subtype.ext ((BilinForm.toMatrix B).symm_apply_apply _)
  right_inv M := Subtype.ext ((BilinForm.toMatrix B).apply_symm_apply _)

open LinearMap in
noncomputable def sectionEquivUpper {I : Type*} [Fintype I] [LinearOrder I]
    (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (B : Module.Basis I Bit A) :
    {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} ≃
      (Upper (I := I) → Bit) :=
  (sectionEquivMatrix f A hA B).trans
    (affineMatrixEquiv _ (fun i => by rw [BilinForm.toMatrix_apply]; exact relaxedForm_diag f A hA _)
      (fun i j => by rw [BilinForm.toMatrix_apply, BilinForm.toMatrix_apply]; exact relaxedForm_symm f A hA _ _))

theorem section_card_upper {I : Type*} [Fintype I] [LinearOrder I]
    (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (B : Module.Basis I Bit A) :
    Nat.card {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} =
      2 ^ Fintype.card (Upper (I := I)) := by
  rw [Nat.card_congr (sectionEquivUpper f A hA B), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card]

def upperFinEquiv (n : ℕ) :
    Upper (I := Fin n) ≃ (Σ j : Fin n, Fin (j.val+1)) where
  toFun p := ⟨p.val.2, ⟨p.val.1.val, Nat.lt_succ_of_le p.property⟩⟩
  invFun p := ⟨(⟨p.2.val, p.2.isLt.trans_le (Nat.succ_le_of_lt p.1.isLt)⟩, p.1),
    Nat.le_of_lt_succ p.2.isLt⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

open scoped BigOperators in
theorem sum_fin_succ_twice (n : ℕ) :
    (∑ i : Fin n, (i.val+1)) * 2 = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_mul]
      rw [ih]
      ring

open scoped BigOperators in
theorem card_upper_fin (n : ℕ) :
    Fintype.card (Upper (I := Fin n)) = n*(n+1)/2 := by
  rw [Fintype.card_congr (upperFinEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := sum_fin_succ_twice n
  rw [← h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem section_card_fin {n : ℕ}
    (f : X → Bit) (A : Submodule Bit X) (hA : RelaxedProjection f A)
    (B : Module.Basis (Fin n) Bit A) :
    Nat.card {L : A →ₗ[Bit] (A →ₗ[Bit] Bit) // SymmetricSection (fun x : A => f x.val) L} =
      2 ^ (n*(n+1)/2) := by
  rw [section_card_upper f A hA B, card_upper_fin]

#print axioms section_card_fin
#print axioms section_card_upper
#print axioms relaxedForm_diag
#print axioms affineMatrixEquiv
end GuardedCubic.Completion
