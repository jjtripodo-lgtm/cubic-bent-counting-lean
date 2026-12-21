module

public import GuardedCubicFalseTwins

@[expose] public section

open scoped BigOperators Classical
namespace GuardedCubic
variable {V : Type*} [Fintype V]

noncomputable def independentGradeCoeff (E : V → V → Prop) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter
    (fun S => Independent E (fun v => v ∈ S) ∧ S.card = k)).card

theorem independentGradeCoeff_le (E : V → V → Prop) (k : ℕ) :
    independentGradeCoeff E k ≤ 2 ^ Fintype.card V := by
  unfold independentGradeCoeff
  exact Finset.card_filter_le _ _ |>.trans_eq (by simp)

theorem independentWeight_grouped (E : V → V → Prop) (z : ℚ) :
    independentWeight (Finset.univ : Finset V) E z =
      ∑ k ∈ Finset.range (Fintype.card V+1), (independentGradeCoeff E k : ℚ) * z^k := by
  classical
  let S := (Finset.univ : Finset (Finset V)).filter (fun X => Independent E (fun v => v ∈ X))
  have hmap : ∀ X ∈ S, X.card ∈ Finset.range (Fintype.card V+1) := by
    intro X _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_univ X)
  unfold independentWeight
  rw [Finset.powerset_univ, ← Finset.sum_filter]
  change (∑ X ∈ S, z^X.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k _
  have he : {X ∈ S | X.card = k} = ((Finset.univ : Finset (Finset V)).filter
    (fun X => Independent E (fun v => v ∈ X) ∧ X.card = k)) := by
    ext X
    simp [S]
  rw [he]
  calc
    _ = ∑ X ∈ ((Finset.univ : Finset (Finset V)).filter
      (fun X => Independent E (fun v => v ∈ X) ∧ X.card = k)), z^k := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [(Finset.mem_filter.mp hX).2.2]
    _ = _ := by simp [independentGradeCoeff,nsmul_eq_mul]

theorem twin_packing_term (a k : ℕ) (hk : k ≤ a) :
    (3 : ℚ)^(a*a) * ((7/3 : ℚ)^a-1)^k =
      (((3^a)^(a-k) * (7^a-3^a)^k : ℕ) : ℚ) := by
  have hge : (3 : ℕ)^a ≤ 7^a := Nat.pow_le_pow_left (by decide) _
  push_cast [Nat.cast_sub hge]
  have hf : (7^a : ℚ)/3^a-1 = (7^a-3^a)/3^a := by field_simp
  rw [div_pow,hf,div_pow,pow_mul]
  have hh : ((3 : ℚ)^a)^a = ((3 : ℚ)^a)^(a-k)*((3 : ℚ)^a)^k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hh]
  field_simp

theorem twin_weight_hpack (E : V → V → Prop) (hirr : ∀ v, ¬ E v v) :
    let a := Fintype.card V
    (3 : ℚ)^(a*a) * independentWeight (Finset.univ : Finset (V × V)) (twinRelation E) (4/3 : ℚ) =
      ((∑ k ∈ Finset.range (a+1),
        independentGradeCoeff E k * (3^a)^(a-k) * (7^a-3^a)^k : ℕ) : ℚ) := by
  dsimp only
  rw [twin_weight_substitution E hirr, independentWeight_grouped, Finset.mul_sum]
  norm_num
  apply Finset.sum_congr rfl
  intro k hk
  have hterm := twin_packing_term (Fintype.card V) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Nat.cast_mul] at hterm
  calc
    _ = (independentGradeCoeff E k : ℚ) *
      (3^(Fintype.card V*Fintype.card V) * ((7/3 : ℚ)^Fintype.card V-1)^k) := by ring
    _ = _ := by rw [hterm]; push_cast; ring

#print axioms twin_weight_hpack
#print axioms independentGradeCoeff_le
end GuardedCubic
