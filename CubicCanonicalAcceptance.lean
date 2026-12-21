module

public import CubicReducedWitnessExistence

@[expose] public section

namespace CubicANFWitness

abbrev AcceptedCertificate {n : ℕ} (p : List (Term n)) (k : ℕ) :=
  {c : (Fin k → V n) × (Fin k → Fin n) //
    (verifyReduced c.1 c.2 && verify p c.1) = true}

abbrev AcceptedSpace {n : ℕ} (p : List (Term n)) (k : ℕ) :=
  {W : Submodule Bit (V n) // Module.finrank Bit W = k ∧
    ∀ u ∈ W, ∀ v ∈ W, ∀ x, d₂ (evalANF p) u v x = 0}

noncomputable def acceptedRowsToCertificate {n k : ℕ} (p : List (Term n)) :
    {M : ReducedRows n k // verify p M.row = true} → AcceptedCertificate p k :=
  fun M => ⟨(M.val.row,M.val.pivot), by
    rw [Bool.and_eq_true]
    exact ⟨(verifyReduced_spec _ _).mpr ⟨M.val,rfl,rfl⟩, M.property⟩⟩

noncomputable def acceptedRowsToSpace {n k : ℕ} (p : List (Term n)) :
    {M : ReducedRows n k // verify p M.row = true} → AcceptedSpace p k :=
  fun M => ⟨M.val.space, M.val.dimension, (verify_spec _ _).mp M.property⟩

noncomputable def acceptedCertificatesEquiv {n : ℕ} (p : List (Term n)) (k : ℕ) :
    AcceptedCertificate p k ≃ AcceptedSpace p k := by
  let T := Equiv.ofBijective (acceptedRowsToCertificate p (k := k)) ⟨by
    intro M N h
    have he := congrArg Subtype.val h
    have hr : M.val.row = N.val.row := congrArg Prod.fst he
    apply Subtype.ext
    apply M.val.eq_of_space_eq
    exact congrArg (fun r => Submodule.span Bit (Set.range r)) hr
    , by
    rintro ⟨⟨rows,pivot⟩,hc⟩
    rw [Bool.and_eq_true] at hc
    have h := hc
    obtain ⟨M,rfl,rfl⟩ := (verifyReduced_spec _ _).mp h.1
    exact ⟨⟨M,h.2⟩,rfl⟩⟩
  let U := Equiv.ofBijective (acceptedRowsToSpace p (k := k)) ⟨by
    intro M N h
    apply Subtype.ext
    exact M.val.eq_of_space_eq N.val (congrArg Subtype.val h)
    , by
    rintro ⟨W,hW,hval⟩
    obtain ⟨M,hM⟩ := exists_reducedRows_finrank n W
    subst k
    have hv : verify p M.row = true :=
      (verify_spec _ _).mpr (by change ∀ u ∈ M.space, ∀ v ∈ M.space, ∀ x, _; rw [hM]; exact hval)
    exact ⟨⟨M,hv⟩,Subtype.ext hM⟩⟩
  exact T.symm.trans U

#print axioms acceptedCertificatesEquiv
end CubicANFWitness
