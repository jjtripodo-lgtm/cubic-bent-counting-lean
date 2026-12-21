module

public import GuardedCubicApexWeight
public import Mathlib.Data.Finset.Option

@[expose] public section
open scoped BigOperators Classical

namespace GuardedCubic
variable {V R : Type*}

def omitApex : Finset V ↪ Finset (Option V) :=
  (Finset.mapEmbedding Function.Embedding.some).toEmbedding

def includeApex : Finset V ↪ Finset (Option V) :=
  Finset.insertNone.toEmbedding

private theorem omitApex_eq (S : Finset V) :
    omitApex S = S.map Function.Embedding.some := rfl

private theorem includeApex_eq (S : Finset V) :
    includeApex S = S.insertNone := rfl

private theorem option_mem_omitApex (S : Finset V) :
    (fun v => v ∈ omitApex S) = SelectApex False (fun v => v ∈ S) := by
  funext v
  apply propext
  cases v <;> simp [omitApex_eq, SelectApex, Finset.mem_map, Function.Embedding.some_apply]

private theorem option_mem_includeApex (S : Finset V) :
    (fun v => v ∈ includeApex S) = SelectApex True (fun v => v ∈ S) := by
  funext v
  apply propext
  cases v <;> simp [includeApex_eq, SelectApex]

/-- Literal subsets of the option-extended vertex set split according to
whether they contain the added vertex. No counting assumption is supplied. -/
theorem optionPowerset_partition (T : Finset V) :
    (T.insertNone).powerset = T.powerset.map omitApex ∪ T.powerset.map includeApex := by
  classical
  ext U
  simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_map,
    omitApex_eq, includeApex_eq]
  constructor
  · intro h
    have hsub : U.eraseNone ⊆ T := by
      intro v hv
      exact Finset.some_mem_insertNone.mp (h (Finset.mem_eraseNone.mp hv))
    by_cases hn : none ∈ U
    · exact Or.inr ⟨U.eraseNone, hsub,
        (Finset.insertNone_eraseNone U).trans (Finset.insert_eq_of_mem hn)⟩
    · exact Or.inl ⟨U.eraseNone, hsub,
        (Finset.map_some_eraseNone U).trans (Finset.erase_eq_of_notMem hn)⟩
  · rintro (⟨S,hS,rfl⟩ | ⟨S,hS,rfl⟩)
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.some_mem_insertNone.mpr (hS hx)
    · exact Finset.insertNone.monotone hS

private theorem optionPowerset_disjoint (T : Finset V) :
    Disjoint (T.powerset.map omitApex) (T.powerset.map includeApex) := by
  classical
  apply Finset.disjoint_left.mpr
  intro U hu hv
  obtain ⟨S,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨Z,_,he⟩ := Finset.mem_map.mp hv
  have hnone : (none : Option V) ∈ includeApex Z :=
    Finset.none_mem_insertNone
  rw [he, omitApex_eq] at hnone
  simp [Finset.mem_map, Function.Embedding.some_apply] at hnone

/-- This is the literal powerset sum on the actual Option vertex set, not
the two-branch definition used as a staging interface. -/
noncomputable def literalApexWeight [CommSemiring R]
    (T : Finset V) (A : V → V → Prop) (z : R) : R :=
  ∑ U ∈ (T.insertNone).powerset,
    if Independent (ApexAdj A) (fun v => v ∈ U) then z^U.card else 0

theorem literalApexWeight_eq_apexSplitWeight [CommSemiring R]
    (T : Finset V) (A : V → V → Prop) (z : R) :
    literalApexWeight T A z = apexSplitWeight T A z := by
  classical
  unfold literalApexWeight apexSplitWeight
  rw [optionPowerset_partition, Finset.sum_union (optionPowerset_disjoint T),
    Finset.sum_map, Finset.sum_map]
  simp only [option_mem_omitApex, option_mem_includeApex]
  simp only [omitApex_eq, Finset.card_map, includeApex_eq, Finset.card_insertNone, pow_succ,
    mul_comm z]

theorem literalApexWeight_isolate_correction [CommSemiring R]
    (T : Finset V) (A : V → V → Prop) (z : R) :
    literalApexWeight T A z = independentWeight T A z + z * (1+z)^(isolateSet T A).card := by
  rw [literalApexWeight_eq_apexSplitWeight, apex_weighted_isolate_correction]

#print axioms optionPowerset_partition
#print axioms literalApexWeight_eq_apexSplitWeight
#print axioms literalApexWeight_isolate_correction
end GuardedCubic
