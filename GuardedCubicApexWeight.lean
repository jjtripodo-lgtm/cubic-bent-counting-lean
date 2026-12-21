module

public import GuardedCubicConeShadow
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open scoped BigOperators Classical

namespace GuardedCubic

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

noncomputable def isolateSet (T : Finset V) (A : V → V → Prop) : Finset V := by
  classical
  exact T.filter (fun v => ¬ ∃ w, A v w)

noncomputable def independentWeight (T : Finset V) (A : V → V → Prop) (z : R) : R := by
  classical
  exact ∑ S ∈ T.powerset, if Independent A (fun v => v ∈ S) then z^S.card else 0

/-- The two degrees of the apex coordinate are evaluated by an explicit split
into original finite subsets without and with the apex. -/
noncomputable def apexSplitWeight (T : Finset V) (A : V → V → Prop) (z : R) : R := by
  classical
  exact (∑ S ∈ T.powerset,
      if Independent (ApexAdj A) (SelectApex False (fun v => v ∈ S)) then z^S.card else 0) +
    (∑ S ∈ T.powerset,
      if Independent (ApexAdj A) (SelectApex True (fun v => v ∈ S)) then z * z^S.card else 0)

theorem powerset_power_sum (T : Finset V) (z : R) :
    (∑ S ∈ T.powerset, z^S.card) = (1+z)^T.card := by
  simpa [add_comm] using
    (Finset.prod_add (fun _ : V => z) (fun _ : V => (1 : R)) T).symm

omit [DecidableEq V] in
theorem filtering_apex_present_eq_isolate_powerset (T : Finset V) (A : V → V → Prop) :
    (T.powerset.filter fun S =>
      Independent (ApexAdj A) (SelectApex True (fun v => v ∈ S))) =
    (isolateSet T A).powerset := by
  classical
  ext S
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset,
    apex_present_independent_iff_isolates]
  constructor
  · intro h v hv
    exact Finset.mem_filter.mpr ⟨h.1 hv,h.2 v hv⟩
  · intro h
    exact ⟨fun _ hv => (Finset.mem_filter.mp (h hv)).1,
      fun _ hv => (Finset.mem_filter.mp (h hv)).2⟩

/-- Actual weighted correction for the apex case split, as a semiring identity. -/
theorem apex_weighted_isolate_correction (T : Finset V) (A : V → V → Prop) (z : R) :
    apexSplitWeight T A z = independentWeight T A z + z * (1+z)^(isolateSet T A).card := by
  classical
  unfold apexSplitWeight independentWeight
  simp only [apex_free_independent]
  congr 1
  rw [← Finset.sum_filter, filtering_apex_present_eq_isolate_powerset,
    ← Finset.mul_sum, powerset_power_sum]

#print axioms powerset_power_sum
#print axioms filtering_apex_present_eq_isolate_powerset
#print axioms apex_weighted_isolate_correction
end GuardedCubic
