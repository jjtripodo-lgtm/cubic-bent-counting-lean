module

public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
This module treats only the benign finite graph/monomial-support encoding
of the counting manuscript. The apex is none. It does not verify the
trilinear guarded-geometry theorem or any complexity assertion.
-/
namespace GuardedCubic

variable {V : Type*}

/-- The squarefree support of the auxiliary apex monomial. -/
def coneTriple [DecidableEq V] (i j : V) : Finset (Option V) :=
  {none, some i, some j}

/-- The family of cubic interaction monomials, apart from the guard monomials. -/
def ConeMonomial [DecidableEq V] (A : V → V → Prop) (t : Finset (Option V)) : Prop :=
  ∃ i j, A i j ∧ t = coneTriple i j

/-- The two-shadow of a monomial family. The pair is distinct. -/
def TwoShadow (F : Finset (Option V) → Prop) (u v : Option V) : Prop :=
  u ≠ v ∧ ∃ t, F t ∧ u ∈ t ∧ v ∈ t

/-- Graph obtained by adjoining the apex precisely to nonisolated vertices. -/
def ApexAdj (A : V → V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ u, A v u
  | some v, none => ∃ u, A v u
  | some u, some v => A u v

@[simp] theorem none_mem_coneTriple [DecidableEq V] (i j : V) :
    none ∈ coneTriple i j := by
  simp [coneTriple]

@[simp] theorem some_mem_coneTriple [DecidableEq V] (v i j : V) :
    some v ∈ coneTriple i j ↔ v = i ∨ v = j := by
  simp [coneTriple]

/-- Cone support enumerated from the graph has exactly the intended shadow. -/
theorem cone_shadow_iff [DecidableEq V] (A : V → V → Prop)
    (hs : ∀ {i j}, A i j → A j i) (hirr : ∀ i, ¬ A i i)
    (u v : Option V) :
    TwoShadow (ConeMonomial A) u v ↔ ApexAdj A u v := by
  constructor
  · intro h
    rcases h with ⟨hne, t, ⟨i,j,hedge,rfl⟩, hu, hv⟩
    cases u with
    | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v =>
            rcases (some_mem_coneTriple v i j).mp hv with h | h
            · exact ⟨j, by simpa only [h] using hedge⟩
            · exact ⟨i, by simpa only [h] using hs hedge⟩
    | some u =>
        cases v with
        | none =>
            rcases (some_mem_coneTriple u i j).mp hu with h | h
            · exact ⟨j, by simpa only [h] using hedge⟩
            · exact ⟨i, by simpa only [h] using hs hedge⟩
        | some v =>
            have hne' : u ≠ v := fun h => hne (congrArg some h)
            rcases (some_mem_coneTriple u i j).mp hu with ha | ha
            · rcases (some_mem_coneTriple v i j).mp hv with hb | hb
              · exact (hne' (ha.trans hb.symm)).elim
              · change A u v
                rw [ha,hb]
                exact hedge
            · rcases (some_mem_coneTriple v i j).mp hv with hb | hb
              · change A u v
                rw [ha,hb]
                exact hs hedge
              · exact (hne' (ha.trans hb.symm)).elim
  · intro h
    cases u with
    | none =>
        cases v with
        | none => exact h.elim
        | some v =>
            rcases h with ⟨j,hv⟩
            exact ⟨by simp, coneTriple v j, ⟨v,j,hv,rfl⟩,
              none_mem_coneTriple v j, (some_mem_coneTriple v v j).mpr (Or.inl rfl)⟩
    | some u =>
        cases v with
        | none =>
            rcases h with ⟨j,hu⟩
            exact ⟨by simp, coneTriple u j, ⟨u,j,hu,rfl⟩,
              (some_mem_coneTriple u u j).mpr (Or.inl rfl), none_mem_coneTriple u j⟩
        | some v =>
            change A u v at h
            have hn : (some u : Option V) ≠ some v := by
              intro he
              have he' : u = v := Option.some.inj he
              exact hirr u (by simpa only [← he'] using h)
            exact ⟨hn, coneTriple u v, ⟨u,v,h,rfl⟩,
              (some_mem_coneTriple u u v).mpr (Or.inl rfl),
              (some_mem_coneTriple v u v).mpr (Or.inr rfl)⟩

/-- Independence of selected vertices; no symmetry is built into the definition. -/
def Independent (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ ⦃u v⦄, S u → S v → u ≠ v → ¬ A u v

def SelectApex (p : Prop) (S : V → Prop) : Option V → Prop
  | none => p
  | some v => S v

theorem apex_free_independent (A : V → V → Prop) (S : V → Prop) :
    Independent (ApexAdj A) (SelectApex False S) ↔ Independent A S := by
  constructor
  · intro h u v hu hv hne
    exact h (u := some u) (v := some v) hu hv (fun e => hne (Option.some.inj e))
  · intro h u v hu hv hne
    cases u with
    | none => exact hu.elim
    | some u =>
        cases v with
        | none => exact hv.elim
        | some v => exact h hu hv (fun e => hne (congrArg some e))

/-- With the apex selected, precisely the original isolates may be selected. -/
theorem apex_present_independent_iff_isolates (A : V → V → Prop) (S : V → Prop) :
    Independent (ApexAdj A) (SelectApex True S) ↔
      ∀ v, S v → ¬ ∃ w, A v w := by
  constructor
  · intro h v hv
    exact h (u := some v) (v := none) hv True.intro (by simp)
  · intro h u v hu hv hne
    cases u with
    | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v => exact h v hv
    | some u =>
        cases v with
        | none => exact h u hu
        | some v => exact fun huv => h u hu ⟨v,huv⟩

#print axioms cone_shadow_iff
#print axioms apex_free_independent
#print axioms apex_present_independent_iff_isolates
end GuardedCubic
