module

public import Purelib.Data.List.Membership

/-! Finite basis exchanges, indexed by the nonbasic label entering a vertex. -/

public section

namespace Purelib.GameTheory.Bimatrix

variable {v s : Nat}

set_option genInjectivity false in
/-- A vertex and an entering label outside its current basic labels. -/
structure Port (keys : Fin v → List (Fin s)) where
  /-- Original finite vertex position. -/
  index : Fin v
  /-- Label entering this basis. -/
  label : Fin s
  /-- The entering variable is nonbasic here. -/
  outside : label ∉ keys index

/-- The position and entering label determine a port. -/
theorem Port.eq_of_coords {keys : Fin v → List (Fin s)} {x y : Port keys}
    (atVertex : x.index = y.index) (atLabel : x.label = y.label) : x = y := by
  cases x with | mk _ _ _ => cases y with | mk _ _ _ => cases atVertex; cases atLabel; rfl

set_option genInjectivity false in
/-- Bidirectional simplex pivots on finite vertices with common variable labels. -/
structure LabelPivot (v s : Nat) where
  /-- Basic labels at each vertex. -/
  keys : Fin v → List (Fin s)
  /-- Exchange at a port, returning the new vertex and the label that can reenter to undo it. -/
  flip : Port keys → Port keys
  /-- Reentering the outgoing label restores the original port. -/
  reverse : ∀ a, flip (flip a) = a
  /-- The outgoing label belonged to the original basis. -/
  leaves : ∀ a, (flip a).label ∈ keys a.index
  /-- The new basis replaces the outgoing label by the entering label. -/
  members : ∀ a j, j ∈ keys (flip a).index ↔ j = a.label ∨ (j ∈ keys a.index ∧ j ≠ (flip a).label)

attribute [local instance 1100] instBEqOfDecidableEq instLawfulBEq

/-- Contribution of a basis to the multiplicity of a label in a pair of bases. -/
@[expose] def LabelPivot.count (G : LabelPivot v s) (i : Fin v) (j : Fin s) : Nat :=
  letI := Purelib.Data.List.Membership.decidableMem j (G.keys i)
  if j ∈ G.keys i then 1 else 0

/-- Contribution of one displayed label to a coordinate's multiplicity. -/
@[expose] def labelCount (a j : Fin s) : Nat := if j = a then 1 else 0

/-- An exchange conserves the multiplicity of each variable in the basis together with the entering label. -/
theorem LabelPivot.balance (G : LabelPivot v s) (a : Port G.keys) (j : Fin s) :
    G.count (G.flip a).index j + labelCount (G.flip a).label j = G.count a.index j + labelCount a.label j := by
  have out := (G.flip a).outside
  have distinct : a.label ≠ (G.flip a).label := fun eq => a.outside (eq.symm ▸ G.leaves a)
  unfold count labelCount
  by_cases entering : j = a.label
  · subst j
    rw [ite_eq_left ((G.members a _).mpr (.inl rfl)), ite_eq_right distinct, ite_eq_right a.outside, ite_eq_left rfl]
  · by_cases leaving : j = (G.flip a).label
    · subst j
      rw [ite_eq_right out, ite_eq_left rfl, ite_eq_left (G.leaves a), ite_eq_right entering]
    · rw [ite_eq_right leaving, ite_eq_right entering]
      by_cases old : j ∈ G.keys a.index
      · rw [ite_eq_left ((G.members a _).mpr (.inr ⟨old, leaving⟩)), ite_eq_left old]
      · have absent : j ∉ G.keys (G.flip a).index := fun h =>
          ((G.members a _).mp h).elim entering (fun pair => old pair.1)
        rw [ite_eq_right absent, ite_eq_right old]

/-- A pivot changes the vertex because its formerly nonbasic entering label is now basic. -/
theorem LabelPivot.changes (G : LabelPivot v s) (a : Port G.keys) : (G.flip a).index ≠ a.index := by
  intro eq
  exact a.outside (eq ▸ (G.members a a.label).mpr (.inl rfl))

end Purelib.GameTheory.Bimatrix
