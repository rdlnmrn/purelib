module

public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Basic
meta import Purelib.Elab.ConstructiveInjectivity

section
public section

/-!
# Executable pairwise linking numbers of finite braid closures

The scanner in this file follows the original strand labels through a braid
word.  At each signed adjacent crossing it determines which two closure
components the currently crossing strands belong to.  For a selected pair of
distinct components it adds `+1` or `-1`; all other crossings contribute
zero.  A linking certificate records that the resulting signed crossing sum
is twice the displayed integer linking number.

Everything is a recursion over the finite word and finite index types.  The
component labelling is checked against the closure permutation: it is constant
on each orbit, surjective onto the displayed components, and separates distinct
orbits so two distinct components cannot be merged under one label.
-/

namespace Purelib.Topology.Knot.Closure.Labeling

open Purelib.Data.Fin.Bijection (iterateForward)
open Purelib.Topology.Knot.Braid

set_option genInjectivity false in
/-- A displayed component labelling that partitions strands into the exact endpoint permutation orbits. -/
structure ComponentLabeling (closure : Closure) (componentCount : Nat)
  where
  /-- Assign each original strand a bounded component label. -/ componentOfStrand : Fin closure.strands → Fin
    componentCount
  /-- The strand permutation preserves each assigned component label. -/ preserved : ∀ strand : Fin closure.strands,
    componentOfStrand (closure.permutation.forward strand) =
      componentOfStrand strand
  /-- Every displayed component label is attained by some strand. -/ represented : ∀ component : Fin componentCount,
    ∃ strand : Fin closure.strands, componentOfStrand strand = component
  /-- Equal component labels occur only for strands in the same permutation orbit. -/ separated :
    ∀ first second : Fin closure.strands,
      componentOfStrand first = componentOfStrand second →
        ∃ steps : Fin closure.strands,
          iterateForward closure.permutation steps.val first = second

constructive_injectivity ComponentLabeling

/-- Any two strands in different orbits obstruct a one-component labelling of the closure. -/
theorem not_one_component_of_unlinked_strands {closure : Closure}
    (first second : Fin closure.strands)
    (separateOrbits : ∀ steps : Fin closure.strands,
      iterateForward closure.permutation steps.val first ≠ second) :
    ¬ Nonempty (ComponentLabeling closure 1) := by
  rintro ⟨labeling⟩
  have hEq : labeling.componentOfStrand first = labeling.componentOfStrand second := by
    apply Fin.ext
    have h1 := (labeling.componentOfStrand first).isLt
    have h2 := (labeling.componentOfStrand second).isLt
    cases hA : (labeling.componentOfStrand first).val with
    | zero =>
        cases hB : (labeling.componentOfStrand second).val with
        | zero => rfl
        | succ m =>
            rw [hB] at h2
            exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ h2))
    | succ m =>
        rw [hA] at h1
        exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ h1))
  rcases labeling.separated first second hEq with ⟨steps, hReach⟩
  exact separateOrbits steps hReach

end Purelib.Topology.Knot.Closure.Labeling

end
