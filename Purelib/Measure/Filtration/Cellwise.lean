module
import Purelib.Measure.Distribution.Basic
import Purelib.Measure.Distribution.Partition.Positive
public import Purelib.Measure.Distribution.Partition.Refinement.Cellwise
public import Purelib.Measure.Filtration.Basic
import Purelib.Measure.Distribution.Partition.Refinement

section
public section

/-!
# Cellwise compatibility of finite filtrations

Every finite filtration built from positive partition refinements lifts
coarse-cellwise observables at every refinement step.
-/

namespace Purelib.Measure

namespace Filtration

/-- Require every retained refinement step of the finite filtration to lift coarse-cellwise observables.

The recursive certificate covers the exact original chain and imposes no extra condition on its initial partition. -/
@[expose]
def CellwiseCompatible {α : Type} {distribution : Distribution α} :
    {finest : PositiveEventPartition distribution} →
      Filtration distribution finest → Prop
  | _, .base _ => True
  | _, .extend earlier fine refinement =>
      earlier.CellwiseCompatible ∧ refinement.LiftsCellwiseObservables

/-- Every finite filtration is cellwise compatible. -/
theorem cellwiseCompatible {α : Type} {distribution : Distribution α} :
    {finest : PositiveEventPartition distribution} →
      (filtration : Filtration distribution finest) →
      filtration.CellwiseCompatible
  | _, .base _ => trivial
  | _, .extend earlier _ refinement =>
      ⟨earlier.cellwiseCompatible, refinement.liftsCellwiseObservables⟩

end Filtration

end Purelib.Measure

end
