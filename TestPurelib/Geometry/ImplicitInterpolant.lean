module

import Purelib.Data.Fin
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
import Purelib.Polynomial.Multivariate.Sparse

namespace TestPurelib.Geometry.ImplicitInterpolant

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Surfaces.Implicit (FaceValueRange SecantRanges SectionVolume)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The two independently sampled graphs use the same spatial box. -/
private def region : Box :=
  ⟨fun axis => if axis = 2 then ⟨-1, 2, by decide +kernel⟩ else ⟨0, 1, by decide +kernel⟩⟩

/-- The test box is nondegenerate in all three spatial coordinates. -/
private theorem proper : region.Proper := by
  unfold Box.Proper
  decide +kernel

/-- The exact polynomial is z minus the square of x. -/
private def equation : Sparse Rational 3 :=
  (Sparse.atom 2).add (((Sparse.atom 0 : Sparse Rational 3).pow 2).neg)

/-- Follow the same physical z line across an actual coarse tetrahedron seam. -/
private def location (height : Rational) (axis : Fin 3) : Rational :=
  if axis = 0 then 1 / 4 else if axis = 1 then 2 / 5 else height

/-- The two sampled zeros have the predicted one-eighth displacement. -/
private def compareRoots : Bool := by
  let finer := Box.Partition.bisect [0] region
  let coarser := Box.Partition.bisect [] region
  let fine := SectionVolume.inspect equation finer
  let coarse := SectionVolume.inspect equation coarser
  let start := location (1 / 8)
  let finish := location (1 / 4)
  have startIn : region.Contains start := by
    unfold Box.Contains
    decide +kernel
  have finishIn : region.Contains finish := by
    unfold Box.Contains
    decide +kernel
  let clock : Interval := ⟨0, 1, by decide +kernel⟩
  have within : 0 ≤ clock.lower ∧ clock.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
  let split := coarser.splitSegment proper start finish startIn finishIn clock (by decide +kernel) within
  let first := Box.segmentPoint start finish clock.lower
  let last := Box.segmentPoint start finish clock.upper
  let fineStart := Tetrahedra.locate finer proper first (by unfold Box.Contains; decide +kernel)
  let coarseStart := Tetrahedra.locate coarser proper first (by unfold Box.Contains; decide +kernel)
  let coarseFinish := Tetrahedra.locate coarser proper last (by unfold Box.Contains; decide +kernel)
  let secants := SecantRanges.ofEquation equation region
  if tested : fine.affineValue fineStart = 0 ∧ coarse.affineValue coarseFinish = 0 then
    if positive : 0 < (secants 2).range.lower then
      let checked := Tetrahedra.inspectAutomatic coarser
      match checked.verify with
      | .unresolved _ _ _ _ => exact false
      | .certified ready =>
        have coverage (occurrence : Fin split.clocks.intervals.length) :
            (coarser.leaves.get (divNat (split.pieces.get occurrence).cell)).Refines region :=
          coarser.leaf_refines (List.getElem_mem (divNat (split.pieces.get occurrence).cell).isLt)
        have _paid := fine.axis_zero_distance_le coarse (checked.checkedFace ready) proper split
          startIn finishIn within fineStart coarseStart coarseFinish secants 2 coverage (by decide +kernel)
          (by decide +kernel) positive tested.1 tested.2
        exact decide (coarse.affineValue coarseStart = -(1 / 8) ∧
          2 ≤ split.clocks.intervals.length ∧ last 2 - first 2 = 1 / 8 ∧ (secants 2).range.lower = 1)
    else
      exact false
  else
    exact false

/-- Compare the known nonzero displacement and both independently located roots. -/
public def run : IO Unit := do
  unless compareRoots do
    throw (IO.userError "The original polynomial graph comparison lost either its sampled root or its seam.")

end TestPurelib.Geometry.ImplicitInterpolant
