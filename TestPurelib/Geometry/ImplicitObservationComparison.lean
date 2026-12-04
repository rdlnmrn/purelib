module

import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
meta import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
meta import Purelib.Polynomial.Multivariate.Sparse
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Retained observations in the original clipped section -/

namespace TestPurelib.Geometry.ImplicitObservationComparison

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original rational cube. -/
private def cube : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩

/-- The cube has positive coordinate widths. -/
private theorem proper : cube.Proper := by
  change ∀ _axis : Fin 3, (0 : Rational) < 1
  decide +kernel

/-- A plane has exact slope one along the first coordinate and zero along both others. -/
private def plane : Sparse Rational 3 := (Sparse.atom 0).sub (Sparse.constant (1 / 2))

/-- Vary the first coordinate by a narrow or wider gap while crossing the tetrahedral seams. -/
private def endpoint (wide final : Bool) (axis : Fin 3) : Rational :=
  if axis.val = 0 then
    if wide then (if final then 1 / 4 else 3 / 4) else (if final then 7 / 16 else 9 / 16)
  else if axis.val = 1 then
    if final then 1 else 0
  else if final then 0 else 1

/-- Each original endpoint is in the input cube. -/
private theorem inside (wide final : Bool) : cube.Contains (endpoint wide final) :=
  (show ∀ wide final : Bool, ∀ axis : Fin 3, 0 ≤ endpoint wide final axis ∧ endpoint wide final axis ≤ 1
    by decide +kernel) wide final

/-- The exact section check covers the narrow request and retains the wider request's failed allowance. -/
private def checksOriginal (wide : Bool) : Bool :=
  let partition := Box.Partition.leaf cube
  let volume := SectionVolume.inspect plane partition
  let pairs := inspect partition (automaticProposals partition)
  match volume.verify, verify pairs with
  | .valid resolved, .valid paired =>
    let clearance := volume.clearance resolved
    let first := endpoint wide false
    let last := endpoint wide true
    let value := plane.eval first
    if firstSmall : Fraction.abs value < clearance.margin then
      if lastSmall : Fraction.abs (plane.eval last) < clearance.margin then
        let left := volume.locateNear resolved proper clearance first (inside wide false) firstSmall
        let right := volume.locateNear resolved proper clearance last (inside wide true) lastSmall
        let faces := checkedFace pairs paired
        match volume.compareObservations resolved proper clearance faces (SecantRanges.ofEquation plane cube)
            ⟨value, rfl⟩ left right with
        | .uncovered attempt _ =>
          wide && decide (attempt.bound = 3 / 4 ∧ clearance.margin = 1 / 2)
        | .certified comparison =>
          !wide && decide (comparison.residual.bound = 3 / 16 ∧ comparison.split.clocks.intervals.length > 1 ∧
            left.projectedCoordinate 0 = 1 / 2 ∧ right.projectedCoordinate 0 = 1 / 2)
      else false
    else false
  | _, _ => false

#guard checksOriginal false
#guard checksOriginal true

end TestPurelib.Geometry.ImplicitObservationComparison
