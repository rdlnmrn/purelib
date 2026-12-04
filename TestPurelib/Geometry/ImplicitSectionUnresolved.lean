module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
meta import Purelib.Polynomial.Multivariate.Sparse
meta import Purelib.Data.Rat.Fraction

/-! # All original unresolved local rows of an implicit section -/

namespace TestPurelib.Geometry.ImplicitSectionUnresolved

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit (SectionVolume)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original unit cube, cut once in its second coordinate. -/
private def partition : Box.Partition (⟨fun _ => ⟨0, 1, by decide +kernel⟩⟩ : Box) :=
  Box.Partition.bisect [1] _

/-- All original grid-zero rows retain their geometry and exact sampled failure in order. -/
private def gridZeroRows : Bool :=
  let volume := SectionVolume.inspect (Sparse.atom 0) partition
  let rows := volume.unresolved
  let locals := [0, 1, 2, 3, 4, 5]
  let expected := (locals.map (fun index => (0, index))) ++ (locals.map (fun index => (1, index)))
  let positions := rows.map fun row => (row.val.1.val, row.val.2.val)
  positions == expected && (rows.all fun row =>
    match row.inspection with
    | .gridZero readings vertex _ => decide (readings.value vertex = 0)
    | .oneSide _ _ _ _ _ => false
    | .mixed _ _ => false)

/-- A cut transverse to an admitted plane reports no unresolved rows. -/
private def resolvedRows : Bool :=
  let plane : Sparse Rational 3 := (Sparse.atom 0).sub (Sparse.constant (1 / 2))
  (SectionVolume.inspect plane partition).unresolved.isEmpty

#guard gridZeroRows
#guard resolvedRows

end TestPurelib.Geometry.ImplicitSectionUnresolved
