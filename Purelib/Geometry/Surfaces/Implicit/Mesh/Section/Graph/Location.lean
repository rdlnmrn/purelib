module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Agreement of an original located level-set point with its mesh and graph lifts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.LocatedFace

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart PartitionCover)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {request : NeighborhoodScale equation box} {point : Fin 3 → Rational}

/-- Read the chart at the actual geometric point's original located tetrahedron.

The forward mesh locator and this graph read use the same original
admitted crossing, including when the point has a nonzero residual.
-/
public def chart (located : LocatedFace prepared point) (covered : PartitionCover request prepared.sections) :
    CellChart request (input.partition.leaves.get located.original.leaf) located.original.tetrahedron.index :=
  ((covered.get located.original.leaf).get located.original.tetrahedron.index).chartOfCrossing located.original.crossing

/-- The stored chart lookup uses the exact original admitted crossing and both original indices. -/
public theorem chart_eq_lookup (located : LocatedFace prepared point)
    (covered : PartitionCover request prepared.sections) :
    located.chart covered =
      ((covered.get located.original.leaf).get located.original.tetrahedron.index).chartOfCrossing
        located.original.crossing :=
  (rfl)

/-- The actual located original point already lies in its original partition leaf. -/
public theorem inside_leaf (located : LocatedFace prepared point) :
    (input.partition.leaves.get located.original.leaf).Contains point := by
  intro axis
  rw [← located.original.tetrahedron.readback_coordinate axis]
  exact (input.partition.leaves.get located.original.leaf).tetrahedron_contains located.original.tetrahedron.index
    located.original.tetrahedron.barycentric axis

/-- The original geometric input point belongs to the chart from its located tetrahedron. -/
public theorem inside_chart (located : LocatedFace prepared point)
    (covered : PartitionCover request prepared.sections) :
    (located.chart covered).val.box.Contains point :=
  (located.chart covered).property.contains located.inside_leaf

/-- Read the original point through its retained local graph's coordinate projection. -/
public def readGraph (located : LocatedFace prepared point) (covered : PartitionCover request prepared.sections)
    (depth : Nat) : Fin 3 → Rational :=
  let patch := (located.chart covered).val.patch
  patch.liftAt (patch.project point) (patch.project_inside (located.inside_chart covered)) depth

/-- At a located point, both presentations of the original implicit surface meet a common error bound.

The graph and the original mesh-cell fiber may use different axes and
independent finite depths. The existing graph width and the original
tetrahedral clock width both contribute, with the actual source
residual charged by the corresponding signed slope bounds.
-/
public theorem readGraph_gap_le (located : LocatedFace prepared point)
    (covered : PartitionCover request prepared.sections)
    (residual : Rational) (small : ratAbs (equation.eval point) ≤ residual) (graphDepth meshDepth : Nat)
    (axis : Fin 3) :
    let original := located.original
    let start := original.admitted.faceSigns.crossing original.tetrahedron.barycentric original.mixed
    let saved := (Bracket.latest (start.refine meshDepth)).interval
    let spatialWidth := ((input.partition.leaves.get original.leaf).axis axis).width
    ratAbs (located.readGraph covered graphDepth axis - spatialCoordinate (located.lift.sample meshDepth) axis) ≤
      (located.chart covered).val.patch.liftAtAllowance residual graphDepth axis +
        (saved.width + residual / original.attempt.clockFloor) * spatialWidth := by
  let left := located.readGraph covered graphDepth axis
  let right := spatialCoordinate (located.lift.sample meshDepth) axis
  let center := point axis
  have sum := abs_add_le_direct (left - center) (center - right)
  rw [show left - center + (center - right) = left - right by ring1] at sum
  exact sum.trans (Arithmetic.add_le_add_direct
    ((located.chart covered).val.patch.liftAtAllowance_covers (located.inside_chart covered) small graphDepth axis)
    (located.sample_gap residual small meshDepth axis))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.LocatedFace
