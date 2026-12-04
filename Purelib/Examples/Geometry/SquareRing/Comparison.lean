module

public import Purelib.Examples.Geometry.SquareRing.Coarse
public import Purelib.Examples.Geometry.SquareRing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Comparison
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Comparison.Physical
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Comparison.Topology

/-! # Compare the measurements of two accepted decompositions of the same square ring -/

namespace Purelib.Examples.Geometry.SquareRing

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (MetricAdmission Sewing)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The complete physical sample box of either original square-ring decomposition. -/
public def enclosingBox : Box := ⟨0, 3, 0, 3, by decide +kernel, by decide +kernel⟩

/-- The independent physical region lies wholly inside the common sampling box. -/
public theorem enclosed (point : Point Rational) (inside : Contains point) :
    enclosingBox.Contains ⟨point.x, point.y⟩ :=
  ⟨inside.1, inside.2.1, inside.2.2.1, inside.2.2.2.1⟩

/-- The same signed smooth and corner readings occur in the two original exterior traversals.

The matching table uses the independently checked common oriented edge
occurrences. The two decompositions keep their actual canonical exterior
orders and their original quotient jets.
-/
public theorem Coarse.exterior_eq {left : BoundaryJets Coarse.preparation Coarse.accepted}
    {right : BoundaryJets SquareRing.preparation SquareRing.accepted}
    {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    {grid clock : QuarterPeriod.Quadrature}
    (before : left.Samples connection grid clock) (after : right.Samples connection grid clock) :
    (List.ofFn before.smooth.get).sum = (List.ofFn after.smooth.get).sum ∧
      (List.ofFn before.corners.get).sum = (List.ofFn after.corners.get).sum := by
  apply before.sums_agree after Coarse.boundarySlots Coarse.boundarySlots_curve
  intro index
  rw [left.boundary.traversal_forward, right.boundary.traversal_forward]
  exact Coarse.boundarySlots_successor index

/-- The four-bar and eight-square certified exteriors have the same total native winding.

The two preparations keep their original region and scan certificates.
The exact shared directed clocks and successor bijection transport their
total charge without making a metric selection.
-/
public theorem Coarse.nativeCharges_agree (before : NativeWinding Coarse.region)
    (after : NativeWinding SquareRing.region) :
    before.componentCharges.foldl Int.add 0 = after.componentCharges.foldl Int.add 0 :=
  before.chargeFold_eq_of_boundaryClocks after Coarse.boundarySlots Coarse.boundarySlots_curve
    Coarse.boundarySlots_successor

/-- Run both original sewn observations and compare them on the same physical sample mesh.

The original four-bar and eight-unit preparations retain their own chart
samples and exterior observations. The common physical reading uses the
same selected metric, auxiliary grid, and independent ring mask.
-/
@[noinline] public def Coarse.compare (metric : Field)
    (coarseAdmission : ∀ bank, MetricAdmission (Coarse.strips bank) metric)
    (fineAdmission : ∀ bank, MetricAdmission (SquareRing.strips bank) metric)
    (grid clock : QuarterPeriod.Quadrature) (coarseDepth fineDepth physicalDepth : Nat)
    (request : Observation.Request) :
    PeriodSamples.ComparisonOutcome
      (PeriodSamples.observe Coarse.region metric coarseAdmission grid clock coarseDepth)
      (PeriodSamples.observe SquareRing.region metric fineAdmission grid clock fineDepth)
      (Mesh.uniform enclosingBox physicalDepth) request :=
  let before := PeriodSamples.observe Coarse.region metric coarseAdmission grid clock coarseDepth
  let after := PeriodSamples.observe SquareRing.region metric fineAdmission grid clock fineDepth
  let shared := observePhysicalPeriod metric grid Contains (Mesh.uniform enclosingBox physicalDepth)
  before.compareOnPhysical after shared enclosed Coarse.euler_eq request

/-- Compare the retained four-bar and eight-unit readings of the same varying rational metric. -/
public def Coarse.compareVarying (grid clock : QuarterPeriod.Quadrature)
    (coarseDepth fineDepth physicalDepth : Nat) (request : Observation.Request) :=
  Coarse.compare Metric.varying
    (fun bank => Metric.admitVarying (Coarse.strips bank) fun point inside =>
      horizontal_nonnegative ((Coarse.covers point).mpr ⟨bank, inside⟩))
    Metric.varyingAdmission grid clock coarseDepth fineDepth physicalDepth request

end Purelib.Examples.Geometry.SquareRing
