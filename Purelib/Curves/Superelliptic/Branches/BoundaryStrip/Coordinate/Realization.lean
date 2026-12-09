module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-!
# Retained original chart coordinates for the unit curved strip

The original collar face certificate and actual boundary input supply
containment in the same retained branch chart. One closed unit segment
therefore defines an original Progressive coordinate. Its input and both
actual image programs remain saved values, including at later readback.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- The original saved chart admits each original inner-edge point through its actual retained collar face. -/
private theorem inner_in_chart {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (charted : Collar.ChartContains polygon collar) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (Collar.innerPoint polygon collar index time) := by
  obtain ⟨side, member⟩ := Collar.inner_point_quad polygon collar index unit
  exact charted _ _ member

/-- The finished automatic certificate admits the same original local collar to its retained branch chart. -/
private theorem local_chart (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    Collar.ChartContains G.polygon G.collar := by
  let polygon := G.polygon
  let directions := G.directions
  let collar := G.collar
  have original : Collar.ChartContains polygon G.result.1.val := G.result.1.property.2.2.2.1
  have same : G.result.1.val = collar := G.result_collar
  exact Eq.mp (congrArg (fun retained : Collar polygon directions => Collar.ChartContains polygon retained) same)
    original

/-- Every unit strip sample belongs to the same original full branch chart.

The actual inner point is admitted by the retained collar certificate.
The supplied original input sample belongs to the retained cap square,
which refines that same chart. Rectangular convexity then admits the
whole closed unit fibre without an additional approximation payment.
-/
public theorem stripInput_inside (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    {fibreTime : Fraction.Rational} (fibreUnit : 0 ≤ fibreTime ∧ fibreTime ≤ 1) (stage : Nat) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      ((stripInput G prepared fibreTime).sample stage) := by
  let polygon := G.polygon
  let collar := G.collar
  have innerInside := inner_in_chart polygon collar (local_chart G) index unit
  have inputInside := overlaps.cap.parameter_inside (prepared.readings.cap_inside (row polygon index) stage)
  have inside := Box.contains_line innerInside inputInside fibreUnit
  exact Eq.mpr (congrArg
    (fun point => (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains point)
      (stripInput_sample G prepared fibreTime stage)) inside

namespace StripCoordinate

/-- The original inverse coordinate and its same retained paired image over one actual input stream.

This exact type view contains the original Progressive value and image
subtype. The original chart, branch index, input and containment remain
value arguments, independent of a strip preparation's larger type.
-/
@[expose] public def Realization (charts : Neighborhoods curve)
    (branchIndex : Fin curve.polynomial.natDegree) (input : GeometricApproximation)
    (inside : ∀ stage, (charts.box branchIndex).Contains (input.sample stage)) : Type 1 :=
  (coordinate : Progressive charts branchIndex input inside) ×
  {image : CoherentNamed × CoherentNamed // image = Progressive.image
    (neighborhoods := charts) (index := branchIndex) (input := input) (inside := inside) coordinate}

namespace Realization

/-- Retain one original inverse cache and its complete paired image over the same actual input stream. -/
private def ofInput (charts : Neighborhoods curve) (branchIndex : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation)
    (inside : ∀ stage, (charts.box branchIndex).Contains (input.sample stage)) :
    StripCoordinate.Realization charts branchIndex input inside :=
  let coordinate := Progressive.ofInput charts branchIndex input inside
  let image := Progressive.image
    (neighborhoods := charts) (index := branchIndex) (input := input) (inside := inside) coordinate
  ⟨coordinate, image, rfl⟩

/-- The same retained actual input and original inverse realization at a displayed original stream.

This exact type view preserves the original input subtype, containment,
Progressive cache and paired image in their original tuple order. Its
parameters are actual chart, branch and stream values, independent of
the larger preparation that supplied the original stream.
-/
@[expose] public def WithInput (charts : Neighborhoods curve)
    (branchIndex : Fin curve.polynomial.natDegree) (originalInput : GeometricApproximation) : Type 1 :=
  (input : {value : GeometricApproximation // value = originalInput ∧
    ∀ stage, (charts.box branchIndex).Contains (value.sample stage)}) ×
  StripCoordinate.Realization charts branchIndex input.val input.property.2

end Realization

end StripCoordinate

/-- One retained strip input, its original branch inverse cache and the same complete paired image.

The exact tuple keeps the actual geometric input as data, together with
its original construction identity and derived containment. Both the
Progressive constructor and the stored paired image consume that same
input value. No new branch, program bank or nominal coordinate is added.
-/
@[expose] public def StripCoordinate (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit) (fibreTime : Fraction.Rational) : Type 1 :=
  StripCoordinate.Realization.WithInput overlaps.cap.neighborhoods
    (faces.holes[hole.val]'hole.isLt).index (stripInput G prepared fibreTime)

/-- Prepare one actual unit strip coordinate and retain its input, original inverse cache and paired image once.

The original cap neighborhood and branch index remain fixed. All
containment is derived internally from the same automatic collar and
supplied reading. The actual strip input is passed as a value to the
original Progressive constructor and its paired image operation.
-/
public def stripCoordinate (overlaps : BranchOverlaps cycle start square)
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (fibreTime : Fraction.Rational) (fibreUnit : 0 ≤ fibreTime ∧ fibreTime ≤ 1) :
    StripCoordinate G prepared fibreTime :=
  let input := stripInput G prepared fibreTime
  have inside : ∀ stage, (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (input.sample stage) := fun stage => stripInput_inside G prepared fibreUnit stage
  let retained : {value : GeometricApproximation // value = stripInput G prepared fibreTime ∧
      ∀ stage, (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        (value.sample stage)} := ⟨input, rfl, inside⟩
  ⟨retained, StripCoordinate.Realization.ofInput overlaps.cap.neighborhoods
    (faces.holes[hole.val]'hole.isLt).index retained.val retained.property.2⟩

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
