module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Geometry.Rational.Box.Refinement

/-! # Containment of the original annular samples in the same named cap support -/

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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

set_option cleanup.letToHave false in
/-- The exact saved strip input belongs to the same cap support at every stage and unit fibre clock.

The original inner offset and the actual outer sample stay in the
support. Their interpolation uses the exact saved strip parameter and
does not rebuild either point or its coordinate.
-/
public theorem sample_inside_support (retained : StripCoordinate G prepared fibreTime)
    {support : Box} (strict : overlaps.cap.box.StrictInterior support)
    (gap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (fibreUnit : 0 ≤ fibreTime ∧ fibreTime ≤ 1) (stage : Nat) :
    support.Contains (retained.input.sample stage) := by
  let polygon := G.polygon
  have innerInside := G.inner_edge_in_support strict gap index unit
  let refines := Box.Refinement.StrictInterior.refines strict
  have outerInside := refines.contains (prepared.readings.cap_inside (row polygon index) stage)
  have inside := Box.contains_line innerInside outerInside fibreUnit
  exact (congrArg support.Contains (retained.sample stage)).mpr inside

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
