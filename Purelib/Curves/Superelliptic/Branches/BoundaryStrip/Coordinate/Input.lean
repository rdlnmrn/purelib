module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Realization
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-!
# Original input of a retained strip chart coordinate

The original saved geometric input carries chart-box membership at every stage.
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

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

/-- Read the same saved geometric strip input without constructing its arithmetic again. -/
@[expose] public def input (retained : StripCoordinate G prepared fibreTime) : GeometricApproximation :=
  retained.1.val

/-- Every original stage of the retained input belongs to the same original branch box. -/
public theorem inside (retained : StripCoordinate G prepared fibreTime) (stage : Nat) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (retained.input.sample stage) := retained.1.property.2 stage

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
