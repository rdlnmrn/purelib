module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-!
# Paired image of the original strip chart coordinate

The saved y channel represents the same retained geometric input. Its
original parameter comparison follows from that exact image readback.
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
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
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

/-- The stored y channel is exactly the coherent program of the same retained input stream. -/
public theorem image_second (retained : StripCoordinate G prepared fibreTime) :
    retained.image.2 = CoherentNamed.ofApproximation retained.input.toApproximation :=
  (congrArg Prod.snd retained.image_eq).trans
    (Progressive.image_second (input := retained.input) (inside := fun stage => retained.inside stage)
      retained.coordinate)

/-- The stored y channel operationally represents the original strip program while retaining its actual image owner. -/
public def parameter (retained : StripCoordinate G prepared fibreTime) :
    NamedEquivalent retained.image.2.name (stripInput G prepared fibreTime).toApproximation.toNamed := by
  have same : retained.image.2.name = (stripInput G prepared fibreTime).toApproximation.toNamed :=
    (congrArg (fun value : CoherentNamed => value.name) retained.image_second).trans
      (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) retained.input_eq)
  exact (NamedEquivalent.refl retained.image.2.name).transport rfl same

/-- The saved second image names the exact retained parameter stream. -/
public theorem parameter_name (retained : StripCoordinate G prepared fibreTime) :
    retained.image.2.name = retained.input.toApproximation.toNamed :=
  congrArg CoherentNamed.name retained.image_second

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
