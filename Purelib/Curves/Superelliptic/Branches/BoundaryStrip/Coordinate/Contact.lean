module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Input
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding.ContactComparison
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Rat.Fraction

/-! Operational comparison of retained strip coordinates on their native contact. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.BoundaryCurve.Preparation.StripCoordinate

set_option cleanup.letToHave false in
/-- Compare the same saved coordinate inputs along their original collar contact. -/
public def inputs_equivalent_of_contact
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (bank : {actual : BoundaryCurve.EndpointBank G.polygon //
      actual = BoundaryCurve.EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (firstIndex lastIndex : Fin G.polygon.joinedReadings.length)
    {firstTime lastTime firstFibre lastFibre : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : BoundaryCurve.Preparation G.polygon firstIndex firstTime firstUnit)
    (lastPrepared : BoundaryCurve.Preparation G.polygon lastIndex lastTime lastUnit)
    (first : StripCoordinate G firstPrepared firstFibre)
    (last : StripCoordinate G lastPrepared lastFibre)
    (firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (contact : Boundary.Contact G.polygon.joinedReadings_pos
      firstIndex lastIndex firstTime lastTime)
    (same : firstFibre = lastFibre) :
    Equivalent first.input.toApproximation last.input.toApproximation :=
  GeometricApproximation.equivalent_of_named first.input last.input
    (BoundaryCurve.Preparation.stripInput_equivalent_of_contact G bank firstIndex lastIndex
      firstPrepared lastPrepared firstFibre lastFibre firstFibreUnit lastFibreUnit
      first.input last.input first.input_eq last.input_eq contact same)

end ParameterPath.Polygon.BoundaryCurve.Preparation.StripCoordinate
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
