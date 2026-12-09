module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.PathModel
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Input.Restaging
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Restaging.Program
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Coherent source programs on the original signed cap sides -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Curve.RowPolynomials.BranchPolynomial (prepareIncrementProgram)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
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
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

variable {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}


set_option cleanup.letToHave false in
/-- Prepare the exact directed cap-side path with separately staged model and corner observations.

Each model is read from the supplied original mixed primitive family.
Both ordered endpoints are read from the same saved queries. Their
original support supplies one uniform branch derivative and chord bound.
-/
public def prepareSourceRefinement
    (modelStage observation : Nat → Nat) (modelFloor : ∀ index, index ≤ modelStage index)
    (observationFloor : ∀ index, index ≤ observation index)
    (models : (stage : Nat) → (model : rows.BranchPolynomial overlaps.cap.center.coordinate stage) ×
      DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (edge : SourceEdge cap.triangles.length)
    (support : Geometry.Rational.Box) (strict : overlaps.cap.box.StrictInterior support)
    (gap : overlaps.cap.radius ≤ Geometry.Rational.Box.Interior.strictBoxGap overlaps.cap.box support) :
    {program : RefinementProgram // ∀ index,
      program.model index = sourcePathModel G cap (models (modelStage index)).1 queries (observation index) edge ∧
        (program.model index).aggregateAllowance = 0} := by
  let originQuery := queries edge.source edge.first
  let finishQuery := queries edge.source edge.last
  let originPaid := (parameterObservation G cap originQuery).atStages observation observationFloor
  let finishPaid := (parameterObservation G cap finishQuery).atStages observation observationFloor
  let origin (index : Nat) := chartParameter G cap originQuery (observation index)
  let finish (index : Nat) := chartParameter G cap finishQuery (observation index)
  let model (index : Nat) := sourcePathModel G cap (models (modelStage index)).1 queries (observation index) edge
  exact prepareIncrementProgram overlaps.cap.center.coordinate higher support overlaps.cap.box modelStage
    modelFloor models origin finish
    (fun index => chartParameter_inside_support G cap originQuery strict gap (observation index))
    (fun index => chartParameter_inside_support G cap finishQuery strict gap (observation index))
    originPaid finishPaid
    model (fun index => sourcePathModel_eval G cap (models (modelStage index)).2 queries (observation index) edge)
    (fun index => sourcePathModel_allowance G cap (models (modelStage index)).1 queries (observation index) edge)

end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
