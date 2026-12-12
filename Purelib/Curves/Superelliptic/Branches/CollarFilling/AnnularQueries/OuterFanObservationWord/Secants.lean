module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservationWord.Stages
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecantSubintervalWord.Payment

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # All original fan secants at the common cap and host observation stage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Fin.Product
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

variable {meshes : fineIdentified.Meshes}

open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open ParameterPath.SpatialRefinement (FineWords)
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafRefinements LeafPrimitives)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Data.Vector (DependentVector)

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling} {current modelStart : Nat}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart}
  {tolerance : Rational} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open BoundaryCurve.Preparation.StripCoordinate (outerSecantScale)

namespace OuterFanPayments

variable
    {index : Fin G.collar.count} {fan : Fin (cap.interior + 1)}
    {depth : Nat} {first last : Subdivision.Endpoint} {word : Subdivision.EndpointWord depth first last}
    {zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1}
    {queries : DependentVector (fun i : Fin word.val.length =>
      OuterFanPoint G cap index fan (word.get i).parameter (word.get i).inside zero)}
    {assembly : Incidence meshes}
    {ordinary : DependentVector (fun i : Fin word.val.length =>
      OuterFanHostPoint G cap index fan coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside))}
    {paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    {primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage}
    {inputStart hostStart reciprocalStart : Nat} {baseTarget reciprocalTarget : Rational}

set_option cleanup.letToHave false in
/-- The common observation stage also pays every retained adjacent cap span.

Include the previously selected word secant floor in the external stage
request. Both original cap observations are then taken at the same
stage above that selection and all base and reciprocal floors.
-/
public theorem stage_pays_secants
    (payments : OuterFanPayments G cap index fan word zero queries assembly ordinary paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget) (floor : Nat) :
    let entry := fanEntry G cap index fan
    let row := Fin.cast G.collar.count_eq index
    let chord := BoundaryCurve.chord G.polygon row
    let length := chord.parameter entry.right - chord.parameter entry.left
    let square := quarterRadius ((last.parameter - first.parameter) ^ 2) depth
    let prepared := prepareStage G cap payments floor
    let commonStage := prepared.val
    ∀ (secant : Selection 1 G.retainedPath.sampling.stage (((length ^ 2 * square) ^ 2) / 2)),
      secant.stage ≤ floor →
      ∀ edge : Fin (Subdivision.dyadicEdges depth first last).length,
        let before := word.leftIndex edge
        let after := word.rightIndex edge
        let step := (word.get after).parameter - (word.get before).parameter
        normSq ((queries.get after).2.2.input.sample commonStage - (queries.get before).2.2.input.sample commonStage) ≤
          ((outerSecantScale G row * (entry.right - entry.left)) * step) ^ 2 := by
  intro entry row chord length square prepared commonStage secant later
  exact fan_outer_word_secant_normSq G cap index fan word zero queries (fun _ => commonStage) secant
    (fun _ => later.trans prepared.property.1)

end OuterFanPayments

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
