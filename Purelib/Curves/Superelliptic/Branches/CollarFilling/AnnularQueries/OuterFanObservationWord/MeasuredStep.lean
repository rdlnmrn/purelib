module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.Word
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Observed
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Support
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.TangentCoefficient
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.Reading

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The measured signed primitive increment on one original outer fan word edge -/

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

open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)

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
/-- Bound an adjacent primitive increment using the original paid readings of both word positions.

Both cap endpoints use the same observed stage. The actual reverse host
start and stop come from the existing fine coordinate word, and the
reciprocal coefficient is read from its saved starting comparison.
-/
public theorem adjacent_measured_increment_le
    (payments : OuterFanPayments G cap index fan word zero queries assembly ordinary paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget)
    (sampled : Nat)
    (floors : ∀ i : Fin word.val.length,
      (payments.get i).1.2.stage ≤ sampled ∧ (payments.get i).2.1.leftIndex ≤ sampled)
    {source : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : source.FixedSlopeSupport higher)
    (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (capDepth : Nat) (inversePaid : quarterRadius 1 sampled ≤ support.anchor.targetBudget)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * capDepth) capDepth)
      support.cap.box)
    (ordered : sources.depth ≤ cells.depth + common)
    (edge : Fin (Subdivision.dyadicEdges depth first last).length) :
    let entry := fanEntry G cap index fan
    let outer := cap.subdivisionTail
    let spatial := outer.spatial
    let words := outer.words
    let before := word.leftIndex edge
    let after := word.rightIndex edge
    let firstTime := (word.get before).parameter
    let lastTime := (word.get after).parameter
    let step := lastTime - firstTime
    let firstInput := (queries.get before).2.2.input
    let lastInput := (queries.get after).2.2.input
    let row := Fin.cast G.collar.count_eq index
    let widthScale := outerSecantScale G row * (entry.right - entry.left)
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let same := overlaps.cap.neighborhoods_eq.trans support.cap.neighborhoods_eq.symm
    let margin := (model.separation higher).margin
    let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (model.box branch)
    let taylor := denseTaylorRemainderBound power (model.box branch)
    let sourceScale := widthScale ^ 2
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let residual := quarterRadius 1 sampled + quarterRadius 1 sampled
    let chordResidual := 2 * (128 * inverseFactor * residual ^ 2 + 8 * residual / margin) +
      4 * (baseTarget + baseTarget)
    let widthError := rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth sampled
    let targetBound := entry.hostDensityNorm spatial words primitives
    let coefficientBound := OuterFanPayment.ordinaryTangentError G cap
      (index := index) (fan := fan) (time := firstTime) (unit := (word.get before).inside) (zero := zero)
      (capQuery := queries.get before) (assembly := assembly) (ordinary := ordinary.get before)
      (paid := paid) (primitives := primitives) (payments.get before) sampled same
    normSq (lastInput.sample sampled - firstInput.sample sampled) ≤ (widthScale * step) ^ 2 →
    normSq ((capPrimitive.value.eval (lastInput.sample sampled) - capPrimitive.value.eval (firstInput.sample sampled)) +
      entry.hostReverseIncrement spatial words primitives firstTime lastTime) ≤
        (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
          (4 * capPrimitive.remainderBound * sourceScale ^ 2 +
            entry.hostReverseQuartic spatial words primitives +
            8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro entry outer spatial words before after firstTime lastTime step firstInput lastInput row widthScale
    model branch same margin inverseFactor power lipschitz taylor sourceScale chordQuartic residual chordResidual
    widthError targetBound coefficientBound span
  let firstQuery := queries.get before
  let lastQuery := queries.get after
  let firstPayment := payments.get before
  let lastPayment := payments.get after
  let firstCoordinate := (firstQuery.2.2.coordinateAt sampled).castNeighborhoods same
  let lastCoordinate := (lastQuery.2.2.coordinateAt sampled).castNeighborhoods same
  have firstSupport := fan_outer_fixedSlope_reading_inside G cap index fan firstTime (word.get before).inside zero
    firstQuery support radiusBound sampled
  have lastSupport := fan_outer_fixedSlope_reading_inside G cap index fan lastTime (word.get after).inside zero
    lastQuery support radiusBound sampled
  have firstPaid := OuterFanPayment.paidReading_le G cap
    (index := index) (fan := fan) (time := firstTime) (unit := (word.get before).inside) (zero := zero)
    (capQuery := firstQuery) (assembly := assembly) (ordinary := ordinary.get before)
    (paid := paid) (primitives := primitives) firstPayment (stage := sampled) (floors before).1 same
  have lastPaid := OuterFanPayment.paidReading_le G cap
    (index := index) (fan := fan) (time := lastTime) (unit := (word.get after).inside) (zero := zero)
    (capQuery := lastQuery) (assembly := assembly) (ordinary := ordinary.get after)
    (paid := paid) (primitives := primitives) lastPayment (stage := sampled) (floors after).1 same
  exact entry.host_observed_signed_increment_le_of_step spatial words paid primitives ordered assembly
    (firstTime := firstTime) (lastTime := lastTime) (word.get before).inside (word.get after).inside support
    (input := firstInput) (inputStage := sampled) (last := lastInput.sample sampled) firstSupport.1 lastSupport.1
    firstCoordinate lastCoordinate firstSupport.2 (2 * capDepth) capDepth inversePaid capPrimitive
    (reciprocalTarget := reciprocalTarget) (firstError := baseTarget) (lastError := baseTarget)
    (widthScale := widthScale) (capSeed := reciprocalStart)
    (ordinary.get before) firstPayment.2 (floors before).2 span firstPaid lastPaid

end OuterFanPayments

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
