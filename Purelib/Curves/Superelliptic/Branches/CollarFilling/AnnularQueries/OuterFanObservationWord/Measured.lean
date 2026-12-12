module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservationWord.PaidEdges
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.Word
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.TangentCoefficient
public import Purelib.Polynomial.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
public import Purelib.Algebra.FiniteSum.Fin.Rational
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Residual
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Telescope the paid measured primitive errors on one original mixed cap seam -/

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

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Cap.FixedSlopeSupport
  (residualCoefficient readingResidualScale stepBaseAllowance stepResidual_lt)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

namespace OuterFanPayments

variable
    {index : Fin G.collar.count} {fan : Fin (cap.interior + 1)}
    {first last : Subdivision.Endpoint} {wordStart : Nat}
    {quartic target : Rational}
    (wordPayment : Selection (quartic * ((last.parameter - first.parameter) ^ 2) ^ 2) wordStart (target / 2))
    {word : Subdivision.EndpointWord wordPayment.stage first last}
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
/-- The original mixed primitive word is bounded by its measured quadratic term and its selected total residual.

One stage covers the retained point comparisons, the shared secant,
and the original inverse anchor. The same cap and ordinary primitive
programs supply every adjacent increment and both terminal readings.
-/
public theorem paid_measured_seam_increment_lt
    (payments : OuterFanPayments G cap index fan word zero queries assembly ordinary paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget)
    {floor sampled : Nat} (afterFloor : floor ≤ sampled)
    (paidFloors : ∀ i : Fin word.val.length,
      (payments.get i).1.2.stage ≤ sampled ∧ (payments.get i).2.1.leftIndex ≤ sampled)
    {source : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : source.FixedSlopeSupport higher)
    (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (capDepth : Nat) (anchorPaid : support.anchor.stage ≤ floor)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * capDepth) capDepth)
      support.cap.box)
    (ordered : sources.depth ≤ cells.depth + common) :
    let entry := fanEntry G cap index fan
    let outer := cap.subdivisionTail
    let spatial := outer.spatial
    let words := outer.words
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
    let widthError := rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth sampled
    let targetBound := entry.hostDensityNorm spatial words primitives
    let rawQuartic := 4 * capPrimitive.remainderBound * sourceScale ^ 2 +
      entry.hostReverseQuartic spatial words primitives + 8 * targetBound * chordQuartic
    let chord := BoundaryCurve.chord G.polygon row
    let length := chord.parameter entry.right - chord.parameter entry.left
    let square := quarterRadius ((last.parameter - first.parameter) ^ 2) wordPayment.stage
    let allowance := Subdivision.EndpointWord.incrementObservationAllowance wordPayment.stage target
    let capInput (i : Fin word.val.length) := (queries.get i).2.2.input
    let quadratic (i : Fin word.val.length) :=
      let coefficient := OuterFanPayment.ordinaryTangentError G cap (payments.get i) sampled same
      4 * (widthError + coefficient) * sourceScale
    rawQuartic ≤ quartic → baseTarget = stepBaseAllowance targetBound allowance →
    ∀ (secant : Selection 1 G.retainedPath.sampling.stage (((length ^ 2 * square) ^ 2) / 2)),
      secant.stage ≤ floor → ∀ {residualStart : Nat}
      (residual : Selection (residualCoefficient targetBound * readingResidualScale inverseFactor margin)
        residualStart (allowance / 2)),
      residual.stage ≤ floor →
    normSq ((capPrimitive.value.eval ((capInput word.last).sample sampled) -
      capPrimitive.value.eval ((capInput word.first).sample sampled)) +
      entry.hostReverseIncrement spatial words primitives first.parameter last.parameter) <
      maximum quadratic * (last.parameter - first.parameter) ^ 2 + target := by
  intro entry outer spatial words row widthScale model branch same margin inverseFactor power lipschitz taylor
    sourceScale chordQuartic widthError targetBound rawQuartic chord length square allowance capInput quadratic
    quarticPaid baseRead secant afterSecant residualStart residual afterResidual
  exact entry.host_reverse_measured_increment_lt_of_word spatial words primitives capPrimitive wordPayment
    word capInput sampled quadratic
    (paid_measured_edges_le G cap (index := index) (fan := fan) wordPayment
      (word := word) (zero := zero) (queries := queries) (assembly := assembly) (ordinary := ordinary)
      (paid := paid) (primitives := primitives) payments (floor := floor) (sampled := sampled) afterFloor paidFloors
      support radiusBound capDepth anchorPaid capPrimitive ordered quarticPaid baseRead secant afterSecant
      residual afterResidual)

end OuterFanPayments

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
