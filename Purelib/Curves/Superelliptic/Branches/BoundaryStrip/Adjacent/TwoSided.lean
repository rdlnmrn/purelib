module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Comparison
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Polygon.Collar.Strip

/-!
# Separation of adjacent strip programs with two positive gaps

The retained comparison and the two original request stages give signed
margins for the independently sampled fibres on adjacent edges.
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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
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
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

open Purelib.Geometry

/-- Original strip programs at two positive adjacent time gaps are operationally distinct.

The complete proposition keeps both arbitrary supplied interior readings,
the original pair requests and one retained endpoint Comparison. The
three scalar norm bounds are readbacks of the same comparisonBound, not
a new geometric certificate family.
-/
@[expose] public def StripInputsAdjacentNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (bank : EndpointBank G.polygon)
    (index next : Fin G.polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atV : Preparation G.polygon next v vUnit) (_below : u < 1) (_positive : 0 < v)
    (incomingRequest : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter 1 -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    (outgoingRequest : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon next).parameter v -
        (BoundaryCurve.chord G.polygon next).parameter 0) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (_comparison : Comparison
      (((bank.target index).readings.overlap (row G.polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row G.polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_incomingPaid : incomingRequest.stage ≤ firstStart) (_outgoingPaid : outgoingRequest.stage ≤ lastStart)
    (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_incomingMargin : 160 * margin ≤ (1 - u) * G.scales.ratio.val.val * G.scales.length.val *
      quarterRadius 1 G.retainedPath.sampling.depth)
    (_outgoingMargin : 160 * margin ≤ v * G.scales.ratio.val.val * G.scales.length.val *
      quarterRadius 1 G.retainedPath.sampling.depth)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint G.polygon G.collar next v -
        G.collar.inner next) ≤ bound)
    (_outerBound : ∀ stage, Gaussian.Norm.Basic.normSq
      ((atV.readings.overlap (row G.polygon next)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (_normalBound : ∀ stage, Gaussian.Norm.Basic.normSq
      (((bank.target index).readings.overlap (row G.polygon index)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (_lastUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1),
    NamedEquivalent (stripInput G atU firstFibre).toApproximation.toNamed
      (stripInput G atV lastFibre).toApproximation.toNamed → False

/-- Positive adjacent gaps separate the original strip programs using the same saved endpoint comparison.

A hypothetical strip comparison starts after the endpoint comparison's
two retained indices. At its independently selected stages, the four
original signed laws share one literal incoming endpoint sample. The
existing neighboring-fibre bound then supplies the positive floor
(margin + margin)^2 / bound for those same original strip samples.
-/
public theorem stripInput_not_equivalent_of_adjacent_comparison
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputsAdjacentNotEquivalent G := by
  intro bank index next next_eq u v uUnit vUnit atU atV below positive incomingRequest outgoingRequest firstStart
    lastStart margin bound comparison incomingPaid outgoingPaid marginPositive boundPositive incomingMargin
    outgoingMargin innerBound outerBound normalBound firstFibre lastFibre firstUnit lastUnit
  let polygon := G.polygon
  let collar := G.collar
  let ratio := G.scales.ratio.val.val
  let length := G.scales.length.val
  let squaredstep := quarterRadius 1 G.retainedPath.sampling.depth
  let innerSource := Collar.innerPoint polygon collar index u
  let innerTarget := Collar.innerPoint polygon collar next v
  let join := collar.inner next
  let firstStream := stripInput G atU firstFibre
  let lastStream := stripInput G atV lastFibre
  let floor := (margin + margin) ^ 2 / bound
  have marginSumPositive : 0 < margin + margin :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct marginPositive marginPositive.le
  have floorPositive : 0 < floor := Field.div_pos_direct
    (Arithmetic.pow_pos_direct marginSumPositive 2) boundPositive
  have lower : ∀ {firstStage lastStage : Nat}, comparison.leftIndex ≤ firstStage →
      comparison.rightIndex ≤ lastStage → floor ≤
        Gaussian.Norm.Basic.normSq (lastStream.sample lastStage - firstStream.sample firstStage) := by
    intro firstStage lastStage firstLater lastLater
    let source := (atU.readings.overlap (row polygon index)).input.sample firstStage
    let target := (atV.readings.overlap (row polygon next)).input.sample lastStage
    let endpoint := ((bank.target index).readings.overlap (row polygon index)).input.sample firstStage
    have incomingLater : incomingRequest.stage ≤ firstStage :=
      incomingPaid.trans (comparison.left_ge.trans firstLater)
    have outgoingLater : outgoingRequest.stage ≤ lastStage :=
      outgoingPaid.trans (comparison.right_ge.trans lastLater)
    have sides := adjacent_sides_of_comparison polygon collar ratio length squaredstep
      (secant_sides G) bank index next next_eq atU atV below positive incomingRequest
      outgoingRequest comparison incomingPaid outgoingPaid marginPositive boundPositive incomingMargin outgoingMargin
      (incomingStage := firstStage) (outgoingStage := lastStage) (firstStage := firstStage) (lastStage := lastStage)
      firstLater lastLater incomingLater outgoingLater innerBound (outerBound lastStage)
    have lower := Rational.Polygon.Collar.neighboring_fibres_distance_lower innerSource join innerTarget
      source endpoint target (incomingTime := firstFibre) (outgoingTime := lastFibre)
      (incomingMargin := margin) (outgoingMargin := margin) (bound := bound)
      marginSumPositive.le boundPositive sides.1.le sides.2.1.le sides.2.2.1.le sides.2.2.2.le
      (normalBound firstStage) firstUnit lastUnit
    have firstSample : firstStream.sample firstStage = Affine.line innerSource (source - innerSource) firstFibre :=
      stripInput_sample G atU firstFibre firstStage
    have lastSample : lastStream.sample lastStage = Affine.line innerTarget (target - innerTarget) lastFibre :=
      stripInput_sample G atV lastFibre lastStage
    have samples := congrArg₂ (fun lastPoint firstPoint : Canonical => Gaussian.Norm.Basic.normSq
      (lastPoint - firstPoint)) lastSample firstSample
    exact lower.trans_eq samples.symm
  let sharedStart := max comparison.leftIndex comparison.rightIndex
  let difference := firstStream.sub lastStream
  let retained := GeometricApproximation.ApartTail.ofLower difference sharedStart floor floorPositive (by
    intro index
    let stage := max sharedStart index
    have sharedLater : sharedStart ≤ stage := Data.Nat.Order.le_max_left _ _
    have firstLater : comparison.leftIndex ≤ stage :=
      (Data.Nat.Order.le_max_left _ _).trans sharedLater
    have lastLater : comparison.rightIndex ≤ stage :=
      (Data.Nat.Order.le_max_right _ _).trans sharedLater
    have diagonal := lower (firstStage := stage) (lastStage := stage) firstLater lastLater
    have orientation := Gaussian.Norm.Bounds.normSq_sub_symm
      (lastStream.sample stage) (firstStream.sample stage)
    have original := congrArg Gaussian.Norm.Basic.normSq (firstStream.sub_sample lastStream stage)
    exact (diagonal.trans_eq orientation).trans_eq original.symm)
  intro same
  exact retained.not_equivalent (GeometricApproximation.equivalent_of_named firstStream lastStream same)

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
