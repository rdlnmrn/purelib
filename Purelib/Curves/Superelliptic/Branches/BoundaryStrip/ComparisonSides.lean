module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Secants
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Triangle.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-!
# Comparison side margins on the original collar strip

The incoming, outgoing and adjacent comparisons transport the retained
secant margins to the original endpoint samples.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_eq_mul_pow)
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

/-- The complete signed outgoing comparison claim on an original saved polygon and collar.

The original scalar factors and path stage remain explicit. The actual
preparations, Comparison and independent later samples retain their
original indexed owners and pair-specific request payments.
-/
@[expose] public def OutgoingComparisonSides {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational) : Prop :=
  ∀
    (bank : EndpointBank polygon)
    (index next : Fin polygon.joinedReadings.length)
    {v : Fraction.Rational} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atV : Preparation polygon next v vUnit) (_positive : 0 < v)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon next).parameter v -
        (BoundaryCurve.chord polygon next).parameter 0) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (comparison : Comparison
      (((bank.target index).readings.overlap (row polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_requestPaid : request.stage ≤ lastStart) (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_paid : 160 * margin ≤ v * ratio * length *
      squaredstep)
    {incomingStage outgoingStage queryStage : Nat}
    (_incomingLater : comparison.leftIndex ≤ incomingStage) (_outgoingLater : comparison.rightIndex ≤ outgoingStage)
    (_queryLater : request.stage ≤ queryStage)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint polygon collar next v -
        collar.inner next) ≤ bound)
    (_outerBound : Gaussian.Norm.Basic.normSq
      ((atV.readings.overlap (row polygon next)).input.sample queryStage -
        collar.inner next) ≤ bound),
    let endpoint := ((bank.target index).readings.overlap (row polygon index)).input.sample incomingStage
    let query := (atV.readings.overlap (row polygon next)).input.sample queryStage
    margin < Affine.Triangle.determinant (collar.inner next) (Collar.innerPoint polygon collar next v) endpoint ∧
      margin < Affine.Triangle.determinant (collar.inner next) query endpoint

/-- The complete signed incoming comparison claim on an original saved polygon and collar.

The original scalar factors and path stage remain explicit. The actual
preparations, Comparison and independent later samples retain their
original indexed owners and pair-specific request payments.
-/
@[expose] public def IncomingComparisonSides {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational) : Prop :=
  ∀
    (bank : EndpointBank polygon)
    (index next : Fin polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    {u : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1}
    (atU : Preparation polygon index u uUnit) (_below : u < 1)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon index).parameter 1 -
        (BoundaryCurve.chord polygon index).parameter u) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (comparison : Comparison
      (((bank.target index).readings.overlap (row polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_requestPaid : request.stage ≤ firstStart) (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_paid : 160 * margin ≤ (1 - u) * ratio * length *
      squaredstep)
    {incomingStage outgoingStage queryStage : Nat}
    (_incomingLater : comparison.leftIndex ≤ incomingStage) (_outgoingLater : comparison.rightIndex ≤ outgoingStage)
    (_queryLater : request.stage ≤ queryStage)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint polygon collar index u -
        collar.inner next) ≤ bound)
    (_outerBound : Gaussian.Norm.Basic.normSq
      ((atU.readings.overlap (row polygon index)).input.sample queryStage -
        collar.inner next) ≤ bound),
    let endpoint := ((bank.source next).readings.overlap (row polygon next)).input.sample outgoingStage
    let query := (atU.readings.overlap (row polygon index)).input.sample queryStage
    margin < Affine.Triangle.determinant (Collar.innerPoint polygon collar index u) (collar.inner next) endpoint ∧
      margin < Affine.Triangle.determinant (collar.inner next) endpoint query

/-- The complete signed adjacent comparison claim on an original saved polygon and collar.

The original scalar factors and path stage remain explicit. The actual
preparations, Comparison and independent later samples retain their
original indexed owners and pair-specific request payments.
-/
@[expose] public def AdjacentComparisonSides {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational) : Prop :=
  ∀
    (bank : EndpointBank polygon)
    (index next : Fin polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation polygon index u uUnit)
    (atV : Preparation polygon next v vUnit) (_below : u < 1) (_positive : 0 < v)
    (incomingRequest : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon index).parameter 1 -
        (BoundaryCurve.chord polygon index).parameter u) ^ 2) ^ 2 / 2))
    (outgoingRequest : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon next).parameter v -
        (BoundaryCurve.chord polygon next).parameter 0) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (comparison : Comparison
      (((bank.target index).readings.overlap (row polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_incomingPaid : incomingRequest.stage ≤ firstStart) (_outgoingPaid : outgoingRequest.stage ≤ lastStart)
    (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_incomingMargin : 160 * margin ≤ (1 - u) * ratio * length *
      squaredstep)
    (_outgoingMargin : 160 * margin ≤ v * ratio * length *
      squaredstep)
    {incomingStage outgoingStage firstStage lastStage : Nat}
    (_incomingLater : comparison.leftIndex ≤ incomingStage) (_outgoingLater : comparison.rightIndex ≤ outgoingStage)
    (_firstLater : incomingRequest.stage ≤ firstStage) (_lastLater : outgoingRequest.stage ≤ lastStage)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint polygon collar next v -
        collar.inner next) ≤ bound)
    (_outerBound : Gaussian.Norm.Basic.normSq
      ((atV.readings.overlap (row polygon next)).input.sample lastStage -
        collar.inner next) ≤ bound),
    let first := (atU.readings.overlap (row polygon index)).input.sample firstStage
    let last := (atV.readings.overlap (row polygon next)).input.sample lastStage
    let endpoint := ((bank.target index).readings.overlap (row polygon index)).input.sample incomingStage
    margin < Affine.Triangle.determinant (Collar.innerPoint polygon collar index u) (collar.inner next) endpoint ∧
      margin < Affine.Triangle.determinant (collar.inner next) endpoint first ∧
        margin < Affine.Triangle.determinant (collar.inner next) (Collar.innerPoint polygon collar next v) endpoint ∧
          margin < Affine.Triangle.determinant (collar.inner next) last endpoint

/-- The original zero endpoint identifies the same outgoing secant's two scaled signed readings.

Both sample stages and the pair-specific request belong to the supplied
preparations. Only the original inner-point endpoint law and the scalar
zero-gap identity transport the retained four-side secant certificate.
-/
private theorem outgoing_secant_readings {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational)
    (secants : SecantSides polygon collar ratio length squaredstep)
    (bank : EndpointBank polygon) (next : Fin polygon.joinedReadings.length)
    {v : Fraction.Rational} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atV : Preparation polygon next v vUnit) (positive : 0 < v)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon next).parameter v -
        (BoundaryCurve.chord polygon next).parameter 0) ^ 2) ^ 2 / 2))
    {endpointStage queryStage : Nat}
    (endpointLater : request.stage ≤ endpointStage) (queryLater : request.stage ≤ queryStage) :
    let amount := v * ratio * length * squaredstep
    let endpoint := ((bank.source next).readings.overlap (row polygon next)).input.sample endpointStage
    let query := (atV.readings.overlap (row polygon next)).input.sample queryStage
    amount < 80 * Affine.Triangle.determinant
        (collar.inner next) (Collar.innerPoint polygon collar next v) endpoint ∧
      amount < 16 * Affine.Triangle.determinant (collar.inner next) query endpoint := by
  intro amount endpoint query
  have original := secants next (bank.source next) atV positive request endpointLater queryLater
  have zero : Collar.innerPoint polygon collar next 0 = collar.inner next :=
    (Collar.inner_point_eq polygon collar next 0).trans (Affine.line_zero _ _)
  have gap : (v - 0) * ratio * length * squaredstep = amount := by ring1
  exact ⟨gap.symm.trans_lt (original.2.2.1.trans_eq
      (congrArg (fun point : Canonical =>
        80 * Affine.Triangle.determinant point (Collar.innerPoint polygon collar next v) endpoint) zero)),
    gap.symm.trans_lt (original.1.trans_eq
      (congrArg (fun point : Canonical => 16 * Affine.Triangle.determinant point query endpoint) zero))⟩

/-- The original one endpoint identifies the same incoming secant's two scaled signed readings.

The retained successor equality identifies the literal inner join. The
original independent sample stages and request remain unchanged; no
outgoing endpoint sample or equivalent program replaces the reference.
-/
private theorem incoming_secant_readings {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational)
    (secants : SecantSides polygon collar ratio length squaredstep)
    (bank : EndpointBank polygon) (index next : Fin polygon.joinedReadings.length)
    (next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    {u : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1}
    (atU : Preparation polygon index u uUnit) (below : u < 1)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon index).parameter 1 -
        (BoundaryCurve.chord polygon index).parameter u) ^ 2) ^ 2 / 2))
    {queryStage endpointStage : Nat}
    (queryLater : request.stage ≤ queryStage) (endpointLater : request.stage ≤ endpointStage) :
    let amount := (1 - u) * ratio * length * squaredstep
    let query := (atU.readings.overlap (row polygon index)).input.sample queryStage
    let endpoint := ((bank.target index).readings.overlap (row polygon index)).input.sample endpointStage
    amount < 80 * Affine.Triangle.determinant
        (Collar.innerPoint polygon collar index u) (collar.inner next) endpoint ∧
      amount < 16 * Affine.Triangle.determinant (collar.inner next) endpoint query := by
  intro amount query endpoint
  have original := secants index atU (bank.target index) below request queryLater endpointLater
  have one : Collar.innerPoint polygon collar index 1 = collar.inner next :=
    ((Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)).trans
      (congrArg collar.inner next_eq.symm)
  exact ⟨original.2.2.2.trans_eq
      (congrArg (fun point : Canonical => 80 * Affine.Triangle.determinant
        (Collar.innerPoint polygon collar index u) point endpoint) one),
    original.2.1.trans_eq
      (congrArg (fun point : Canonical => 16 * Affine.Triangle.determinant point endpoint query) one)⟩

/-- An outgoing positive time gap transfers its actual signed sides to the retained incoming endpoint sample.

The original endpoint Comparison and pair-specific secant request are
supplied values. Their independent later indices are preserved. The
incoming time may equal one: no incoming secant request is required.
-/
public theorem outgoing_sides_of_comparison {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational)
    (secants : SecantSides polygon collar ratio length squaredstep) :
    OutgoingComparisonSides polygon collar ratio length squaredstep := by
  intro bank index next v vUnit atV positive request firstStart lastStart margin bound comparison requestPaid
    marginPositive boundPositive paid incomingStage outgoingStage queryStage incomingLater outgoingLater queryLater
    innerBound outerBound
  have sides := outgoing_secant_readings polygon collar ratio length squaredstep secants bank next atV positive
    request (requestPaid.trans (comparison.right_ge.trans outgoingLater)) queryLater
  exact Affine.Triangle.outgoing_sides_of_secant (collar.inner next)
    (Collar.innerPoint polygon collar next v)
    ((atV.readings.overlap (row polygon next)).input.sample queryStage)
    (((bank.target index).readings.overlap (row polygon index)).input.sample incomingStage)
    (((bank.source next).readings.overlap (row polygon next)).input.sample outgoingStage)
    marginPositive boundPositive paid innerBound outerBound (comparison.close incomingLater outgoingLater)
    sides.1 sides.2

/-- An incoming positive time gap transfers its actual signed sides to the retained outgoing endpoint sample.

The same original Comparison is read in reverse through symmetry of its
squared-distance certificate. Both selected indices stay unchanged and
no second comparison is built. The outgoing time may equal zero.
-/
public theorem incoming_sides_of_comparison {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational)
    (secants : SecantSides polygon collar ratio length squaredstep) :
    IncomingComparisonSides polygon collar ratio length squaredstep := by
  intro bank index next next_eq u uUnit atU below request firstStart lastStart margin bound comparison requestPaid
    marginPositive boundPositive paid incomingStage outgoingStage queryStage incomingLater outgoingLater queryLater
    innerBound outerBound
  have sides := incoming_secant_readings polygon collar ratio length squaredstep secants bank index next next_eq
    atU below request queryLater (requestPaid.trans (comparison.left_ge.trans incomingLater))
  exact Affine.Triangle.incoming_sides_of_secant (Collar.innerPoint polygon collar index u) (collar.inner next)
    ((atU.readings.overlap (row polygon index)).input.sample queryStage)
    (((bank.target index).readings.overlap (row polygon index)).input.sample incomingStage)
    (((bank.source next).readings.overlap (row polygon next)).input.sample outgoingStage)
    marginPositive boundPositive paid innerBound outerBound (comparison.close incomingLater outgoingLater)
    sides.1 sides.2

/-- Two positive time gaps retain four signed sides about one identical actual incoming endpoint sample.

Both pair-specific requests and the single endpoint Comparison are the
supplied original values. The same positive scalar margin is paid by
each time gap. The conclusion uses one literal endpoint sample as the
reference for both adjacent ruled fibres, without equating programs.
-/
public theorem adjacent_sides_of_comparison {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational)
    (secants : SecantSides polygon collar ratio length squaredstep) :
    AdjacentComparisonSides polygon collar ratio length squaredstep := by
  intro bank index next next_eq u v uUnit vUnit atU atV below positive incomingRequest outgoingRequest firstStart
    lastStart margin bound comparison incomingPaid outgoingPaid marginPositive boundPositive incomingMargin
    outgoingMargin incomingStage outgoingStage firstStage lastStage incomingLater outgoingLater firstLater lastLater
    innerBound outerBound
  have incoming := incoming_secant_readings polygon collar ratio length squaredstep secants bank index next next_eq
    atU below incomingRequest firstLater (incomingPaid.trans (comparison.left_ge.trans incomingLater))
  have outgoing := outgoing_secant_readings polygon collar ratio length squaredstep secants bank next atV positive
    outgoingRequest (outgoingPaid.trans (comparison.right_ge.trans outgoingLater)) lastLater
  exact Affine.Triangle.adjacent_sides_of_secants (Collar.innerPoint polygon collar index u) (collar.inner next)
    (Collar.innerPoint polygon collar next v)
    ((atU.readings.overlap (row polygon index)).input.sample firstStage)
    ((atV.readings.overlap (row polygon next)).input.sample lastStage)
    (((bank.target index).readings.overlap (row polygon index)).input.sample incomingStage)
    (((bank.source next).readings.overlap (row polygon next)).input.sample outgoingStage)
    marginPositive boundPositive incomingMargin outgoingMargin innerBound outerBound
    (comparison.close incomingLater outgoingLater) incoming.1 incoming.2 outgoing.1 outgoing.2

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
