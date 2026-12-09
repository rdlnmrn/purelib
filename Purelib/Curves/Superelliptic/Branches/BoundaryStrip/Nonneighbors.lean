module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Inputs
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Interpolation
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Cast
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Sequence.Equivalence.Centers
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-!
# Nonneighbor separation of the original offset-to-curve segments

The automatic preparation retains one collar and one boundary clearance.
Its paid offset and interpolation displacements keep the entire segment
from an original inner-edge point to its saved actual input sample within
one quarter of that same clearance from its own original boundary point.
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

/-- The same original inner-edge interpolation has its width-squared displacement bound. -/
private theorem inner_point_error_bound {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4)
    (index : Fin polygon.joinedReadings.length) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (Collar.innerPoint polygon collar index time -
        Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.1
          ((polygon.joinedReadings[index.val]'index.isLt).2.2.1 -
            (polygon.joinedReadings[index.val]'index.isLt).2.1.1) time) ≤ 4 * collar.width ^ 2 := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have endpoint (position : Fin polygon.joinedReadings.length) :
      Gaussian.Norm.Basic.normSq
        (collar.inner position - (polygon.joinedReadings[position.val]'position.isLt).2.1.1) ≤
        4 * collar.width ^ 2 := by
    have reading := congrArg (fun point : Canonical => Gaussian.Norm.Basic.normSq
      (point - (polygon.joinedReadings[position.val]'position.isLt).2.1.1)) (collar.inner_eq position)
    exact reading.trans_le
      ((Rational.Polygon.Collar.point_normSq_sub _ _ _).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct (bounded position)
          (Arithmetic.sq_nonneg_direct collar.width)).trans_eq (by ring1)))
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  have nextBound : Gaussian.Norm.Basic.normSq
      (collar.inner next - (polygon.joinedReadings[index.val]'index.isLt).2.2.1) ≤ 4 * collar.width ^ 2 :=
    (congrArg (fun point : Canonical => Gaussian.Norm.Basic.normSq (collar.inner next - point)) joined).trans_le
      (endpoint next)
  exact (congrArg (fun point : Canonical => Gaussian.Norm.Basic.normSq
    (point - Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      ((polygon.joinedReadings[index.val]'index.isLt).2.2.1 -
        (polygon.joinedReadings[index.val]'index.isLt).2.1.1) time))
      (Collar.inner_point_eq polygon collar index time)).trans_le
    (Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds _ _ _ _ (endpoint index) nextBound unit)

/-- Paid offsets and actual input samples separate the same original nonneighbor ruled segments. -/
private theorem offset_strip_ne_of_bounds {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) {path : ParameterPath overlaps requested}
    (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (bank : polygon.CornerDirections) (collar : Collar polygon bank)
    (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (directionBound : ∀ index, Gaussian.Norm.Basic.normSq (bank.get index).val ≤ 4)
    (clearance : polygon.NonneighborClearance)
    (offsetPaid : 4 * collar.width ^ 2 < clearance.val / 4)
    (interpolationPaid : (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 < clearance.val / 4)
    (first last : Fin polygon.joinedReadings.length)
    (nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation polygon first firstTime firstUnit)
    (lastPrepared : Preparation polygon last lastTime lastUnit)
    {firstStage lastStage : Nat} (firstLater : path.sampling.stage ≤ firstStage)
    (lastLater : path.sampling.stage ≤ lastStage)
    {firstStripTime lastStripTime : Fraction.Rational}
    (firstStripUnit : 0 ≤ firstStripTime ∧ firstStripTime ≤ 1)
    (lastStripUnit : 0 ≤ lastStripTime ∧ lastStripTime ≤ 1) :
    Affine.line (Collar.innerPoint polygon collar first firstTime)
        ((firstPrepared.readings.overlap (row polygon first)).input.sample firstStage -
          Collar.innerPoint polygon collar first firstTime) firstStripTime ≠
      Affine.line (Collar.innerPoint polygon collar last lastTime)
        ((lastPrepared.readings.overlap (row polygon last)).input.sample lastStage -
          Collar.innerPoint polygon collar last lastTime) lastStripTime := by
  have firstInner := (inner_point_error_bound polygon bank collar directionBound first firstUnit).trans_lt offsetPaid
  have lastInner := (inner_point_error_bound polygon bank collar directionBound last lastUnit).trans_lt offsetPaid
  exact strip_points_ne_of_nearby_sources directions pathEq polygon coefficient bounded clearance
    first last nonneighbors firstPrepared lastPrepared firstLater lastLater firstStripUnit lastStripUnit
    (Collar.innerPoint polygon collar first firstTime) (Collar.innerPoint polygon collar last lastTime)
    firstInner lastInner interpolationPaid

/-- Every pair of original nonneighbor inner-to-sample strips is disjoint.

The proposition quantifies the original bounded positions, unit edge
parameters, supplied curve preparations, independent later sample stages
and closed strip parameters. All points retain the same saved collar.
-/
@[expose] public def OffsetStripsDisjoint
    (prepared : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (first last : Fin prepared.polygon.joinedReadings.length)
    (_nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor prepared.polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor prepared.polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation prepared.polygon first firstTime firstUnit)
    (lastPrepared : Preparation prepared.polygon last lastTime lastUnit)
    {firstStage lastStage : Nat}
    (_firstLater : prepared.retainedPath.sampling.stage ≤ firstStage)
    (_lastLater : prepared.retainedPath.sampling.stage ≤ lastStage)
    {firstStripTime lastStripTime : Fraction.Rational}
    (_firstStripUnit : 0 ≤ firstStripTime ∧ firstStripTime ≤ 1)
    (_lastStripUnit : 0 ≤ lastStripTime ∧ lastStripTime ≤ 1),
    let polygon := prepared.polygon
    let collar := prepared.collar
    Affine.line (Collar.innerPoint polygon collar first firstTime)
        ((firstPrepared.readings.overlap (row polygon first)).input.sample firstStage -
          Collar.innerPoint polygon collar first firstTime) firstStripTime ≠
      Affine.line (Collar.innerPoint polygon collar last lastTime)
        ((lastPrepared.readings.overlap (row polygon last)).input.sample lastStage -
          Collar.innerPoint polygon collar last lastTime) lastStripTime

/-- Actual inner-to-curve segments at original nonneighbor positions of the saved automatic collar are disjoint.

Both preparations and independent later sample stages remain actual input
values. The retained width, bank bounds and original global clearance pay
the offset endpoint, while the same saved coefficient pays the curve
endpoint. No new path, collar, query preparation or clearance is computed.
-/
public theorem offset_strip_points_ne_of_nonneighbors
    (prepared : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    OffsetStripsDisjoint prepared := by
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit firstPrepared lastPrepared firstStage
    lastStage firstLater lastLater firstStripTime lastStripTime firstStripUnit lastStripUnit
  let localPrepared := prepared.localPreparation
  let actual := localPrepared.1.2.2.val
  let path := localPrepared.2.1.val
  let polygon := localPrepared.2.2.1
  let bank := localPrepared.2.2.2.1
  let collar := localPrepared.2.2.2.2.val
  let scales := prepared.scales
  let ratio := scales.ratio.val.val
  let coefficient := localPrepared.1.1.val
  let squaredstep := quarterRadius 1 path.sampling.depth
  let halfstep := (1 / 2 : Fraction.Rational) ^ actual.depth
  have widthEq : collar.width = ratio * halfstep := localPrepared.2.2.2.2.property.1
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps prepared.samplingPreparation.budget => value.sampling.depth)
      localPrepared.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have stepSquared : halfstep ^ 2 = squaredstep :=
    (Dyadic.half_pow_sq actual.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 actual.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have squaredstepPositive : 0 < squaredstep := quarterRadius_pos (by decide) _
  have clearanceEq : prepared.clearance.val = scales.clearance.val * squaredstep :=
    prepared.completed.2.1.property
  have ratioPaid : 16 * ratio ^ 2 < scales.clearance.val := scales.ratio.property.2
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct ratioPaid squaredstepPositive
  have offsetPaid : 4 * collar.width ^ 2 < prepared.clearance.val / 4 := by
    apply (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    calc
      (4 * collar.width ^ 2) * 4 = (16 * ratio ^ 2) * halfstep ^ 2 := by rewrite [widthEq]; ring1
      _ = (16 * ratio ^ 2) * squaredstep := congrArg (fun value => (16 * ratio ^ 2) * value) stepSquared
      _ < scales.clearance.val * squaredstep := scaled
      _ = prepared.clearance.val := clearanceEq.symm
  have interpolationPaid : (8 * coefficient + 2) * squaredstep ^ 2 < prepared.clearance.val / 4 :=
    (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
      ((show ((8 * coefficient + 2) * squaredstep ^ 2) * 4 =
        4 * (8 * coefficient + 2) * squaredstep ^ 2 by ring1).trans_lt prepared.interpolation_paid)
  exact offset_strip_ne_of_bounds (requested := prepared.samplingPreparation.budget)
    actual localPrepared.2.1.property polygon bank collar coefficient
    (fun index => localPrepared.1.coefficient_le index) localPrepared.2.2.2.2.property.2.1 prepared.clearance
    offsetPaid interpolationPaid first last nonneighbors firstPrepared lastPrepared firstLater lastLater
    firstStripUnit lastStripUnit

/-- Original retained collar values enclose their two actual strip streams below nonneighbor clearance.

The complete proposition retains both supplied preparations and their
actual stream sample readbacks. Every bound uses the saved original
width, coefficient, direction bank and independent unit parameters.
-/
private def RetainedNonneighborStripInputsNotEquivalent : Prop :=
  ∀ (sampling : ParameterSampling overlaps requested)
    (directions : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (_pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (bank : polygon.CornerDirections) (collar : Collar polygon bank)
    (coefficient : Fraction.Rational) (_bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (_directionBound : ∀ index, Gaussian.Norm.Basic.normSq (bank.get index).val ≤ 4)
    (clearance : polygon.NonneighborClearance)
    (_offsetPaid : 4 * collar.width ^ 2 < clearance.val / 4)
    (_interpolationPaid : (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 < clearance.val / 4)
    (first last : Fin polygon.joinedReadings.length)
    (_nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation polygon first firstTime firstUnit)
    (lastPrepared : Preparation polygon last lastTime lastUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (_lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (firstStream lastStream : GeometricApproximation)
    (_firstSamples : ∀ stage, firstStream.sample stage =
      Affine.line (Collar.innerPoint polygon collar first firstTime)
        ((firstPrepared.readings.overlap (row polygon first)).input.sample stage -
          Collar.innerPoint polygon collar first firstTime) firstFibre)
    (_lastSamples : ∀ stage, lastStream.sample stage =
      Affine.line (Collar.innerPoint polygon collar last lastTime)
        ((lastPrepared.readings.overlap (row polygon last)).input.sample stage -
          Collar.innerPoint polygon collar last lastTime) lastFibre),
    NamedEquivalent firstStream.toApproximation.toNamed lastStream.toApproximation.toNamed → False

/-- Equivalent original strip streams would put their two original reference centers below the paid clearance.

The original maximum-index tails make later enclosure estimates total.
The existing center-separation law consumes their original operational
comparison with no extra geometric slack or new curve-depth request.
-/
private theorem offset_strip_inputs_not_equivalent_of_bounds :
    RetainedNonneighborStripInputsNotEquivalent (overlaps := overlaps) (requested := requested) := by
  intro sampling directions path pathEq polygon bank collar coefficient bounded directionBound clearance
    offsetPaid interpolationPaid first last nonneighbors firstTime lastTime firstUnit lastUnit
    firstPrepared lastPrepared firstFibre lastFibre firstFibreUnit lastFibreUnit
    firstStream lastStream firstSamples lastSamples same
  let floor := path.sampling.stage
  let allowance := max (4 * collar.width ^ 2) ((8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2)
  have allowancePaid : allowance < clearance.val / 4 := Basic.max_lt offsetPaid interpolationPaid
  have totalPaid : 2 * (allowance + allowance) < clearance.val :=
    (show 2 * (allowance + allowance) = allowance * 4 by ring1).trans_lt
      ((Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp allowancePaid)
  let reference (position : Fin polygon.joinedReadings.length) (time : Fraction.Rational) :=
    Affine.line (polygon.joinedReadings[position.val]'position.isLt).2.1.1
      ((polygon.joinedReadings[position.val]'position.isLt).2.2.1 -
        (polygon.joinedReadings[position.val]'position.isLt).2.1.1) time
  have enclosure (position : Fin polygon.joinedReadings.length)
      {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
      (prepared : Preparation polygon position time unit)
      (fibre : Fraction.Rational) (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
      (stream : GeometricApproximation)
      (samples : ∀ stage, stream.sample stage =
        Affine.line (Collar.innerPoint polygon collar position time)
          ((prepared.readings.overlap (row polygon position)).input.sample stage -
            Collar.innerPoint polygon collar position time) fibre) :
      ∀ stage, Gaussian.Norm.Basic.normSq
        ((stream.tail floor).toApproximation.sample stage - reference position time) ≤ allowance := by
    intro stage
    let actual := max floor stage
    let inner := Collar.innerPoint polygon collar position time
    let sample := (prepared.readings.overlap (row polygon position)).input.sample actual
    have later : path.sampling.stage ≤ actual := Data.Nat.Order.le_max_left _ _
    have innerBound : Gaussian.Norm.Basic.normSq (inner - reference position time) ≤ allowance :=
      (inner_point_error_bound polygon bank collar directionBound position unit).trans (Basic.le_max_left _ _)
    have interpolation := Preparation.interpolation_error_bound
      (sampling := sampling) directions (path := path) pathEq (polygon := polygon)
      (index := position) (time := time) (unit := unit) prepared coefficient bounded later
    have sampleBound : Gaussian.Norm.Basic.normSq (sample - reference position time) ≤ allowance :=
      (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (interpolation.trans (Basic.le_max_right _ _))
    have paired := Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds
      inner sample (reference position time) (reference position time) innerBound sampleBound fibreUnit
    have constant := congrArg
      (fun point : Canonical => Gaussian.Norm.Basic.normSq (Affine.line inner (sample - inner) fibre - point))
      (Affine.Segment.line_self (reference position time) fibre)
    have scalarBound : Gaussian.Norm.Basic.normSq
        (Affine.line inner (sample - inner) fibre - reference position time) ≤ allowance :=
      constant.symm.trans_le paired
    have original :=
      (GeometricApproximation.toApproximation_sample (stream.tail floor) stage).trans
        ((GeometricApproximation.tail_sample stream floor stage).trans (samples actual))
    exact (congrArg (fun point : Canonical => Gaussian.Norm.Basic.normSq
      (point - reference position time)) original).trans_le scalarBound
  let equivalent := GeometricApproximation.equivalent_of_named firstStream lastStream same
  let tails := (firstStream.tail_equivalent floor).symm.trans
    (equivalent.trans (lastStream.tail_equivalent floor))
  have centers := Approximation.Gaussian.Sequence.Equivalence.Centers.separation_le tails
    (reference first firstTime) (reference last lastTime) allowance allowance
    (enclosure first firstPrepared firstFibre firstFibreUnit firstStream firstSamples)
    (enclosure last lastPrepared lastFibre lastFibreUnit lastStream lastSamples)
  have lower := clearance.property.2 first last nonneighbors firstTime lastTime firstUnit lastUnit
  exact (centers.trans_lt totalPaid).not_ge lower

namespace Preparation

/-- The two original quarter-clearance payments bound the same combined tube error strictly below clearance. -/
private theorem nonneighbor_tube_error_lt {offset interpolation clearance : Fraction.Rational}
    (offsetPaid : offset < clearance / 4) (interpolationPaid : interpolation < clearance / 4) :
    2 * (max offset interpolation + offset) < clearance := by
  have sum := Arithmetic.add_lt_add_direct (Basic.max_lt offsetPaid interpolationPaid) offsetPaid
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct
    (show (0 : Fraction.Rational) < 2 by decide) sum
  have total : 2 * (clearance / 4 + clearance / 4) = clearance :=
    (show 2 * (clearance / 4 + clearance / 4) = (clearance / 4) * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact scaled.trans_eq total

/-- Paid original tube bounds give a fixed squared-distance floor from a strip point to every nonneighbor inner edge.

Only the source has an actual packet preparation and a sample stage.
The same original offset and interpolation budgets bound the two tube
errors; their strict quadrance gap pays one capped rational distance floor
without a target preparation, upper reference bound or new stage request.
-/
private theorem offset_strip_inner_distance_of_bounds {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) {path : ParameterPath overlaps requested}
    (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (bank : polygon.CornerDirections) (collar : Collar polygon bank)
    (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (directionBound : ∀ index, Gaussian.Norm.Basic.normSq (bank.get index).val ≤ 4)
    (clearance : polygon.NonneighborClearance)
    (offsetPaid : 4 * collar.width ^ 2 < clearance.val / 4)
    (interpolationPaid : (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 < clearance.val / 4)
    (first last : Fin polygon.joinedReadings.length)
    (nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation polygon first time unit)
    {stage : Nat} (later : path.sampling.stage ≤ stage)
    {fibre targetTime : Fraction.Rational} (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1) :
    let offsetError := 4 * collar.width ^ 2
    let interpolationError := (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2
    let upper := 2 * (max offsetError interpolationError + offsetError)
    min 1 (Gaussian.Norm.Stability.normGapDistanceSq clearance.val upper (2 + 3 * upper)) ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (Collar.innerPoint polygon collar first time)
          ((prepared.readings.overlap (row polygon first)).input.sample stage -
            Collar.innerPoint polygon collar first time) fibre -
          Collar.innerPoint polygon collar last targetTime) := by
  let offsetError := 4 * collar.width ^ 2
  let interpolationError := (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2
  let allowance := max offsetError interpolationError
  let upper := 2 * (allowance + offsetError)
  let firstReference := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
    ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
      (polygon.joinedReadings[first.val]'first.isLt).2.1.1) time
  let lastReference := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
    ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) targetTime
  let source := Collar.innerPoint polygon collar first time
  let sample := (prepared.readings.overlap (row polygon first)).input.sample stage
  let point := Affine.line source (sample - source) fibre
  let target := Collar.innerPoint polygon collar last targetTime
  have sourceNear : Gaussian.Norm.Basic.normSq (source - firstReference) ≤ allowance :=
    (inner_point_error_bound polygon bank collar directionBound first unit).trans (Basic.le_max_left _ _)
  have targetNear : Gaussian.Norm.Basic.normSq (target - lastReference) ≤ offsetError :=
    inner_point_error_bound polygon bank collar directionBound last targetUnit
  have interpolation := interpolation_error_bound directions pathEq prepared coefficient bounded later
  have sampleNear : Gaussian.Norm.Basic.normSq (sample - firstReference) ≤ allowance :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (interpolation.trans (Basic.le_max_right _ _))
  have pointDifference : point - firstReference =
      Affine.line (source - firstReference) ((sample - firstReference) - (source - firstReference)) fibre := by
    change Affine.line source (sample - source) fibre - firstReference = _
    unfold Affine.line
    ring1
  have pointNear : Gaussian.Norm.Basic.normSq (point - firstReference) ≤ allowance :=
    (congrArg Gaussian.Norm.Basic.normSq pointDifference).trans_le
      (Affine.Segment.normSq_line_le_of_endpoint_bounds _ _ sourceNear sampleNear fibreUnit)
  have pointNearReverse : Gaussian.Norm.Basic.normSq (firstReference - point) ≤ allowance :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le pointNear
  let error := (firstReference - point) + (target - lastReference)
  have errorBound : Gaussian.Norm.Basic.normSq error ≤ upper :=
    (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct pointNearReverse targetNear)
        (show (0 : Fraction.Rational) ≤ 2 by decide))
  have lower := clearance.property.2 first last nonneighbors time targetTime unit targetUnit
  have gap : upper < clearance.val := nonneighbor_tube_error_lt offsetPaid interpolationPaid
  have distance := Gaussian.Norm.Stability.normGapDistanceSq_capped_le
    (firstReference - lastReference) error gap lower errorBound
  have difference : (firstReference - lastReference) - error = point - target := by
    dsimp only [error]
    ring1
  exact distance.trans_eq (congrArg Gaussian.Norm.Basic.normSq difference)

/-- One positive squared-distance floor separates every later saved strip sample from every nonneighbor inner edge.

The same path stage works for all source and target positions, actual
source preparations, unit target parameters and closed unit fibres. The
floor is chosen before those queries from the retained original clearance,
offset and interpolation bounds; no target preparation is supplied.
-/
@[expose] public def StripInputNonneighborDistanceBound
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∃ distanceSq : Fraction.Rational, 0 < distanceSq ∧
    ∀ (first : Fin G.polygon.joinedReadings.length)
      {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
      (prepared : Preparation G.polygon first time unit)
      (stage : Nat) (_later : G.retainedPath.sampling.stage ≤ stage)
      (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
      (stream : GeometricApproximation) (_same : stream = stripInput G prepared fibre)
      (last : Fin G.polygon.joinedReadings.length)
      (_nonneighbors : first ≠ last ∧
        Successor.cyclicSuccessor G.polygon.joinedReadings_pos first ≠ last ∧
          Successor.cyclicSuccessor G.polygon.joinedReadings_pos last ≠ first)
      (targetTime : Fraction.Rational) (_targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1),
      distanceSq ≤ Gaussian.Norm.Basic.normSq
        (stream.sample stage -
          Collar.innerPoint G.polygon G.collar last targetTime)

/-- The original paid tube bounds give one fixed positive floor for all nonneighbor inner-edge distances.

The explicit witness is the capped norm-gap floor between the original
reference clearance and twice the sum of the original source and target
tube errors. Every source sample uses the same saved path stage, and all
width, coefficient, directions and clearance values remain retained.
-/
public theorem exists_stripInput_inner_distance_of_nonneighbors
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputNonneighborDistanceBound G := by
  let localPrepared := G.localPreparation
  let actual := localPrepared.1.2.2.val
  let path := localPrepared.2.1.val
  let polygon := localPrepared.2.2.1
  let bank := localPrepared.2.2.2.1
  let collar := localPrepared.2.2.2.2.val
  let scales := G.scales
  let ratio := scales.ratio.val.val
  let coefficient := localPrepared.1.1.val
  let squaredstep := quarterRadius 1 path.sampling.depth
  let halfstep := (1 / 2 : Fraction.Rational) ^ actual.depth
  have widthEq : collar.width = ratio * halfstep := localPrepared.2.2.2.2.property.1
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.sampling.depth)
      localPrepared.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have stepSquared : halfstep ^ 2 = squaredstep :=
    (Dyadic.half_pow_sq actual.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 actual.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have squaredstepPositive : 0 < squaredstep := quarterRadius_pos (by decide) _
  have clearanceEq : G.clearance.val = scales.clearance.val * squaredstep :=
    G.completed.2.1.property
  have ratioPaid : 16 * ratio ^ 2 < scales.clearance.val := scales.ratio.property.2
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct ratioPaid squaredstepPositive
  have offsetPaid : 4 * collar.width ^ 2 < G.clearance.val / 4 := by
    apply (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    calc
      (4 * collar.width ^ 2) * 4 = (16 * ratio ^ 2) * halfstep ^ 2 := by rewrite [widthEq]; ring1
      _ = (16 * ratio ^ 2) * squaredstep := congrArg (fun value => (16 * ratio ^ 2) * value) stepSquared
      _ < scales.clearance.val * squaredstep := scaled
      _ = G.clearance.val := clearanceEq.symm
  have interpolationPaid : (8 * coefficient + 2) * squaredstep ^ 2 < G.clearance.val / 4 :=
    (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
      ((show ((8 * coefficient + 2) * squaredstep ^ 2) * 4 =
        4 * (8 * coefficient + 2) * squaredstep ^ 2 by ring1).trans_lt G.interpolation_paid)
  let offsetError := 4 * collar.width ^ 2
  let interpolationError := (8 * coefficient + 2) * squaredstep ^ 2
  let allowance := max offsetError interpolationError
  let upper := 2 * (allowance + offsetError)
  let distanceSq := min 1 (Gaussian.Norm.Stability.normGapDistanceSq G.clearance.val upper (2 + 3 * upper))
  have offsetNonnegative : 0 ≤ offsetError := Arithmetic.mul_nonneg_direct
    (show (0 : Fraction.Rational) ≤ 4 by decide) (Arithmetic.sq_nonneg_direct collar.width)
  have allowanceNonnegative : 0 ≤ allowance := offsetNonnegative.trans (Basic.le_max_left _ _)
  have upperNonnegative : 0 ≤ upper := Arithmetic.mul_nonneg_direct
    (show (0 : Fraction.Rational) ≤ 2 by decide)
    ((show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct allowanceNonnegative offsetNonnegative))
  have totalNonnegative : 0 ≤ 2 + 3 * upper :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (show (0 : Fraction.Rational) ≤ 2 by decide)
        (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 3 by decide) upperNonnegative))
  have gap : upper < G.clearance.val := nonneighbor_tube_error_lt offsetPaid interpolationPaid
  have distancePositive : 0 < distanceSq := Basic.lt_min (by decide)
    (Gaussian.Norm.Stability.normGapDistanceSq_positive gap totalNonnegative)
  refine ⟨distanceSq, distancePositive, ?_⟩
  intro first time unit prepared stage later fibre fibreUnit stream same last nonneighbors targetTime targetUnit
  have scalar := offset_strip_inner_distance_of_bounds (requested := G.samplingPreparation.budget)
    actual localPrepared.2.1.property polygon bank collar coefficient
    (fun row => localPrepared.1.coefficient_le row) localPrepared.2.2.2.2.property.2.1 G.clearance
    offsetPaid interpolationPaid first last nonneighbors prepared later fibreUnit targetUnit
  have sample := (congrArg (fun value : GeometricApproximation => value.sample stage) same).trans
    (stripInput_sample G prepared fibre stage)
  exact scalar.trans_eq (congrArg
    (fun point : Canonical => Gaussian.Norm.Basic.normSq
      (point - Collar.innerPoint polygon collar last targetTime)) sample.symm)

/-- Every saved later strip sample misses all original nonneighbor inner edges at their unit parameters.

The retained path stage is one common floor for all target occurrences,
unit target parameters and closed unit fibre parameters. Only the supplied
source preparation and actual saved strip stream occur in the interface.
-/
@[expose] public def StripInputAvoidsNonneighbors
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (first : Fin G.polygon.joinedReadings.length)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon first time unit)
    (stage : Nat) (_later : G.retainedPath.sampling.stage ≤ stage)
    (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (stream : GeometricApproximation) (_same : stream = stripInput G prepared fibre)
    (last : Fin G.polygon.joinedReadings.length)
    (_nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor G.polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor G.polygon.joinedReadings_pos last ≠ first)
    (targetTime : Fraction.Rational) (_targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1),
    stream.sample stage ≠
      Collar.innerPoint G.polygon G.collar last targetTime

/-- The same saved path stage separates every original nonneighbor inner edge from all closed saved strip fibres.

The original retained proportional width and interpolation payment put
both endpoints of each source fibre within one quarter of the original
nonneighbor clearance. The target inner edge has its own original offset
bound, without a target preparation, input stream or sample identity.
-/
public theorem stripInput_ne_innerPoint_of_nonneighbors
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputAvoidsNonneighbors G := by
  refine Exists.elim
    (exists_stripInput_inner_distance_of_nonneighbors G) ?_
  intro distanceSq retainedBounds
  have positive := retainedBounds.1
  have lower := retainedBounds.2
  intro first time unit prepared stage later fibre fibreUnit stream same last nonneighbors targetTime targetUnit
  have bound := lower first prepared stage later fibre fibreUnit stream same last nonneighbors targetTime targetUnit
  intro meeting
  have reading := congrArg
    (fun point : Canonical => Gaussian.Norm.Basic.normSq
      (point - Collar.innerPoint G.polygon G.collar last targetTime)) meeting
  have zero : Gaussian.Norm.Basic.normSq
      (stream.sample stage -
        Collar.innerPoint G.polygon G.collar last targetTime) = 0 :=
    reading.trans ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_self _)).trans
      Gaussian.Norm.Basic.normSq_zero)
  exact positive.2 (bound.trans_eq zero)

/-- Original strip programs at nonneighbor occurrences exclude named operational equivalence.

The proposition retains two independent supplied preparations at their
bounded original occurrences and unit edge parameters. Both complete
closed fibre parameters remain independent on the same saved collar.
-/
@[expose] public def NonneighborStripInputsNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (first last : Fin G.polygon.joinedReadings.length)
    (_nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor G.polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor G.polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation G.polygon first firstTime firstUnit)
    (lastPrepared : Preparation G.polygon last lastTime lastUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (_lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1),
    NamedEquivalent (stripInput G firstPrepared firstFibre).toApproximation.toNamed
      (stripInput G lastPrepared lastFibre).toApproximation.toNamed → False

/-- The original paid collar separates actual nonneighbor strip programs operationally.

The saved width and interpolation coefficient give one common enclosure
allowance, strictly below one quarter of the original boundary clearance.
Original strip readbacks and maximum-index tails retain the same supplied
input programs. Their original center-comparison law excludes equivalence
without a stronger depth target, second collar or finished certificate.
-/
public theorem stripInput_not_equivalent_of_nonneighbors
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : NonneighborStripInputsNotEquivalent G := by
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit firstPrepared lastPrepared
    firstFibre lastFibre firstFibreUnit lastFibreUnit
  let localPrepared := G.localPreparation
  let actual := localPrepared.1.2.2.val
  let path := localPrepared.2.1.val
  let polygon := localPrepared.2.2.1
  let bank := localPrepared.2.2.2.1
  let collar := localPrepared.2.2.2.2.val
  let scales := G.scales
  let ratio := scales.ratio.val.val
  let coefficient := localPrepared.1.1.val
  let squaredstep := quarterRadius 1 path.sampling.depth
  let halfstep := (1 / 2 : Fraction.Rational) ^ actual.depth
  have widthEq : collar.width = ratio * halfstep := localPrepared.2.2.2.2.property.1
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.sampling.depth)
      localPrepared.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have stepSquared : halfstep ^ 2 = squaredstep :=
    (Dyadic.half_pow_sq actual.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 actual.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have squaredstepPositive : 0 < squaredstep := quarterRadius_pos (by decide) _
  have clearanceEq : G.clearance.val = scales.clearance.val * squaredstep := G.completed.2.1.property
  have ratioPaid : 16 * ratio ^ 2 < scales.clearance.val := scales.ratio.property.2
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct ratioPaid squaredstepPositive
  have offsetPaid : 4 * collar.width ^ 2 < G.clearance.val / 4 := by
    apply (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    calc
      (4 * collar.width ^ 2) * 4 = (16 * ratio ^ 2) * halfstep ^ 2 := by rewrite [widthEq]; ring1
      _ = (16 * ratio ^ 2) * squaredstep := congrArg (fun value => (16 * ratio ^ 2) * value) stepSquared
      _ < scales.clearance.val * squaredstep := scaled
      _ = G.clearance.val := clearanceEq.symm
  have interpolationPaid : (8 * coefficient + 2) * squaredstep ^ 2 < G.clearance.val / 4 :=
    (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
      ((show ((8 * coefficient + 2) * squaredstep ^ 2) * 4 =
        4 * (8 * coefficient + 2) * squaredstep ^ 2 by ring1).trans_lt G.interpolation_paid)
  exact offset_strip_inputs_not_equivalent_of_bounds (requested := G.samplingPreparation.budget)
    G.samplingPreparation.sampling actual path localPrepared.2.1.property polygon bank collar coefficient
    (fun index => localPrepared.1.coefficient_le index) localPrepared.2.2.2.2.property.2.1 G.clearance
    offsetPaid interpolationPaid first last nonneighbors firstPrepared lastPrepared firstFibre lastFibre
    firstFibreUnit lastFibreUnit (stripInput G firstPrepared firstFibre) (stripInput G lastPrepared lastFibre)
    (stripInput_sample G firstPrepared firstFibre) (stripInput_sample G lastPrepared lastFibre)

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
