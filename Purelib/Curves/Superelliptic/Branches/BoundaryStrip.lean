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
public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Curves.Superelliptic.Branches.Polygon.Interpolation
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Collar.Strip
import Purelib.Geometry.Rational.Affine.Triangle.Comparison

/-!
# Ordered-fibre separation on the original collar strip

The original synchronized input samples and signed margins exclude
operational equivalence between fibres at ordered edge times.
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

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

/-- The actual joined interpolation and secant constants obey the generic strip compatibility bound. -/
private theorem joined_secant_coefficients {coefficient : Fraction.Rational}
    (nonnegative : 0 ≤ coefficient) :
    4 ≤ 2 * coefficient + 4 ∧ 0 ≤ 8 * coefficient + 2 ∧
      0 ≤ 2 * (coefficient + (8 * coefficient + 2)) ∧
        2 * (coefficient + (8 * coefficient + 2)) ≤
          (2 * coefficient + 4) * (8 * coefficient + 2) := by
  have scaledTwo := Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 2 by decide) nonnegative
  have scaledEight := Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 8 by decide) nonnegative
  have movementLower : 4 ≤ 2 * coefficient + 4 :=
    (show (4 : Fraction.Rational) = 0 + 4 by ring1).trans_le
      (Arithmetic.add_le_add_right_direct scaledTwo 4)
  have interpolationNonnegative : 0 ≤ 8 * coefficient + 2 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct scaledEight (show (0 : Fraction.Rational) ≤ 2 by decide))
  have secantNonnegative : 0 ≤ 2 * (coefficient + (8 * coefficient + 2)) :=
    Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 2 by decide)
      ((show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct nonnegative interpolationNonnegative))
  have quadraticNonnegative : 0 ≤ 16 * coefficient ^ 2 := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le
    (Arithmetic.sq_nonneg_direct coefficient)
  have linearNonnegative : 0 ≤ 18 * coefficient := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 18) (by decide)).le nonnegative
  have differenceNonnegative : 0 ≤ 16 * coefficient ^ 2 + 18 * coefficient + 4 :=
    (show (0 : Fraction.Rational) = (0 + 0) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct quadraticNonnegative linearNonnegative)
        (show (0 : Fraction.Rational) ≤ 4 by decide))
  refine ⟨movementLower, interpolationNonnegative, secantNonnegative, ?_⟩
  apply Arithmetic.le_of_sub_nonneg_direct
  exact differenceNonnegative.trans_eq (by ring1)

section

variable {sampling : ParameterSampling overlaps requested}
  (directions : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
  (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
  (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)

include pathEq bounded in
/-- Scalar row and time identities transport both supplied original banks through the original secant estimates. -/
private theorem secant_bounds_of_times
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) (row : Fin cycle.edges.length) (rowEq : row = entry.1.1)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (ordered : last ≤ first)
    {firstReadingTime lastReadingTime : Fraction.Rational}
    {firstInside : 0 ≤ firstReadingTime ∧ firstReadingTime ≤ 1}
    {lastInside : 0 ≤ lastReadingTime ∧ lastReadingTime ≤ 1}
    (firstReadings : overlaps.At firstReadingTime firstInside) (lastReadings : overlaps.At lastReadingTime lastInside)
    (firstTimeEq : firstReadingTime = (path.chords[position.val]'position.isLt).parameter first)
    (lastTimeEq : lastReadingTime = (path.chords[position.val]'position.isLt).parameter last)
    {firstRequestTime lastRequestTime : Fraction.Rational}
    (firstRequestEq : firstRequestTime = (path.chords[position.val]'position.isLt).parameter first)
    (lastRequestEq : lastRequestTime = (path.chords[position.val]'position.isLt).parameter last)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      (((firstRequestTime - lastRequestTime) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    let occurrence := boundary.occurrence (cycle.source row).position
    let source := (lastReadings.overlap row).input.sample lastStage
    let target := (firstReadings.overlap row).input.sample firstStage
    Gaussian.Norm.Basic.normSq (target - source) ≤
        (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) *
          (first - last) ^ 2 * quarterRadius 1 path.sampling.depth ∧
      Gaussian.Norm.Basic.normSq
        (target - source - Affine.line 0 (entry.2.2.1 - entry.2.1.1) (first - last)) ≤
        2 * (coefficient + (8 * coefficient + 2)) * (first - last) ^ 2 *
          (quarterRadius 1 path.sampling.depth) ^ 2 := by
  cases firstTimeEq
  cases lastTimeEq
  cases firstRequestEq
  cases lastRequestEq
  cases rowEq
  exact ⟨path.curve_secant_movement_bound (path.chords[position.val]'position.isLt)
      (List.getElem_mem position.isLt) entry.1.1 firstUnit lastUnit firstReadings lastReadings request
        firstLater lastLater,
    Polygon.joinedReadings_secant_error_bound directions path pathEq polygon coefficient bounded
      member positionEq firstUnit lastUnit ordered firstReadings lastReadings request firstLater lastLater⟩

end

/-- Retained sampling, path and collar values satisfy their four signed secant margins.

The proposition quantifies the original owners, exact scalar readbacks,
quantitative bank bounds and physical payment, followed by both supplied
curve preparations and their common pair-specific sample request.
-/
private def RetainedSecantSides : Prop :=
  ∀ (sampling : ParameterSampling overlaps requested)
    (initial directions : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (_pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (bank : polygon.CornerDirections) (collar : Collar polygon bank)
    (coefficient length ratio step squaredstep : Fraction.Rational)
    (_coefficientNonnegative : 0 ≤ coefficient) (_bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (_lengthPositive : 0 < length)
    (_lengthEq : length = min 1
      (((overlaps.cap.neighborhoods.separation higher).margin * initial.stepBound / sampling.lipschitz) / 4))
    (_ratioPositive : 0 < ratio) (_ratioBound : ratio ≤ length / 80)
    (_stepEq : step = (1 / 2 : Fraction.Rational) ^ directions.depth)
    (_squaredstepEq : squaredstep = quarterRadius 1 path.sampling.depth)
    (_widthEq : collar.width = ratio * step)
    (_directionBounds : Collar.DirectionBounds sampling initial directions.depth polygon bank)
    (_paid : 64 * (2 * coefficient + 4) * (8 * coefficient + 2) * squaredstep < (ratio * length) ^ 2)
    (index : Fin polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation polygon index u uUnit) (atT : Preparation polygon index t tUnit) (_ordered : u < t)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon index).parameter t -
        (BoundaryCurve.chord polygon index).parameter u) ^ 2) ^ 2 / 2))
    {uStage tStage : Nat} (_uLater : request.stage ≤ uStage) (_tLater : request.stage ≤ tStage),
    let margin := (t - u) * ratio * length * squaredstep
    let source := (atU.readings.overlap (row polygon index)).input.sample uStage
    let target := (atT.readings.overlap (row polygon index)).input.sample tStage
    let innerSource := Collar.innerPoint polygon collar index u
    let innerTarget := Collar.innerPoint polygon collar index t
    margin < 16 * Triangle.determinant innerSource target source ∧
      margin < 16 * Triangle.determinant innerTarget target source ∧
        margin < 80 * Triangle.determinant innerSource innerTarget source ∧
          margin < 80 * Triangle.determinant innerSource innerTarget target

/-- Original retained path and collar values give four signed margins at independently supplied boundary samples.

The original sampling, both direction preparations, path, polygon, bank
and collar are value arguments. Scalar readbacks retain their exact
length floor, dyadic step, width and physical payment. Every estimate
uses those supplied owners and the same pair-specific sample request.
-/
private theorem secant_sides_of_retained :
    RetainedSecantSides (overlaps := overlaps) (requested := requested) := by
  intro sampling initial directions path pathEq polygon bank collar coefficient length ratio step squaredstep
    coefficientNonnegative bounded lengthPositive lengthEq ratioPositive ratioBound stepEq squaredstepEq widthEq
    directionBounds paid index u t uUnit tUnit atU atT ordered request uStage tStage uLater tLater
  let movement := 2 * coefficient + 4
  let interpolation := 8 * coefficient + 2
  let secant := 2 * (coefficient + interpolation)
  let gap := t - u
  let margin := gap * ratio * length * squaredstep
  let entry := polygon.joinedReadings[index.val]'index.isLt
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let first := entry.2.1.1
  let last := entry.2.2.1
  let firstDirection := (bank.get index).val
  let lastDirection := (bank.get next).val
  let source := (atU.readings.overlap (row polygon index)).input.sample uStage
  let target := (atT.readings.overlap (row polygon index)).input.sample tStage
  have lengthBound : length ≤ 1 := lengthEq.trans_le (Basic.min_le_left _ _)
  have ratioPaid : 80 * ratio ≤ length :=
    (show 80 * ratio = ratio * 80 by ring1).trans_le
      ((Field.le_div_iff_pos (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide))).mp ratioBound)
  have stepPositive : 0 < step :=
    (Arithmetic.pow_pos_direct (by decide : (0 : Fraction.Rational) < 1 / 2) directions.depth).trans_eq stepEq.symm
  have pathDepth : path.sampling.depth = directions.depth :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq).trans
      (directions.refineSeams.path_depth.trans directions.refineSeams_depth)
  have stepSquared : step ^ 2 = squaredstep :=
    (congrArg (fun value : Fraction.Rational => value ^ 2) stepEq).trans
      ((Dyadic.half_pow_sq directions.depth).trans
        (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 directions.depth).symm).trans
          ((congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm).trans squaredstepEq.symm)))
  have squaredstepNonnegative : 0 ≤ squaredstep :=
    (quarterRadius_nonneg (by decide) path.sampling.depth).trans_eq squaredstepEq.symm
  have firstBound : Gaussian.Norm.Basic.normSq firstDirection ≤ 4 := directionBounds.1 index
  have lastBound : Gaussian.Norm.Basic.normSq lastDirection ≤ 4 := directionBounds.1 next
  have joined : last = (polygon.joinedReadings[next.val]'next.isLt).2.1.1 :=
    congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  have firstFloor : length * step / 4 ≤ Rational.Polygon.Collar.projection first last firstDirection :=
    ((congrArg₂ (fun floor halfstep : Fraction.Rational => floor * halfstep / 4) lengthEq stepEq).trans_le
      (directionBounds.2 index).1).trans_eq
        (congrArg (fun point => Rational.Polygon.Collar.projection first point firstDirection) joined.symm)
  have lastFloor : length * step / 4 ≤ Rational.Polygon.Collar.projection first last lastDirection :=
    ((congrArg₂ (fun floor halfstep : Fraction.Rational => floor * halfstep / 4) lengthEq stepEq).trans_le
      (directionBounds.2 index).2).trans_eq
        (congrArg (fun point => Rational.Polygon.Collar.projection first point lastDirection) joined.symm)
  have firstProjection : length * step ≤ 4 * Rational.Polygon.Collar.projection first last firstDirection :=
    ((Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp firstFloor).trans_eq (by ring1)
  have lastProjection : length * step ≤ 4 * Rational.Polygon.Collar.projection first last lastDirection :=
    ((Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp lastFloor).trans_eq (by ring1)
  have innerReading (time : Fraction.Rational) : Collar.innerPoint polygon collar index time =
      Affine.line (Rational.Polygon.Collar.point first firstDirection (ratio * step))
        (Rational.Polygon.Collar.point last lastDirection (ratio * step) -
          Rational.Polygon.Collar.point first firstDirection (ratio * step)) time := by
    have firstEq : collar.inner index = Rational.Polygon.Collar.point first firstDirection (ratio * step) :=
      (collar.inner_eq index).trans
        (congrArg (fun width : Fraction.Rational => Rational.Polygon.Collar.point first firstDirection width) widthEq)
    have lastEq : collar.inner next = Rational.Polygon.Collar.point
        (polygon.joinedReadings[next.val]'next.isLt).2.1.1 lastDirection (ratio * step) :=
      (collar.inner_eq next).trans
        (congrArg (fun width : Fraction.Rational => Rational.Polygon.Collar.point
          (polygon.joinedReadings[next.val]'next.isLt).2.1.1 lastDirection width) widthEq)
    have lastReading : collar.inner next = Rational.Polygon.Collar.point last lastDirection (ratio * step) :=
      lastEq.trans
        (congrArg (fun point => Rational.Polygon.Collar.point point lastDirection (ratio * step)) joined.symm)
    exact (Collar.inner_point_eq polygon collar index time).trans
      (congrArg₂ (fun source target : Canonical => Affine.line source (target - source) time) firstEq lastReading)
  have residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage <
      (quarterRadius 1 path.sampling.depth) ^ 2 :=
    Eq.mp (congrArg (fun value : ParameterPath overlaps requested =>
      quarterRadius 1 value.sampling.stage + quarterRadius 1 value.sampling.stage <
        (quarterRadius 1 value.sampling.depth) ^ 2) pathEq.symm) directions.refineSeams.path_residual_paid
  have seam : path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2 :=
    ((congrArg (fun value : ParameterPath overlaps requested => value.seamAccuracy)
      pathEq).trans directions.refineSeams.path_seamAccuracy).trans_le
        (directions.refineSeams_accuracy_le.trans_eq
          (congrArg (fun depth => (quarterRadius 1 depth) ^ 2) pathDepth.symm))
  have edgeBound : Gaussian.Norm.Basic.normSq (last - first) ≤ movement * squaredstep :=
    (Polygon.joined_edge_upper directions polygon coefficientNonnegative bounded residual.le seam
      (List.getElem_mem index.isLt)).trans_eq (congrArg (fun value => movement * value) squaredstepEq.symm)
  have constants := joined_secant_coefficients coefficientNonnegative
  have movementLower : 4 ≤ movement := constants.1
  have movementNonnegative : 0 ≤ movement := (show (0 : Fraction.Rational) ≤ 4 by decide).trans movementLower
  have interpolationNonnegative : 0 ≤ interpolation := constants.2.1
  have secantNonnegative : 0 ≤ secant := constants.2.2.1
  have secantBound : secant ≤ movement * interpolation := constants.2.2.2
  have extraNonnegative : 0 ≤ coefficient + 3 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct coefficientNonnegative (show (0 : Fraction.Rational) ≤ 3 by decide))
  have factorBound : coefficient + 1 ≤ movement :=
    Arithmetic.le_of_sub_nonneg_direct (extraNonnegative.trans_eq (by ring1))
  have positionEq : entry.1.2 = some (position polygon index) :=
    (congrArg Prod.snd (segment_eq polygon index)).symm.trans (position_eq polygon index)
  have timeEq (time : Fraction.Rational) : BoundaryCurve.parameter polygon index time =
      (path.chords[(position polygon index).val]'(position polygon index).isLt).parameter time := by
    have read (selected : Segment path) {selectedPosition : Fin path.chords.length}
        (selectedEq : selected.2 = some selectedPosition) :
        selected.parameter time = (path.chords[selectedPosition.val]'selectedPosition.isLt).parameter time := by
      rcases selected with ⟨selectedRow, payload⟩
      cases selectedEq
      rfl
    exact (parameter_segment polygon index time).trans
      (read (segment polygon index) (position_eq polygon index))
  have requestTimeEq (time : Fraction.Rational) : (BoundaryCurve.chord polygon index).parameter time =
      (path.chords[(position polygon index).val]'(position polygon index).isLt).parameter time := by
    have original : (BoundaryCurve.chord polygon index).parameter time =
        BoundaryCurve.parameter polygon index time := by
      unfold ParameterChord.parameter
      exact (parameter_read polygon index time).symm
    exact original.trans (timeEq time)
  have secantBounds := secant_bounds_of_times directions path pathEq polygon coefficient bounded
    (List.getElem_mem index.isLt) positionEq (row polygon index) (row_eq polygon index)
    tUnit uUnit ordered.le atT.readings atU.readings (timeEq t) (timeEq u)
    (requestTimeEq t) (requestTimeEq u) request tLater uLater
  have occurrenceBound :=
    (movement_le_coefficient_add_one directions coefficientNonnegative bounded (row polygon index)).trans factorBound
  have movementBound : Gaussian.Norm.Basic.normSq (target - source) ≤ movement * gap ^ 2 * squaredstep :=
    (secantBounds.1.trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct occurrenceBound (Arithmetic.sq_nonneg_direct gap))
        (squaredstepNonnegative.trans_eq squaredstepEq))).trans_eq
          (congrArg (fun value => movement * gap ^ 2 * value) squaredstepEq.symm)
  have sourceError : Gaussian.Norm.Basic.normSq (source - Affine.line first (last - first) u) ≤
      interpolation * squaredstep ^ 2 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      (Preparation.interpolation_error_bound directions pathEq atU coefficient bounded
        (request.lower.trans uLater))).trans_eq
          (congrArg (fun value => interpolation * value ^ 2) squaredstepEq.symm)
  have targetError : Gaussian.Norm.Basic.normSq (target - Affine.line first (last - first) t) ≤
      interpolation * squaredstep ^ 2 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      (Preparation.interpolation_error_bound directions pathEq atT coefficient bounded
        (request.lower.trans tLater))).trans_eq
          (congrArg (fun value => interpolation * value ^ 2) squaredstepEq.symm)
  have relativeBound : Gaussian.Norm.Basic.normSq
      (target - source - Affine.line 0 (last - first) gap) ≤ secant * gap ^ 2 * squaredstep ^ 2 :=
    secantBounds.2.trans_eq (congrArg (fun value => secant * gap ^ 2 * value ^ 2) squaredstepEq.symm)
  have gapPositive : 0 < gap := Arithmetic.sub_pos_direct ordered
  have outerSource := Rational.Polygon.Collar.outer_secant_margin first last firstDirection lastDirection source target
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid gapPositive uUnit
    firstProjection lastProjection firstBound lastBound movementNonnegative secantNonnegative secantBound
    movementBound sourceError relativeBound paid
  have outerTarget := Rational.Polygon.Collar.outer_secant_margin_at_target first last
    firstDirection lastDirection source target
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid gapPositive tUnit
    firstProjection lastProjection firstBound lastBound movementNonnegative secantNonnegative secantBound
    movementBound targetError relativeBound paid
  have innerSource := Rational.Polygon.Collar.inner_edge_margin first last firstDirection lastDirection source
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid uUnit
    firstProjection lastProjection firstBound lastBound movementLower interpolationNonnegative
    edgeBound sourceError paid
  have innerTarget := Rational.Polygon.Collar.inner_edge_margin first last firstDirection lastDirection target
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid tUnit
    firstProjection lastProjection firstBound lastBound movementLower interpolationNonnegative
    edgeBound targetError paid
  have sourceSide := Rational.Polygon.Collar.inner_secant_margin first last firstDirection lastDirection source
    (time := u) gapPositive innerSource
  have targetSide := Rational.Polygon.Collar.inner_secant_margin first last firstDirection lastDirection target
    (time := u) gapPositive innerTarget
  have endpointTime : u + gap = t := by dsimp only [gap]; ring1
  let firstOffset := Rational.Polygon.Collar.point first firstDirection (ratio * step)
  let lastOffset := Rational.Polygon.Collar.point last lastDirection (ratio * step)
  have sourceReading : Affine.line firstOffset (lastOffset - firstOffset) u =
      Collar.innerPoint polygon collar index u := (innerReading u).symm
  have targetReading : Affine.line firstOffset (lastOffset - firstOffset) t =
      Collar.innerPoint polygon collar index t := (innerReading t).symm
  have endpointReading : Affine.line firstOffset (lastOffset - firstOffset) (u + gap) =
      Collar.innerPoint polygon collar index t :=
    (congrArg (fun time : Fraction.Rational => Affine.line firstOffset (lastOffset - firstOffset) time)
      endpointTime).trans targetReading
  have outerSourceReading := congrArg
    (fun point : Canonical => 16 * Triangle.determinant point target source) sourceReading
  have outerTargetReading := congrArg
    (fun point : Canonical => 16 * Triangle.determinant point target source) targetReading
  have sourceSideReading := congrArg₂
    (fun firstPoint lastPoint : Canonical => 80 * Triangle.determinant firstPoint lastPoint source)
      sourceReading endpointReading
  have targetSideReading := congrArg₂
    (fun firstPoint lastPoint : Canonical => 80 * Triangle.determinant firstPoint lastPoint target)
      sourceReading endpointReading
  have marginEq : margin = gap * (ratio * length * squaredstep) := by ring1
  exact ⟨outerSource.trans_eq outerSourceReading, outerTarget.trans_eq outerTargetReading,
    marginEq.trans_lt (sourceSide.trans_eq sourceSideReading),
    marginEq.trans_lt (targetSide.trans_eq targetSideReading)⟩

namespace Preparation

/-- Original ordered boundary samples have four signed margins against their retained inner edge.

The supplied polygon, collar and three original scalar factors retain
the actual path stage and left-associated secant payment. Every bounded
occurrence, ordered pair of unit times, supplied preparation and independent
later sample stage uses that same pair-specific chord request.
-/
@[expose] public def SecantSides {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (ratio length squaredstep : Fraction.Rational) : Prop :=
  ∀ (index : Fin polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation polygon index u uUnit) (atT : Preparation polygon index t tUnit) (_ordered : u < t)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((BoundaryCurve.chord polygon index).parameter t -
        (BoundaryCurve.chord polygon index).parameter u) ^ 2) ^ 2 / 2))
    {uStage tStage : Nat} (_uLater : request.stage ≤ uStage) (_tLater : request.stage ≤ tStage),
    let margin := (t - u) * ratio * length * squaredstep
    let source := (atU.readings.overlap (row polygon index)).input.sample uStage
    let target := (atT.readings.overlap (row polygon index)).input.sample tStage
    let innerSource := Collar.innerPoint polygon collar index u
    let innerTarget := Collar.innerPoint polygon collar index t
    margin < 16 * Triangle.determinant innerSource target source ∧
      margin < 16 * Triangle.determinant innerTarget target source ∧
        margin < 80 * Triangle.determinant innerSource innerTarget source ∧
          margin < 80 * Triangle.determinant innerSource innerTarget target

/-- Two independently supplied original boundary readings have four signed secant margins
against the same retained inner edge.

The original automatic collar supplies its saved coefficient, direction
bank, proportional width and physical payment. One pair-specific chord
request supplies the precision of both independent later samples. No
path, packet bank, direction bank or collar is prepared again.
-/
public theorem secant_sides
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    SecantSides (requested := G.samplingPreparation.budget)
      G.polygon G.collar
      G.scales.ratio.val.val G.scales.length.val
      (quarterRadius 1 G.retainedPath.sampling.depth) := by
  intro index u t uUnit tUnit atU atT ordered request uStage tStage uLater tLater
  let seed := G.samplingPreparation
  let localPrepared := G.localPreparation
  let selected := localPrepared.1
  let actual := selected.2.2.val
  let retained := localPrepared.2.1
  let path := retained.val
  let polygon := localPrepared.2.2.1
  let bank := localPrepared.2.2.2.1
  let collar := localPrepared.2.2.2.2.val
  let scales := G.scales
  let coefficient := selected.1.val
  let length := scales.length.val
  let ratio := scales.ratio.val.val
  let step := (1 / 2 : Fraction.Rational) ^ actual.depth
  let squaredstep := quarterRadius 1 path.sampling.depth
  have coefficientNonnegative : 0 ≤ coefficient := selected.1.property.1.le
  have bounded (row : Fin cycle.edges.length) : actual.coefficient row ≤ coefficient :=
    selected.coefficient_le row
  have lengthPositive : 0 < length := scales.length.property.1
  have lengthEq : length = min 1
      (((overlaps.cap.neighborhoods.separation higher).margin * G.initial.stepBound / seed.sampling.lipschitz) / 4) :=
    scales.length.property.2.trans (Collar.lengthFloor_eq overlaps seed.sampling G.initial)
  have ratioPositive : 0 < ratio := scales.ratio.val.property.1
  have ratioBound : ratio ≤ length / 80 :=
    scales.ratio.property.1.trans_le
      (Collar.widthRatio_bounds lengthPositive scales.clearance.property.1).2.1
  have widthEq : collar.width = ratio * step := localPrepared.2.2.2.2.property.1
  have directionBounds := localPrepared.2.2.2.2.property.2
  have paid : 64 * (2 * coefficient + 4) * (8 * coefficient + 2) * squaredstep < (ratio * length) ^ 2 :=
    G.completed.2.2.property.2.2.2.2
  exact secant_sides_of_retained (requested := seed.budget) seed.sampling G.initial actual
    path retained.property polygon bank collar coefficient length ratio step squaredstep
    coefficientNonnegative bounded lengthPositive lengthEq ratioPositive ratioBound rfl rfl widthEq directionBounds
    paid index atU atT ordered request uLater tLater

end Preparation

end

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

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

end

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

namespace Preparation

/-- Both original sample fibres at every ordered pair of edge parameters are injective.

The proposition retains the supplied preparations, original chord request
and independent later sample stages. Each fibre joins its actual saved
inner point to its own sample; no equality of independent samples is assumed.
-/
@[expose] public def FibresInjective
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (index : Fin G.polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atT : Preparation G.polygon index t tUnit) (_ordered : u < t)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter t -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    {uStage tStage : Nat} (_uLater : request.stage ≤ uStage) (_tLater : request.stage ≤ tStage),
    let polygon := G.polygon
    let collar := G.collar
    let source := (atU.readings.overlap (row polygon index)).input.sample uStage
    let target := (atT.readings.overlap (row polygon index)).input.sample tStage
    let innerSource := Collar.innerPoint polygon collar index u
    let innerTarget := Collar.innerPoint polygon collar index t
    Function.Injective (Affine.line innerSource (source - innerSource)) ∧
      Function.Injective (Affine.line innerTarget (target - innerTarget))

/-- Each fixed actual sample at either endpoint of an ordered original secant determines an injective ruled fibre.

Both preparations and independent later sample stages are the supplied
values. The original signed inner-side margins exclude a zero direction;
the owned affine-line law then identifies fibre parameters. Distinct
preparations or independent samples at the same time are not identified.
-/
public theorem fibres_injective
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    FibresInjective G := by
  intro index u t uUnit tUnit atU atT ordered request uStage tStage uLater tLater
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let source := (atU.readings.overlap (row polygon index)).input.sample uStage
  let target := (atT.readings.overlap (row polygon index)).input.sample tStage
  let innerSource := Collar.innerPoint polygon collar index u
  let innerTarget := Collar.innerPoint polygon collar index t
  let margin := (t - u) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  have marginNonnegative : 0 ≤ margin := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct ordered.le) scales.ratio.val.property.1.le)
      scales.length.property.1.le) (quarterRadius_nonneg (by decide) _)
  have sides := secant_sides G index atU atT ordered request uLater tLater
  have sourcePositive : 0 < 80 * Triangle.determinant innerSource innerTarget source :=
    marginNonnegative.trans_lt sides.2.2.1
  have targetPositive : 0 < 80 * Triangle.determinant innerSource innerTarget target :=
    marginNonnegative.trans_lt sides.2.2.2
  have sourceNonzero : source - innerSource ≠ 0 := by
    intro zero
    have same := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    have degenerate : 80 * Triangle.determinant innerSource innerTarget source = 0 := by
      rewrite [same]
      simp only [-eq_self, -iff_self, Triangle.determinant]
      ring1
    exact sourcePositive.ne' degenerate
  have targetNonzero : target - innerTarget ≠ 0 := by
    intro zero
    have same := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    have degenerate : 80 * Triangle.determinant innerSource innerTarget target = 0 := by
      rewrite [same]
      simp only [-eq_self, -iff_self, Triangle.determinant]
      ring1
    exact targetPositive.ne' degenerate
  exact ⟨Affine.line_injective innerSource (source - innerSource) sourceNonzero,
    Affine.line_injective innerTarget (target - innerTarget) targetNonzero⟩

/-- Original strip input programs at ordered edge times are operationally distinct.

Both supplied preparations retain the same original pair-specific request.
The source fibre parameter is arbitrary, while the target parameter lies
on its closed unit fibre. The conclusion excludes a named equivalence
between these two original synchronized strip streams.
-/
@[expose] public def StripInputsNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (index : Fin G.polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atT : Preparation G.polygon index t tUnit) (_ordered : u < t)
    (_request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter t -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    (uFibre tFibre : Fraction.Rational) (_targetUnit : 0 ≤ tFibre ∧ tFibre ≤ 1),
    NamedEquivalent (stripInput G atU uFibre).toApproximation.toNamed
      (stripInput G atT tFibre).toApproximation.toNamed → False

/-- Strip input programs at two ordered original times are operationally distinct.

The same pair-specific request controls independent samples of both actual
preparations. Their signed margins and the original first input's cached
magnitude give one positive distance floor. A hypothetical named
equivalence compares the original synchronized strip streams below that
floor, contradicting their retained scalar sample bounds. The source
fibre parameter is arbitrary; the target lies on its closed unit fibre.
-/
public theorem stripInput_not_equivalent_of_lt
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputsNotEquivalent G := by
  intro index u t uUnit tUnit atU atT ordered request uFibre tFibre targetUnit
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let innerSource := Collar.innerPoint polygon collar index u
  let innerTarget := Collar.innerPoint polygon collar index t
  let input := (atU.readings.overlap (row polygon index)).input
  let margin := (t - u) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  let normalAllowance := 2 * (input.centerBound + Gaussian.Norm.Basic.normSq innerSource)
  let bound := normalAllowance + 1
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) scales.ratio.val.property.1)
      scales.length.property.1) (quarterRadius_pos (by decide) _)
  have allowanceNonnegative : 0 ≤ normalAllowance := Arithmetic.mul_nonneg_direct
    (show (0 : Fraction.Rational) ≤ 2 by decide)
    ((show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct input.centerBound_nonneg (Gaussian.Norm.Basic.normSq_nonneg innerSource)))
  have boundPositive : 0 < bound := Arithmetic.add_pos_of_nonneg_of_pos_direct allowanceNonnegative (by decide)
  have allowanceBound : normalAllowance ≤ bound :=
    (show normalAllowance = normalAllowance + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl normalAllowance) (show (0 : Fraction.Rational) ≤ 1 by decide))
  have scalePositive : (0 : Fraction.Rational) < 80 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)
  let floor := margin ^ 2 / ((80 : Fraction.Rational) ^ 2 * bound)
  have floorPositive : 0 < floor := Field.div_pos_direct (Arithmetic.pow_pos_direct marginPositive 2)
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scalePositive 2) boundPositive)
  let firstStream := stripInput G atU uFibre
  let lastStream := stripInput G atT tFibre
  intro same
  let equivalent := GeometricApproximation.equivalent_of_named firstStream lastStream same
  let comparison := equivalent.compare request.stage request.stage floor floorPositive
  let source := input.sample comparison.leftIndex
  let target := (atT.readings.overlap (row polygon index)).input.sample comparison.rightIndex
  have sourceBound : Gaussian.Norm.Basic.normSq (source - innerSource) ≤ bound :=
    ((Gaussian.Norm.Bounds.normSq_sub_le_two source innerSource).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (input.sample_bounded comparison.leftIndex)
          (Basic.le_refl (Gaussian.Norm.Basic.normSq innerSource))) (show (0 : Fraction.Rational) ≤ 2 by decide))).trans
      allowanceBound
  have sides := secant_sides G index atU atT ordered request comparison.left_ge comparison.right_ge
  have outerPositive : 0 < Triangle.determinant innerSource target source :=
    Arithmetic.pos_of_mul_pos_right_direct (marginPositive.trans sides.1) (show (0 : Fraction.Rational) ≤ 16 by decide)
  have outerMargin : margin ≤ 80 * Triangle.determinant innerSource target source := sides.1.le.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 16) (n := 80) (by decide)) outerPositive.le)
  have lower := Rational.Polygon.Collar.ruled_fibres_distance_lower innerSource innerTarget source target
    (sourceTime := uFibre) (targetTime := tFibre) marginPositive.le scalePositive boundPositive
    sides.2.2.1.le outerMargin sourceBound targetUnit
  have close := comparison.close (Nat.le_refl _) (Nat.le_refl _)
  have firstSample : firstStream.toApproximation.sample comparison.leftIndex =
      Affine.line innerSource (source - innerSource) uFibre :=
    (GeometricApproximation.toApproximation_sample firstStream comparison.leftIndex).trans
      (stripInput_sample G atU uFibre comparison.leftIndex)
  have lastSample : lastStream.toApproximation.sample comparison.rightIndex =
      Affine.line innerTarget (target - innerTarget) tFibre :=
    (GeometricApproximation.toApproximation_sample lastStream comparison.rightIndex).trans
      (stripInput_sample G atT tFibre comparison.rightIndex)
  have samples := congrArg₂ (fun first last : Canonical => Gaussian.Norm.Basic.normSq (first - last))
    firstSample lastSample
  have scalarClose := samples.symm.trans_lt close
  have reverseClose := (Gaussian.Norm.Bounds.normSq_sub_symm
    (Affine.line innerTarget (target - innerTarget) tFibre)
    (Affine.line innerSource (source - innerSource) uFibre)).trans_lt scalarClose
  exact reverseClose.not_ge lower

end Preparation

end

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
