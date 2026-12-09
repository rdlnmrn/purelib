module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Interpolation
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Curves.Superelliptic.Branches.Polygon.Interpolation
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Collar.Strip
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-!
# Signed secants on the original curved collar strip

Retained side and chord comparisons give the four signed margins
at original synchronized samples. These margins separate the two
fibres of the same retained edge.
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

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
