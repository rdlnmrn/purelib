module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Angular
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Loop
public import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentCut
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Discover
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockChord
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Zip
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Directed tangent chords on the original implicit contact word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open ContactLoop (portCut portCut_add portCut_eq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn.Path (CoordinateBound Cover HalfPlane coordinate value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (segment coordinate_real coordinate_imaginary)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- Join the two original retained endpoint tangents in their directed order. -/
@[expose] public def contactTangentEdge (piece : ContactPiece cell depth) : PolynomialEdge :=
  segment coordinatePolynomial (clipTangent level (piece.port false).tag) (clipTangent level (piece.port true).tag)

/-- The original tangent edge is the affine segment between its two retained rays. -/
public theorem contactTangentEdge_eq_raySegment (piece : ContactPiece cell depth) :
    contactTangentEdge piece = Comparison.raySegment
      (⟨(clipTangent level (piece.port false).tag).re, (clipTangent level (piece.port false).tag).im⟩ :
        Pair Rational 1)
      ⟨(clipTangent level (piece.port true).tag).re, (clipTangent level (piece.port true).tag).im⟩ := (rfl)

/-- Read both coordinates of the original tangent chord at the same affine parameter. -/
public theorem contactTangentEdge_read (piece : ContactPiece cell depth) (time : Rational) :
    let first := clipTangent level (piece.port false).tag
    let last := clipTangent level (piece.port true).tag
    (contactTangentEdge piece).realPart.eval time = (1 - time) * first.re + time * last.re ∧
      (contactTangentEdge piece).imagPart.eval time = (1 - time) * first.im + time * last.im := by
  dsimp only [contactTangentEdge]
  rw [coordinate_real, coordinate_imaginary]
  constructor <;> ring1

/-- Keep the original signed coordinate lower bound as a whole-interval certificate. -/
private def ofOrientedFloor {edge : PolynomialEdge} {interval : Bounds}
    (imaginary increasing : Bool) (floor : Rational) (positive : 0 < floor)
    (bound : ∀ time, interval.Contains time →
      floor ≤ orientedValue increasing ((coordinate edge imaginary).eval time)) :
    CoordinateBound edge interval imaginary := by
  by_cases exactSign : increasing = true
  · refine .lower floor positive ?_
    intro time inside
    have known := bound time inside
    rwa [orientedValue, ite_eq_left exactSign] at known
  · refine .upper floor positive ?_
    intro time inside
    have known := bound time inside
    rw [orientedValue, ite_eq_right exactSign] at known
    have same : (coordinate edge imaginary).eval time = -(-(coordinate edge imaginary).eval time) := (neg_neg _).symm
    exact same.trans_le (Arithmetic.neg_le_neg_direct known)

/-- Choose the geometric imaginary coordinate exactly for the vertical axis. -/
private def imaginaryPort : Axis → Bool
  | .x => false
  | .y => true

/-- Adopt an original whole-edge floor in its actual selected coordinate. -/
private def ofAxisFloor {edge : PolynomialEdge} {interval : Bounds} (imaginary forward : Bool)
    (floor : Rational) (positive : 0 < floor)
    (bounded : ∀ time, interval.Contains time →
      floor ≤ orientedValue forward ((coordinate edge imaginary).eval time)) : HalfPlane edge interval :=
  match imaginary with
  | false => .realBound (ofOrientedFloor false forward floor positive bounded)
  | true => .imaginaryBound (ofOrientedFloor true forward floor positive bounded)

/-- The original floor selects the actual cut formula without evaluating its geometric proof. -/
private theorem ofAxisFloor_crossings {edge : PolynomialEdge} {interval : Bounds} (imaginary forward : Bool)
    (floor : Rational) (positive : 0 < floor)
    (bounded : ∀ time, interval.Contains time →
      floor ≤ orientedValue forward ((coordinate edge imaginary).eval time)) :
    (ofAxisFloor imaginary forward floor positive bounded).crossings =
      (if imaginary then 0 else Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
        (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
        (Sign.ofCoordinate (edge.imagPart.eval interval.upper))) := by
  cases imaginary <;> rfl

/-- The same selected physical coordinate reads the polynomial value before applying the signed clock. -/
private theorem affine_coordinate_read (pivot : Axis) (edge : PolynomialEdge) (time : Rational) :
    pivot.other.read ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ =
      (coordinate edge (imaginaryPort pivot.other)).eval time := by
  cases pivot <;> rfl

/-- The original admitted entry derivative covers the entire tangent chord in one strict half-plane.

Both endpoint tags come from the same original retained port brackets.
The bound keeps the active transverse coordinate, its sign and its
exact derivative floor, including stationary tangent chords.
-/
public def contactTangentCover (piece : ContactPiece cell depth) :
    Cover (contactTangentEdge piece) ⟨0, 1, by decide +kernel⟩ := by
  let edge := contactTangentEdge piece
  let floor := (piece.portDerivativeRange false).lower
  have position (leaving : Bool) : cell.sample.box.Contains (piece.port leaving).tag :=
    piece.port_point_inside leaving (piece.port leaving).midpoint_inside
  have admitted (time : Rational) (inside : (⟨0, 1, by decide +kernel⟩ : Bounds).Contains time) :
      floor ≤ contactTangentComponent piece ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ := by
    have exactRead := contactTangentEdge_read piece time
    dsimp only at exactRead
    change floor ≤ contactTangentComponent piece
      ⟨(contactTangentEdge piece).realPart.eval time, (contactTangentEdge piece).imagPart.eval time⟩
    rw [exactRead.1, exactRead.2]
    exact contactTangentComponent_interpolate piece _ _ (position false) (position true) time inside.1 inside.2
  let axis := imaginaryPort (piece.port false).axis.other
  have reads (time : Rational) :
      contactTangentComponent piece ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ =
        orientedValue piece.forwardClock ((coordinate edge axis).eval time) :=
    congrArg (orientedValue piece.forwardClock) (affine_coordinate_read (piece.port false).axis edge time)
  exact .cell (ofAxisFloor axis piece.forwardClock floor (piece.port_regular false)
    (fun time inside => (admitted time inside).trans_eq (reads time)))

/-- The original signed coordinate commutes with taking a directed difference. -/
private theorem oriented_sub (forward : Bool) (last first : Rational) :
    orientedValue forward (last - first) = orientedValue forward last - orientedValue forward first := by
  cases forward
  · change -(last - first) = -last - -first
    ring1
  · rfl

/-- A signed original coordinate reads the actual difference of the two endpoint coordinates. -/
public theorem displacement_component (axis : Axis) (forward : Bool) (first last : Canonical) :
    orientedValue forward (axis.read (last - first)) =
      orientedValue forward (axis.read last) - orientedValue forward (axis.read first) := by
  have read : axis.read (last - first) = axis.read last - axis.read first := by
    cases axis
    · exact Purelib.Data.Gaussian.Basic.sub_re last first
    · exact Purelib.Data.Gaussian.Basic.sub_im last first
  rw [read, oriented_sub]

/-- The actual original spatial chord lies in the same strict half-plane as both boundary tangents.

The coordinate selects the original signed transverse clock. Exact exit
placement and derivative clearance use the same admitted piece and its
retained bracket, including when the actual clipped meet is irrational.
-/
public theorem contactChordComponent_pos (piece : ContactPiece cell depth) (placed : (piece.port true).Placed) :
    0 < contactTangentComponent piece ((piece.port true).tag - (piece.port false).tag) := by
  let axis := (piece.port false).axis.other
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  change 0 < orientedValue piece.forwardClock (axis.read (last - first))
  rw [displacement_component]
  exact Arithmetic.sub_pos_direct (piece.portChord_forward placed)

/-- Rotation of the original gradient reads its normalized pivot derivative in the signed port clock. -/
private theorem signed_port_gradient (axis : Axis) (rising : Bool) (x y : Rational) :
    orientedValue (match axis with | .x => rising | .y => !rising) (axis.other.read ⟨-y, x⟩) =
      orientedValue rising (match axis with | .x => x | .y => y) := by
  cases axis
  · rfl
  · cases rising
    · rfl
    · change -(-y) = y
      exact neg_neg y

/-- The two directed chords and original tangent lie in one strict transverse half-plane.

The adjacent ports must carry the same signed axis. Their actual wall
points and advancing coordinate comparisons are supplied independently
of any literal equality of the original bracket representations.
-/
private theorem portHalfPlane {nextCell : ClipCell level source} {nextDepth : Nat}
    (first : ContactPiece cell depth) (last : ContactPiece nextCell nextDepth)
    (axes : (first.port true).axis = (last.port false).axis)
    (rises : (first.port true).rising = (last.port false).rising)
    (before shared after : Canonical)
    (inside : cell.sample.box.Contains shared)
    (entering : orientedValue first.outgoingClock ((first.port true).axis.other.read before) <
      orientedValue first.outgoingClock ((first.port true).axis.other.read shared))
    (leaving : orientedValue last.forwardClock ((last.port false).axis.other.read shared) <
      orientedValue last.forwardClock ((last.port false).axis.other.read after)) :
    let side := (first.port true).axis.other
    let across (direction : Canonical) := orientedValue (first.port true).upper (side.read direction)
    0 < across (shared - before) ∧ 0 < across (clipTangent level shared) ∧ 0 < across (after - shared) := by
  dsimp only
  rw [← first.outgoingClock_eq_upper]
  let side := (first.port true).axis.other
  let across (direction : Canonical) := orientedValue first.outgoingClock (side.read direction)
  have jump (before after : Canonical) :
      across (after - before) = across after - across before :=
    displacement_component side first.outgoingClock before after
  have firstChord : 0 < across (shared - before) := by
    rw [jump]
    exact Arithmetic.sub_pos_direct entering
  have sameClock := first.seamClock_eq_of_direction last axes rises
  have lastClock (tag : Canonical) :
      across tag = orientedValue last.forwardClock ((last.port false).axis.other.read tag) := by
    dsimp only [across, side]
    rw [sameClock.1, sameClock.2]
  have lastChord : 0 < across (after - shared) := by
    rw [jump, lastClock, lastClock]
    exact Arithmetic.sub_pos_direct leaving
  have nonzero := (first.port_regular true).trans_le (first.port_derivative_inside true inside).1
  have derivative : across (clipTangent level shared) =
      orientedValue (first.port true).rising (clipDerivative level (first.port true).axis shared) := by
    let port := first.port true
    have exactRate := signed_port_gradient port.axis port.rising
      (clipDerivative level .x shared) (clipDerivative level .y shared)
    have coordinate : (match port.axis with
        | .x => clipDerivative level .x shared
        | .y => clipDerivative level .y shared) = clipDerivative level port.axis shared := by
      cases port.axis <;> rfl
    dsimp only [across, ContactPiece.outgoingClock, side, clipTangent]
    exact exactRate.trans (congrArg (orientedValue port.rising) coordinate)
  exact ⟨firstChord, nonzero.trans_eq derivative.symm, lastChord⟩

/-- At the same original sewn port, both spatial chords and the common tangent lie in one strict half-plane.

The half-plane uses the outward side of the departing leaf. The matching
key gives the literal same tag, original pivot and orientation on the
entering leaf. Both chords and the level tangent advance across that side.
-/
public theorem contactSharedPort_halfPlane {nextCell : ClipCell level source} {nextDepth : Nat}
    (first : ContactPiece cell depth) (last : ContactPiece nextCell nextDepth)
    (same : (first.port true).key = (last.port false).key)
    (firstPlaced : ContactWord.Placed ⟨cell, first⟩) (lastPlaced : (last.port true).Placed) :
    let side := (first.port true).axis.other
    let across (direction : Canonical) := orientedValue (first.port true).upper (side.read direction)
    (first.port true).tag = (last.port false).tag ∧
      0 < across ((first.port true).tag - (first.port false).tag) ∧
      0 < across (clipTangent level (first.port true).tag) ∧
      0 < across ((last.port true).tag - (last.port false).tag) := by
  have joined := (first.port true).tag_eq_of_key_eq (last.port false) same
  have oriented := (first.port true).direction_eq_of_key_eq (last.port false) same
  have inside := first.port_point_inside true (first.port true).midpoint_inside
  have leaving := last.portChord_forward lastPlaced
  rw [← joined] at leaving
  dsimp only
  have positive := portHalfPlane first last oriented.1 oriented.2 _ _ _ inside
    (first.portChord_outgoing firstPlaced) leaving
  exact ⟨joined, positive.1, positive.2.1, joined ▸ positive.2.2⟩

/-- Both affine side velocities and the original tangent advance across the actual chosen shared face.

The incoming and outgoing endpoint parameters remain strictly inside
their original transverse faces. The common coordinate is retained in
the departing original root bracket even when the two brackets differ.
-/
public theorem contactSharedPoint_halfPlane {nextCell : ClipCell level source} {nextDepth : Nat}
    (first : ContactPiece cell depth) (last : ContactPiece nextCell nextDepth)
    (entry seam exit : Rational)
    (axes : (first.port true).axis = (last.port false).axis)
    (rises : (first.port true).rising = (last.port false).rising)
    (joined : (first.port true).point seam = (last.port false).point seam)
    (rooted : (first.port true).bracket.interval.Contains seam)
    (entryStrict : (axisSpan (first.port false).axis cell.sample.box).lower < entry ∧
      entry < (axisSpan (first.port false).axis cell.sample.box).upper)
    (seamStrict : (axisSpan (first.port true).axis cell.sample.box).lower < seam ∧
      seam < (axisSpan (first.port true).axis cell.sample.box).upper)
    (exitStrict : (axisSpan (last.port true).axis nextCell.sample.box).lower < exit ∧
      exit < (axisSpan (last.port true).axis nextCell.sample.box).upper) :
    let side := (first.port true).axis.other
    let across (direction : Canonical) := orientedValue (first.port true).upper (side.read direction)
    0 < across ((first.port true).point seam - (first.port false).point entry) ∧
      0 < across (clipTangent level ((first.port true).point seam)) ∧
      0 < across ((last.port true).point exit - (last.port false).point seam) := by
  have advance := last.portChord_forwardAt seam exit exitStrict
  rw [← joined] at advance
  have paid := portHalfPlane first last axes rises _ _ _ (first.port_point_inside true rooted)
    (first.portChord_outgoingAt entry seam entryStrict seamStrict) advance
  exact ⟨paid.1, paid.2.1, joined ▸ paid.2.2⟩

/-- Affine interpolation reads its first original coordinate at zero. -/
private theorem affine_start (first last : Rational) :
    ((1 : Rational) - 0) * first + 0 * last = first := by ring1

/-- Affine interpolation reads its last original coordinate at one. -/
private theorem affine_finish (first last : Rational) :
    ((1 : Rational) - 1) * first + 1 * last = last := by ring1

/-- Two scalar polynomial readings determine the value in the chosen quadratic carrier. -/
private theorem pair_read (edge : PolynomialEdge) (parameter time real imaginary : Rational)
    (first : edge.realPart.eval time = real) (last : edge.imagPart.eval time = imaginary) :
    value edge parameter time = ⟨real, imaginary⟩ :=
  Pair.ext first last

/-- Read the two original entry coordinates before attaching their quadratic carrier. -/
private theorem tangentStartCoordinates (piece : ContactPiece cell depth) :
    let first := clipTangent level (piece.port false).tag
    let edge := contactTangentEdge piece
    edge.realPart.eval 0 = first.re ∧ edge.imagPart.eval 0 = first.im := by
  let first := clipTangent level (piece.port false).tag
  let last := clipTangent level (piece.port true).tag
  have coordinates := contactTangentEdge_read piece 0
  exact ⟨coordinates.1.trans (affine_start first.re last.re),
    coordinates.2.trans (affine_start first.im last.im)⟩

/-- Read the two original exit coordinates before attaching their quadratic carrier. -/
private theorem tangentFinishCoordinates (piece : ContactPiece cell depth) :
    let last := clipTangent level (piece.port true).tag
    let edge := contactTangentEdge piece
    edge.realPart.eval 1 = last.re ∧ edge.imagPart.eval 1 = last.im := by
  let first := clipTangent level (piece.port false).tag
  let last := clipTangent level (piece.port true).tag
  have coordinates := contactTangentEdge_read piece 1
  exact ⟨coordinates.1.trans (affine_finish first.re last.re),
    coordinates.2.trans (affine_finish first.im last.im)⟩

/-- The initial chord value is the original tangent at the retained entry port. -/
public theorem contactTangentEdge_start (piece : ContactPiece cell depth) (parameter : Rational) :
    let tangent := clipTangent level (piece.port false).tag
    value (contactTangentEdge piece) parameter 0 = ⟨tangent.re, tangent.im⟩ :=
  let first := clipTangent level (piece.port false).tag
  let coordinates := tangentStartCoordinates piece
  pair_read (contactTangentEdge piece) parameter 0 first.re first.im coordinates.1 coordinates.2

/-- The terminal chord value is the original tangent at the retained exit port. -/
public theorem contactTangentEdge_finish (piece : ContactPiece cell depth) (parameter : Rational) :
    let tangent := clipTangent level (piece.port true).tag
    value (contactTangentEdge piece) parameter 1 = ⟨tangent.re, tangent.im⟩ :=
  let last := clipTangent level (piece.port true).tag
  let coordinates := tangentFinishCoordinates piece
  pair_read (contactTangentEdge piece) parameter 1 last.re last.im coordinates.1 coordinates.2

/-- Reduce the cut formula on an abstract polynomial edge using its exact endpoint coordinates. -/
private theorem cut_of_endpoint_values (edge : PolynomialEdge) (axis : Axis) (first last : Canonical)
    (initialReal : edge.realPart.eval 0 = first.re)
    (initialImaginary : edge.imagPart.eval 0 = first.im) (terminalImaginary : edge.imagPart.eval 1 = last.im) :
    (if imaginaryPort axis then 0 else Cut.crossing (Sign.ofCoordinate (edge.realPart.eval 0)) .zero
      (Sign.ofCoordinate (edge.imagPart.eval 0)) (Sign.ofCoordinate (edge.imagPart.eval 1))) =
        portCut axis first last := by
  cases axis
  · change Cut.crossing _ .zero _ _ = Cut.crossing _ .zero _ _
    rw [initialReal, initialImaginary, terminalImaginary]
  · rfl

/-- An affine ray connector retains the smaller signed coordinate floor of its two endpoints. -/
private theorem affine_oriented_lower (axis : Axis) (forward : Bool) (first last : Canonical)
    (floor time : Rational) (low : 0 ≤ time) (high : time ≤ 1)
    (firstBound : floor ≤ orientedValue forward (axis.read first))
    (lastBound : floor ≤ orientedValue forward (axis.read last)) :
    let edge := Comparison.raySegment (⟨first.re, first.im⟩ : Pair Rational 1) ⟨last.re, last.im⟩
    floor ≤ orientedValue forward ((coordinate edge (imaginaryPort axis)).eval time) := by
  let edge := Comparison.raySegment (⟨first.re, first.im⟩ : Pair Rational 1) ⟨last.re, last.im⟩
  have exactRead : (coordinate edge (imaginaryPort axis)).eval time =
      (1 - time) * axis.read first + time * axis.read last := by
    cases axis
    · change edge.realPart.eval time = (1 - time) * first.re + time * last.re
      have init := coordinate_real first last time
      change edge.realPart.eval time = first.re + time * (last.re - first.re) at init
      rw [init]
      ring1
    · change edge.imagPart.eval time = (1 - time) * first.im + time * last.im
      have init := coordinate_imaginary first last time
      change edge.imagPart.eval time = first.im + time * (last.im - first.im) at init
      rw [init]
      ring1
  change floor ≤ orientedValue forward ((coordinate edge (imaginaryPort axis)).eval time)
  rw [exactRead]
  have signed : orientedValue forward ((1 - time) * axis.read first + time * axis.read last) =
      (1 - time) * orientedValue forward (axis.read first) + time * orientedValue forward (axis.read last) := by
    cases forward
    · change -((1 - time) * axis.read first + time * axis.read last) =
        (1 - time) * (-axis.read first) + time * (-axis.read last)
      ring1
    · rfl
  rw [signed]
  exact (show floor = (1 - time) * floor + time * floor by ring1).trans_le
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound (Arithmetic.sub_nonneg_direct high))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound low))

/-- Adopt the affine connector covered by the certified port half-plane and keep its original cut.

The smaller signed endpoint coordinate gives a positive whole-path floor.
The supplied one-cell cover fixes the retained endpoint samples and cut.
-/
public def portComparison (axis : Axis) (forward : Bool) (first last : Canonical)
    (firstPositive : 0 < orientedValue forward (axis.read first))
    (lastPositive : 0 < orientedValue forward (axis.read last)) :
    {scan : Comparison (Comparison.raySegment (⟨first.re, first.im⟩ : Pair Rational 1) ⟨last.re, last.im⟩) 1 //
      scan.traversal.crossings = portCut axis first last} := by
  let edge := Comparison.raySegment (⟨first.re, first.im⟩ : Pair Rational 1) ⟨last.re, last.im⟩
  let floor := min (orientedValue forward (axis.read first)) (orientedValue forward (axis.read last))
  let proper : edge.start < edge.stop := by change (0 : Rational) < 1; decide +kernel
  let cell : HalfPlane edge ⟨edge.start, edge.stop, proper.le⟩ :=
    ofAxisFloor (imaginaryPort axis) forward floor (Basic.lt_min firstPositive lastPositive)
      (fun time inside => affine_oriented_lower axis forward first last floor time inside.1 inside.2
        (Basic.min_le_left _ _) (Basic.min_le_right _ _))
  let interval : Bounds := ⟨edge.start, edge.stop, proper.le⟩
  let cover : Cover edge interval := .cell cell
  have norm (time : Rational) :
      (value edge 1 time).norm = edge.realPart.eval time ^ 2 + edge.imagPart.eval time ^ 2 := by
    dsimp only [value, Pair.norm]
    ring1
  let clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
    ⟨cell.pivotCertificate.squaredFloor, cell.pivotCertificate.squaredFloor_pos,
      fun time inside => (cell.norm_one_lower inside).trans_eq (norm time)⟩
  let positive : (0 : Rational) < 1 := by decide +kernel
  let scan : Comparison edge 1 := Comparison.ofCoordinateCover positive proper cover clearance
  have crossings : scan.traversal.crossings = cover.crossings :=
    Comparison.ofCoordinateCover_crossings positive proper cover clearance
  refine ⟨scan, crossings.trans ?_⟩
  change cell.crossings = portCut axis first last
  dsimp only [cell]
  rw [ofAxisFloor_crossings]
  apply cut_of_endpoint_values edge axis first last
  · exact (coordinate_real first last 0).trans (by ring1)
  · exact (coordinate_imaginary first last 0).trans (by ring1)
  · exact (coordinate_imaginary first last 1).trans (by ring1)

/-- The original tangent chord's retained cover reads its actual endpoint rays in the admitted half-plane. -/
public theorem contactTangentCover_cut (piece : ContactPiece cell depth) :
    (contactTangentCover piece).crossings =
      portCut (piece.port false).axis.other (clipTangent level (piece.port false).tag)
        (clipTangent level (piece.port true).tag) := by
  unfold contactTangentCover
  change (ofAxisFloor _ _ _ _ _).crossings = _
  rw [ofAxisFloor_crossings]
  let edge := contactTangentEdge piece
  let first := clipTangent level (piece.port false).tag
  let last := clipTangent level (piece.port true).tag
  have initial := tangentStartCoordinates piece
  have terminal := tangentFinishCoordinates piece
  exact cut_of_endpoint_values edge (piece.port false).axis.other first last initial.1 initial.2 terminal.2

/-- The actual spatial port displacement of one original contact occurrence. -/
@[expose] public def spatialChord (piece : ContactPiece cell depth) : Canonical :=
  (piece.port true).tag - (piece.port false).tag

/-- The original tangent turns to its own chord in the original entry half-plane. -/
private def entryCut (piece : ContactPiece cell depth) : Int :=
  portCut (piece.port false).axis.other (clipTangent level (piece.port false).tag) (spatialChord piece)

/-- The original chord turns to its exit tangent in the outgoing half-plane. -/
private def exitCut (piece : ContactPiece cell depth) : Int :=
  portCut (piece.port true).axis.other (spatialChord piece) (clipTangent level (piece.port true).tag)

/-- The admitted entry derivative gives the original tangent's strict entry-clock sign. -/
public theorem contactTangent_entry_pos (piece : ContactPiece cell depth) (tag : Canonical)
    (inside : cell.sample.box.Contains tag) :
    0 < orientedValue piece.forwardClock ((piece.port false).axis.other.read (clipTangent level tag)) := by
  change 0 < contactTangentComponent piece (clipTangent level tag)
  rw [contactTangentComponent_eq_clockSpeed]
  exact (piece.port_regular false).trans_le (piece.port_derivative_inside false inside).1

/-- The admitted exit derivative gives the original tangent's strict outgoing-clock sign. -/
private theorem tangent_exit_pos (piece : ContactPiece cell depth) (tag : Canonical)
    (inside : cell.sample.box.Contains tag) :
    0 < orientedValue piece.outgoingClock ((piece.port true).axis.other.read (clipTangent level tag)) := by
  let port := piece.port true
  have exactRate := signed_port_gradient port.axis port.rising
    (clipDerivative level .x tag) (clipDerivative level .y tag)
  have coordinate : (match port.axis with
      | .x => clipDerivative level .x tag
      | .y => clipDerivative level .y tag) = clipDerivative level port.axis tag := by
    cases port.axis <;> rfl
  have readback := exactRate.trans (congrArg (orientedValue port.rising) coordinate)
  exact ((piece.port_regular true).trans_le (piece.port_derivative_inside true inside).1).trans_eq readback.symm

/-- The tangent chord's cut splits at its original spatial chord without changing either signed contribution. -/
private theorem arcCut_split (piece : ContactPiece cell depth) (placed : ContactWord.Placed ⟨cell, piece⟩) :
    (contactTangentCover piece).crossings = entryCut piece + exitCut piece := by
  let incoming := (piece.port false).axis.other
  let outgoing := (piece.port true).axis.other
  let first := clipTangent level (piece.port false).tag
  let last := clipTangent level (piece.port true).tag
  let chord := spatialChord piece
  have initial := piece.port_point_inside false (piece.port false).midpoint_inside
  have terminal := piece.port_point_inside true (piece.port true).midpoint_inside
  have firstPositive := contactTangent_entry_pos piece (piece.port false).tag initial
  have lastEntryPositive := contactTangent_entry_pos piece (piece.port true).tag terminal
  have lastExitPositive := tangent_exit_pos piece (piece.port true).tag terminal
  have chordEntry : 0 < orientedValue piece.forwardClock (incoming.read chord) :=
    contactChordComponent_pos piece placed.2
  have chordExit : 0 < orientedValue piece.outgoingClock (outgoing.read chord) := by
    change 0 < orientedValue piece.outgoingClock (outgoing.read ((piece.port true).tag - (piece.port false).tag))
    rw [displacement_component]
    exact Arithmetic.sub_pos_direct (piece.portChord_outgoing placed)
  have split := portCut_add incoming piece.forwardClock first chord last firstPositive chordEntry
  have crossed := portCut_eq incoming outgoing piece.forwardClock piece.outgoingClock chord last
    chordEntry lastEntryPositive chordExit lastExitPositive
  exact (contactTangentCover_cut piece).trans (split.symm.trans (congrArg (Int.add (entryCut piece)) crossed))

namespace ContactLoop.Cycle

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {boundaryDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip boundaryDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- Pair each original occurrence with its next occurrence, including the return to the first. -/
public def neighbors :
    List ((Σ cell : ClipCell (ambientTrimPolynomial height normal ambient) source, ContactPiece cell boundaryDepth) ×
      (Σ cell : ClipCell (ambientTrimPolynomial height normal ambient) source, ContactPiece cell boundaryDepth)) :=
  match cycle.word with
  | [] => []
  | first :: rest => (first :: rest).zip (rest ++ [first])

/-- The original neighbors pair each occurrence with its cyclic successor. -/
public theorem neighbors_eq :
    cycle.neighbors = cycle.word.zip (cycle.word.tail ++ cycle.word.take 1) := by
  unfold neighbors
  cases cycle.word <;> rfl

/-- The original entry and exit inventories differ only by the two actual end vertices. -/
private theorem path_portKeys {Vertex Item : Type} {entry exit : Item → Vertex}
    {word : List Item} {first last : Vertex} (path : PathEndpoints entry exit word first last) :
    first :: word.map exit = word.map entry ++ [last] := by
  induction path with
  | nil point => rfl
  | @cons edge rest last tail prior =>
    exact congrArg (List.cons (entry edge)) prior

/-- Every actual neighboring pair of the same checked cycle shares a literal incidence key. -/
public theorem neighboringKeys {pair} (member : pair ∈ cycle.neighbors) :
    ContactWord.finish pair.1 = ContactWord.start pair.2 := by
  obtain ⟨anchor, original⟩ := seen.closedWord_path cycle.closed
  unfold neighbors at member
  cases shape : cycle.word with
  | nil =>
    rw [shape] at member
    cases member
  | cons head tail =>
    rw [shape] at member
    have checked : PathEndpoints ContactWord.start ContactWord.finish (head :: tail) anchor anchor :=
      shape ▸ original
    have first := checked.cons_start
    have inventory := path_portKeys checked
    rw [first] at inventory
    have corresponding : (head :: tail).map ContactWord.finish = (tail ++ [head]).map ContactWord.start := by
      rw [Purelib.Data.List.Map.map_append]
      exact (List.cons.inj inventory).2
    exact Purelib.Data.List.Zip.keys_eq_of_mem_zip ContactWord.finish ContactWord.start
      (head :: tail) (tail ++ [head]) corresponding pair member

/-- Both members of a neighboring pair retain their original occurrence in the cycle. -/
private theorem neighbors_in_word {pair} (member : pair ∈ cycle.neighbors) :
    pair.1 ∈ cycle.word ∧ pair.2 ∈ cycle.word := by
  unfold neighbors at member
  cases shape : cycle.word with
  | nil =>
    rw [shape] at member
    cases member
  | cons head tail =>
    rw [shape] at member
    rcases pair with ⟨before, after⟩
    have actual := Purelib.Data.List.Zip.of_mem_zip member
    rcases Purelib.Data.List.Membership.mem_append.mp actual.2 with next | closes
    · exact ⟨actual.1, List.Mem.tail head next⟩
    · have last := Purelib.Data.List.Membership.mem_singleton.mp closes
      cases last
      exact ⟨actual.1, List.Mem.head tail⟩

/-- Recover both retained port placements of an actual occurrence of the same discovered cycle. -/
private theorem word_placement {arc} (member : arc ∈ cycle.word) : ContactWord.Placed arc := by
  obtain ⟨index, bounded, exactArc⟩ := Purelib.Data.List.Membership.getElem_of_mem member
  have placed := seen.closedWord_placed cycle.closed ⟨index, bounded⟩
  change ContactWord.Placed (cycle.word[index]'bounded) at placed
  rw [exactArc] at placed
  exact placed

/-- All original cyclic adjacencies provide their common port half-plane and exact tangent tag.

The exact discovery supplies both placement facts, including for the
closing seam. Both chord directions remain those of the original cycle.
-/
public theorem neighboringHalfPlane {pair} (member : pair ∈ cycle.neighbors) :
    let first := pair.1.2
    let last := pair.2.2
    let side := (first.port true).axis.other
    let across (direction : Canonical) := orientedValue (first.port true).upper (side.read direction)
    (first.port true).tag = (last.port false).tag ∧
      0 < across ((first.port true).tag - (first.port false).tag) ∧
      0 < across (clipTangent (ambientTrimPolynomial height normal ambient) (first.port true).tag) ∧
      0 < across ((last.port true).tag - (last.port false).tag) := by
  have both := cycle.neighbors_in_word member
  have same := congrArg Prod.fst (cycle.neighboringKeys member)
  exact contactSharedPort_halfPlane pair.1.2 pair.2.2 same (cycle.word_placement both.1)
    (cycle.word_placement both.2).2

/-- The original ordered boundary chord tangents have an exact closed word of rational pair values.

Closure comes from the actual discovery and its common fiber tags. Each
endpoint evaluates the original level derivative in the same physical
coordinates. It needs no equality between approximate nonrational points.
-/
public theorem tangentPath (parameter : Rational) :
    ∃ start : Pair Rational parameter,
      PathEndpoints (fun arc => value (contactTangentEdge arc.2) parameter 0)
        (fun arc => value (contactTangentEdge arc.2) parameter 1) cycle.word start start := by
  obtain ⟨anchor, keys⟩ := seen.closedWord_path cycle.closed
  obtain ⟨tag, tags⟩ := ContactWord.tagCycle keys
  let tangent (point : Canonical) : Pair Rational parameter :=
    let observed := clipTangent (ambientTrimPolynomial height normal ambient) point
    ⟨observed.re, observed.im⟩
  let Piece := Σ cell : ClipCell (ambientTrimPolynomial height normal ambient) source,
    ContactPiece cell boundaryDepth
  let start (arc : Piece) := value (contactTangentEdge arc.2) parameter 0
  let finish (arc : Piece) := value (contactTangentEdge arc.2) parameter 1
  change ∃ origin, PathEndpoints start finish cycle.word origin origin
  have retained {first last : Canonical}
      {word : ContactWord (ambientTrimPolynomial height normal ambient) source boundaryDepth}
      (path : PathEndpoints (ContactWord.tag false) (ContactWord.tag true) word first last) :
      PathEndpoints start finish word (tangent first) (tangent last) := by
    induction path with
    | nil point => exact .nil _
    | @cons arc rest last tail prior =>
      have initial : start arc = tangent (ContactWord.tag false arc) :=
        contactTangentEdge_start arc.2 parameter
      have terminal : finish arc = tangent (ContactWord.tag true arc) :=
        contactTangentEdge_finish arc.2 parameter
      have attached : PathEndpoints start finish (arc :: rest) (start arc) (tangent last) :=
        .cons (prior.castStart terminal.symm)
      exact attached.castStart initial
  exact ⟨tangent tag, retained tags⟩

/-- Count the signed cut crossings of the original ordered tangent chords using their admitted half-planes.

Each term uses the two original endpoint tangents and the original local
derivative floor. The fold keeps the same ordered contour occurrences.
-/
@[expose] public def tangentWinding : Int :=
  (cycle.word.map (fun arc => (contactTangentCover arc.2).crossings)).foldl Int.add 0

/-- The winding counts the original ordered tangent chord's crossings on every arc. -/
public theorem tangentWinding_eq :
    cycle.tangentWinding =
      (cycle.word.map (fun arc => (contactTangentCover arc.2).crossings)).foldl Int.add 0 := (rfl)

/-- Count the original spatial chord corner connectors in the actual cyclic seam order. -/
public def chordWinding : Int :=
  (cycle.neighbors.map fun pair =>
    portCut (pair.1.2.port true).axis.other (spatialChord pair.1.2) (spatialChord pair.2.2)).sum

/-- Read the same signed chord count from the retained port axis of every original neighbor. -/
public theorem chordWinding_eq :
    cycle.chordWinding = (cycle.neighbors.map fun pair =>
      portCut (pair.1.2.port true).axis.other (spatialChord pair.1.2) (spatialChord pair.2.2)).sum := (rfl)

/-- The original arriving and departing tangent connectors combine at their actual shared port. -/
private theorem seamCut_merge {pair} (member : pair ∈ cycle.neighbors) :
    exitCut pair.1.2 + entryCut pair.2.2 =
      portCut (pair.1.2.port true).axis.other (spatialChord pair.1.2) (spatialChord pair.2.2) := by
  let first := pair.1.2
  let last := pair.2.2
  let side := (first.port true).axis.other
  let common := clipTangent (ambientTrimPolynomial height normal ambient) (first.port true).tag
  have halfPlane := cycle.neighboringHalfPlane member
  dsimp only at halfPlane
  have same := congrArg Prod.fst (cycle.neighboringKeys member)
  have clocks := first.seamClock_eq last same
  change exitCut first + entryCut last = portCut side (spatialChord first) (spatialChord last)
  unfold exitCut entryCut
  rw [← clocks.2, ← halfPlane.1]
  have combined := portCut_add side (first.port true).upper (spatialChord first) common (spatialChord last)
    halfPlane.2.1 halfPlane.2.2.1
  exact combined

/-- Compare the same ordered occurrences after splicing the next entry after each original exit. -/
private theorem cut_sum_shift {Arc : Type} (entry exit : Arc → Int) (closing : Arc) (first : Arc)
    (rest : List Arc) :
    (((first :: rest).zip (rest ++ [closing])).map (fun pair => exit pair.1 + entry pair.2)).sum =
      (exit first + (rest.map exit).sum) + ((rest.map entry).sum + entry closing) := by
  induction rest generalizing first with
  | nil =>
    change exit first + entry closing + 0 = (exit first + 0) + (0 + entry closing)
    omega0
  | cons next tail retained =>
    change exit first + entry next +
      ((((next :: tail).zip (tail ++ [closing])).map (fun pair => exit pair.1 + entry pair.2)).sum) =
      (exit first + (exit next + (tail.map exit).sum)) +
        ((entry next + (tail.map entry).sum) + entry closing)
    rw [retained next]
    omega0

/-- Fold the two original signed readings before regrouping them around the circle. -/
private theorem cut_sum_pair {Arc : Type} (entry exit : Arc → Int) (word : List Arc) :
    (word.map (fun arc => entry arc + exit arc)).sum = (word.map entry).sum + (word.map exit).sum := by
  induction word with
  | nil => rfl
  | cons first rest retained =>
    change entry first + exit first + (rest.map (fun arc => entry arc + exit arc)).sum =
      (entry first + (rest.map entry).sum) + (exit first + (rest.map exit).sum)
    rw [retained]
    omega0

/-- The cyclic seam grouping preserves the sum of all original per-arc signed increments.

Each exit is followed by the actual next entry, including the final-to-first
seam. The equality retains the order and multiplicities of the original
arc occurrences on both sides.
-/
private theorem cut_sum_cyclic {Arc : Type} (entry exit : Arc → Int) (first : Arc) (rest : List Arc) :
    (((first :: rest).zip (rest ++ [first])).map (fun pair => exit pair.1 + entry pair.2)).sum =
      ((first :: rest).map (fun arc => entry arc + exit arc)).sum := by
  rw [cut_sum_shift, cut_sum_pair]
  change (exit first + (rest.map exit).sum) + ((rest.map entry).sum + entry first) =
    (entry first + (rest.map entry).sum) + (exit first + (rest.map exit).sum)
  omega0

/-- The original tangent chords and the actual spatial polygon corner connectors have the same cut count.

The exact original port directions split each tangent chord through its
spatial chord. At a shared port the two parts regroup within the same
strict half-plane, using the actual common tangent, including the closing
seam. The signed count keeps the original occurrence order.
-/
public theorem tangentWinding_eq_chordWinding : cycle.tangentWinding = cycle.chordWinding := by
  let Arc := Σ cell : ClipCell (ambientTrimPolynomial height normal ambient) source,
    ContactPiece cell boundaryDepth
  let read (arc : Arc) := (contactTangentCover arc.2).crossings
  let entry (arc : Arc) := entryCut arc.2
  let exit (arc : Arc) := exitCut arc.2
  have arcRead : cycle.word.map read = cycle.word.map (fun arc => entry arc + exit arc) := by
    apply Purelib.Data.List.Map.map_congr_left
    intro arc member
    exact arcCut_split arc.2 (cycle.word_placement member)
  have seamRead : cycle.neighbors.map (fun pair => exit pair.1 + entry pair.2) =
      cycle.neighbors.map (fun pair =>
        portCut (pair.1.2.port true).axis.other (spatialChord pair.1.2) (spatialChord pair.2.2)) := by
    apply Purelib.Data.List.Map.map_congr_left
    intro pair member
    exact cycle.seamCut_merge member
  change (cycle.word.map read).foldl Int.add 0 = _
  rw [Purelib.Data.List.Fold.int_foldl_add, Int.zero_add]
  change (cycle.word.map read).sum = cycle.chordWinding
  unfold chordWinding
  rw [arcRead, ← seamRead]
  unfold neighbors
  cases cycle.word with
  | nil => rfl
  | cons first rest => exact (cut_sum_cyclic entry exit first rest).symm

end ContactLoop.Cycle

end Purelib.Geometry.Surfaces.Implicit.Graph
