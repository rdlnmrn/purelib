module

public import Purelib.Geometry.Space.Sphere.Equator.Winding
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Transported equatorial field curves

A supplied vector at the original boundary base determines four actual
transported vectors and coordinate curves. The boundary and its supplied
preparations remain the owners of the source arcs and their caches.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Equator.TransportWinding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Space.Sphere.Stereographic
open Sector.Boundaries
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual initial point of the supplied original boundary word. -/
@[expose] def basePoint (boundaries : Sector.Boundaries) : Point Rational :=
  boundaries.point 0 1 0

/-- Transport the supplied original vector to the start of one original arc. -/
@[expose] def startVector (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (index : Quadrant) : Vector3 Rational :=
  transport (basePoint boundaries) (boundaries.point index 1 0) vector

/-- Construct the actual coordinate curve of that transported vector on its original arc. -/
@[expose] def fieldCurve (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (index : Quadrant) : RationalCurve :=
  transportCurve (boundaries.curve index 1) 0 (startVector boundaries vector index)

/-- The retained preparation bank for the original equatorial transported fields. -/
abbrev Preparations (boundaries : Sector.Boundaries) (vector : Vector3 Rational) :=
  DependentVector (fun index : Quadrant => Turning.Prepared (fieldCurve boundaries vector index) 0 1)

/-- Independently retained comparisons indexed by their actual original preparation bank. -/
abbrev Comparisons {boundaries : Sector.Boundaries} {vector : Vector3 Rational}
    (prepared : Preparations boundaries vector) :=
  DependentVector (fun index : Quadrant => Turn.Path.Winding.Comparison (prepared.get index).edge 1)

/-- Prepare the actual four field curves and their own cleared polynomial edges once. -/
@[expose] def preparations (boundaries : Sector.Boundaries) (vector : Vector3 Rational) :
    Preparations boundaries vector :=
  DependentVector.ofFn (fun index => Turning.Prepared.ofCurve (fieldCurve boundaries vector index) 0 1)

/-- The retained field preparation is constructed from its own actual field curve. -/
theorem preparations_get (boundaries : Sector.Boundaries) (vector : Vector3 Rational) (index : Quadrant) :
    (preparations boundaries vector).get index = Turning.Prepared.ofCurve (fieldCurve boundaries vector index) 0 1 :=
  DependentVector.ofFn_get _ index

/-- Every transported starting vector is tangent at its own original boundary point. -/
theorem startVector_tangent (boundaries : Sector.Boundaries) (vector : Vector3 Rational) (index : Quadrant) :
    Tangent.Contains (Stereographic.position (boundaries.point index 1 0))
      (startVector boundaries vector index) :=
  transport_tangent _ _ _ (boundaries.arc_radius index 0)

/-- A nonzero tangent vector remains nonzero after transport to an original arc start. -/
theorem startVector_nonzero (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    startVector boundaries vector index ≠ Vector3.zero := by
  intro zero
  have reverse := transport_reverse (basePoint boundaries) (boundaries.point index 1 0) vector
    (boundaries.arc_radius 0 0) (boundaries.arc_radius index 0) tangent
  have vanishes : transport (basePoint boundaries) (boundaries.point index 1 0) vector = Vector3.zero := zero
  rewrite [vanishes] at reverse
  apply nonzero
  exact reverse.symm.trans (by
    dsimp only [transport, coordinates, value, Face.Chart.coordinates, longitude, latitude, Vector3.zero,
      Vector3.scale, Vector3.add]
    apply Vector3.ext <;> ring1)

/-- Each original field curve excludes zero throughout the actual parameter line. -/
theorem fieldCurve_nonzero (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) (time : Rational) :
    chartPoint (fieldCurve boundaries vector index) time ≠ ⟨0, 0⟩ :=
  transportCurve_nonzero (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) (fieldCurve boundaries vector index) 0 (startVector boundaries vector index)
    (boundaries.arc_curve index) rfl (startVector_tangent boundaries vector index)
    (startVector_nonzero boundaries vector tangent nonzero index) time

/-- The actual field curve starts at the transported ambient vector. -/
theorem fieldCurve_initial (boundaries : Sector.Boundaries) (vector : Vector3 Rational) (index : Quadrant) :
    Stereographic.pushforward (boundaries.point index 1 0)
      (chartPoint (fieldCurve boundaries vector index) 0) = startVector boundaries vector index :=
  transportCurve_initial _ 0 _ (boundaries.arc_radius index 0) (startVector_tangent boundaries vector index)

/-- The field's constant complex factor is read from the original base vector. -/
@[expose] def phase (boundaries : Sector.Boundaries) (vector : Vector3 Rational) : Pair Rational 1 :=
  let coefficients := coordinates (basePoint boundaries) vector
  ⟨coefficients.y, coefficients.x⟩

/-- Every actual field point is the same fixed complex multiple of its original source point. -/
theorem fieldCurve_point (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (index : Quadrant) (time : Rational) :
    (⟨((fieldCurve boundaries vector index).point time).re,
      ((fieldCurve boundaries vector index).point time).im⟩ : Pair Rational 1) =
      phase boundaries vector *
        ⟨((boundaries.curve index 1).point time).re, ((boundaries.curve index 1).point time).im⟩ := by
  have coeff : coordinates (boundaries.point index 1 0) (startVector boundaries vector index) =
      coordinates (basePoint boundaries) vector :=
    coordinates_value _ _ (boundaries.arc_radius index 0)
  have actual := chartCurve_point (boundaries.curve index 1)
    (coordinates (boundaries.point index 1 0) (startVector boundaries vector index)) time
  change chartPoint (fieldCurve boundaries vector index) time = _ at actual
  rewrite [coeff] at actual
  apply Pair.ext
  · apply (congrArg Point.x actual).trans
    change -(coordinates (basePoint boundaries) vector).x * ((boundaries.curve index 1).point time).im +
        (coordinates (basePoint boundaries) vector).y * ((boundaries.curve index 1).point time).re =
      (coordinates (basePoint boundaries) vector).y * ((boundaries.curve index 1).point time).re -
        1 * (coordinates (basePoint boundaries) vector).x * ((boundaries.curve index 1).point time).im
    ring1
  · apply (congrArg Point.y actual).trans
    change (coordinates (basePoint boundaries) vector).x * ((boundaries.curve index 1).point time).re +
        (coordinates (basePoint boundaries) vector).y * ((boundaries.curve index 1).point time).im =
      (coordinates (basePoint boundaries) vector).y * ((boundaries.curve index 1).point time).im +
        (coordinates (basePoint boundaries) vector).x * ((boundaries.curve index 1).point time).re
    ring1

/-- A nonzero original tangent vector has a nonzero fixed complex factor. -/
theorem phase_nonzero (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : phase boundaries vector ≠ 0 := by
  intro zero
  have coefficients : coordinates (basePoint boundaries) vector = ⟨0, 0⟩ :=
    Point.ext (congrArg Pair.im zero) (congrArg Pair.re zero)
  have original := value_coordinates (basePoint boundaries) vector (boundaries.arc_radius 0 0) tangent
  have vanishes : value (basePoint boundaries) (coordinates (basePoint boundaries) vector) = Vector3.zero :=
    (congrArg (value (basePoint boundaries)) coefficients).trans
      (Face.Chart.coordinates_origin (longitude (basePoint boundaries)) latitude)
  exact nonzero (original.symm.trans vanishes)

/-- The two actual cleared edges differ by the same constant complex factor.

Each edge comes from its own prepared curve. Their common denominator is
nonzero on the original source curve, so its positive clearing factor appears
on both sides of this exact whole-parameter identity.
-/
private theorem fieldEdge_value_ofPrepared (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (index : Quadrant) (source : Turning.Prepared (boundaries.curve index 1) 0 1)
    (field : Turning.Prepared (fieldCurve boundaries vector index) 0 1) (time : Rational) :
    Turn.Path.value field.edge 1 time =
      phase boundaries vector * Turn.Path.value source.edge 1 time := by
  have sourceDefined := boundaries.defined index 1 time
  have fieldDefined : (fieldCurve boundaries vector index).denominatorAt time ≠ 0 := sourceDefined
  have sourceValue := source.value_eq 1 time sourceDefined
  have fieldValue := field.value_eq 1 time fieldDefined
  have sameDenominator : (fieldCurve boundaries vector index).denominatorAt time =
      (boundaries.curve index 1).denominatorAt time := rfl
  rewrite [sameDenominator] at fieldValue
  change Turn.Path.value field.edge 1 time =
      Pair.scale ((boundaries.curve index 1).denominatorAt time).normSq
        (⟨((fieldCurve boundaries vector index).point time).re,
          ((fieldCurve boundaries vector index).point time).im⟩ : Pair Rational 1) at fieldValue
  rewrite [fieldCurve_point boundaries vector index time] at fieldValue
  rewrite [fieldValue, sourceValue]
  apply Pair.ext
  · change _ * ((phase boundaries vector).re * ((boundaries.curve index 1).point time).re -
        1 * (phase boundaries vector).im * ((boundaries.curve index 1).point time).im) =
      (phase boundaries vector).re * (_ * ((boundaries.curve index 1).point time).re) -
        1 * (phase boundaries vector).im * (_ * ((boundaries.curve index 1).point time).im)
    ring1
  · change _ * ((phase boundaries vector).re * ((boundaries.curve index 1).point time).im +
        (phase boundaries vector).im * ((boundaries.curve index 1).point time).re) =
      (phase boundaries vector).re * (_ * ((boundaries.curve index 1).point time).im) +
        (phase boundaries vector).im * (_ * ((boundaries.curve index 1).point time).re)
    ring1

/-- The prepared field edge is the exact constant complex multiple of the prepared source edge. -/
theorem fieldEdge_value (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (index : Quadrant) (source : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Turn.Path.value ((preparations boundaries vector).get index).edge 1 time =
      phase boundaries vector * Turn.Path.value source.edge 1 time :=
  fieldEdge_value_ofPrepared boundaries vector index source ((preparations boundaries vector).get index) time

/-- Transport a source-edge clearance to the actual separately cleared field edge.

The retained source bound and the original tangent vector's nonzero frame
coefficients give the new positive bound. The construction uses the exact
whole-interval product identity for the two actual prepared edges.
-/
private def clearanceOfPrepared (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1)
    (field : Turning.Prepared (fieldCurve boundaries vector index) 0 1) (interval : Interval.Bounds)
    (sourceClearance : Clearance.Pair.Basic.Certificate source.edge.realPart source.edge.imagPart interval) :
    Clearance.Pair.Basic.Certificate field.edge.realPart field.edge.imagPart interval := by
  let factor := phase boundaries vector
  have factorNonzero : factor ≠ 0 := phase_nonzero boundaries vector tangent nonzero
  have positive : 0 < factor.re ^ 2 + factor.im ^ 2 := by
    by_cases realZero : factor.re = 0
    · have imagNonzero : factor.im ≠ 0 := by
        intro imagZero
        exact factorNonzero (Pair.ext realZero imagZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imagNonzero) (Arithmetic.sq_nonneg_direct factor.re)).trans_eq
          (Purelib.Data.Rat.Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct factor.im)
  let factorClearance : Clearance.Pair.Basic.Certificate (DensePolynomial.constant factor.re)
      (DensePolynomial.constant factor.im) interval :=
    ⟨factor.re ^ 2 + factor.im ^ 2, positive, by
      intro time _
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩
  apply Clearance.Pair.Basic.Certificate.complexProduct factorClearance sourceClearance
  · intro time
    have actual := congrArg Pair.re (fieldEdge_value_ofPrepared boundaries vector index source field time)
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    change _ = factor.re * source.edge.realPart.eval time - 1 * factor.im * source.edge.imagPart.eval time at actual
    exact actual.trans (by ring1)
  · intro time
    have actual := congrArg Pair.im (fieldEdge_value_ofPrepared boundaries vector index source field time)
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact actual

/-- Pay the original transported field's clearance from its supplied source clearance. -/
def clearance (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1) (interval : Interval.Bounds)
    (sourceClearance : Clearance.Pair.Basic.Certificate source.edge.realPart source.edge.imagPart interval) :
    Clearance.Pair.Basic.Certificate ((preparations boundaries vector).get index).edge.realPart
      ((preparations boundaries vector).get index).edge.imagPart interval :=
  clearanceOfPrepared boundaries vector tangent nonzero index source ((preparations boundaries vector).get index)
    interval sourceClearance

/-- Derive clearance of a supplied original boundary preparation from its actual circle equation. -/
def sourceClearance (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate source.edge.realPart source.edge.imagPart interval := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (Sector.base index))
      (prepared : Turning.Prepared curve 0 1) :
      Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart interval := by
    cases same
    exact Circle.clearance (Sector.base index) (Sector.Boundaries.base_nonzero index) prepared interval
  exact fromEquation _ (boundaries.arc_curve index) source

/-- Independently scan each actual field edge using its own quantitative clearance.

The same supplied source preparations determine the source clearances; the
field scanner consumes the separately constructed field preparation and never
substitutes the source curve or its scanner for the actual transported field.
-/
def comparisonsOfPreparations (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (preparedBank : Preparations boundaries vector) :
    Comparisons preparedBank :=
  DependentVector.ofFn fun index => by
    let prepared := preparedBank.get index
    have proper : prepared.edge.start < prepared.edge.stop := by
      rewrite [prepared.edge_start, prepared.edge_stop]
      decide
    let interval : Interval.Bounds := ⟨prepared.edge.start, prepared.edge.stop, proper.le⟩
    let original := sourceClearance boundaries index (source.get index) interval
    let actual := clearanceOfPrepared boundaries vector tangent nonzero index (source.get index)
      prepared interval original
    exact Turn.Path.Winding.Comparison.scan prepared.edge (by decide) proper actual

/-- Prepare and independently scan the original field arcs. -/
def comparisons (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : Comparisons (preparations boundaries vector) :=
  comparisonsOfPreparations boundaries source vector tangent nonzero (preparations boundaries vector)

/-- Equal rational endpoints identify the same closed interval. -/
private theorem bounds_eq (first second : Interval.Bounds) (lower : first.lower = second.lower)
    (upper : first.upper = second.upper) : first = second := by
  cases first with
  | mk firstLower firstUpper firstValid =>
    cases second with
    | mk secondLower secondUpper secondValid =>
      dsimp only at lower upper
      cases lower
      cases upper
      rfl

/-- Each independently scanned field arc retains the original source arc's entire lifted turn.

The geometric comparison uses the actual cleared polynomial values at every
parameter, their common nonzero factor and the same original interval. It
retains the integer component of each lift.
-/
theorem comparison_turn (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((comparisons boundaries source vector tangent nonzero).get index).traversal.turn =
      (original.get index).traversal.turn := by
  let first := original.get index
  let second := (comparisons boundaries source vector tangent nonzero).get index
  have firstStart : first.interval.lower = 0 := first.start_eq.trans (source.get index).edge_start
  have firstStop : first.interval.upper = 1 := first.stop_eq.trans (source.get index).edge_stop
  have secondStart : second.interval.lower = 0 :=
    second.start_eq.trans ((preparations boundaries vector).get index).edge_start
  have secondStop : second.interval.upper = 1 :=
    second.stop_eq.trans ((preparations boundaries vector).get index).edge_stop
  have interval : second.interval = first.interval := bounds_eq _ _
    (secondStart.trans firstStart.symm) (secondStop.trans firstStop.symm)
  have proper : first.interval.lower < first.interval.upper := by
    rewrite [firstStart, firstStop]
    decide
  have actual (time : Rational) (_inside : first.interval.Contains time) :
      Turn.Path.value ((preparations boundaries vector).get index).edge 1 time =
        Pair.scale 1 (phase boundaries vector * Turn.Path.value (source.get index).edge 1 time) := by
    rewrite [Pair.scale_one]
    exact fieldEdge_value boundaries vector index (source.get index) time
  exact (first.similarity_readings second interval proper (phase boundaries vector)
    (phase_nonzero boundaries vector tangent nonzero) (fun _ => 1) (fun _ _ => by decide) actual).1

/-- Consecutive actual field curves meet at the original shared boundary point. -/
theorem fieldCurve_meets (boundaries : Sector.Boundaries) (vector : Vector3 Rational) (index : Quadrant) :
    (fieldCurve boundaries vector index).point 1 =
      (fieldCurve boundaries vector (Quadrant.next index)).point 0 := by
  have sourcePoint : (boundaries.curve index 1).point 1 =
      (boundaries.curve (Quadrant.next index) 1).point 0 := by
    have actual := (boundaries.arc_endpoints index).2.trans
      (boundaries.arc_endpoints (Quadrant.next index)).1.symm
    exact Purelib.Data.Gaussian.Basic.ext (congrArg Point.x actual) (congrArg Point.y actual)
  have first := fieldCurve_point boundaries vector index 1
  have second := fieldCurve_point boundaries vector (Quadrant.next index) 0
  have sourcePair : (⟨((boundaries.curve index 1).point 1).re,
      ((boundaries.curve index 1).point 1).im⟩ : Pair Rational 1) =
      ⟨((boundaries.curve (Quadrant.next index) 1).point 0).re,
        ((boundaries.curve (Quadrant.next index) 1).point 0).im⟩ :=
    congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) sourcePoint
  have same := first.trans ((congrArg (fun point : Pair Rational 1 => phase boundaries vector * point)
    sourcePair).trans second.symm)
  exact Purelib.Data.Gaussian.Basic.ext (congrArg Pair.re same) (congrArg Pair.im same)

/-- Independently retained field samples meet at each actual shared boundary point. -/
theorem comparisons_meet (boundaries : Sector.Boundaries) (vector : Vector3 Rational)
    (prepared : Preparations boundaries vector) (scans : Comparisons prepared) (index : Quadrant) :
    (scans.get index).traversal.terminal.direction =
      (scans.get (Quadrant.next index)).traversal.initial.direction := by
  let firstPrepared := prepared.get index
  let secondPrepared := prepared.get (Quadrant.next index)
  let first := scans.get index
  let second := scans.get (Quadrant.next index)
  have firstTime : first.interval.upper = 1 := first.stop_eq.trans firstPrepared.edge_stop
  have secondTime : second.interval.lower = 0 := second.start_eq.trans secondPrepared.edge_start
  have firstDefined : (fieldCurve boundaries vector index).denominatorAt first.interval.upper ≠ 0 := by
    rewrite [firstTime]
    exact boundaries.defined index 1 1
  have secondDefined :
      (fieldCurve boundaries vector (Quadrant.next index)).denominatorAt second.interval.lower ≠ 0 := by
    rewrite [secondTime]
    exact boundaries.defined (Quadrant.next index) 1 0
  have same : (fieldCurve boundaries vector index).point first.interval.upper =
      (fieldCurve boundaries vector (Quadrant.next index)).point second.interval.lower := by
    rewrite [firstTime, secondTime]
    exact fieldCurve_meets boundaries vector index
  exact firstPrepared.sample_direction_eq_of_point_eq secondPrepared 1 first.interval.upper second.interval.lower
    first.traversal.terminal second.traversal.initial firstDefined secondDefined same

/-- The original neighboring scan factory results meet at the actual shared boundary point. -/
theorem comparison_meets (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((comparisons boundaries source vector tangent nonzero).get index).traversal.terminal.direction =
      ((comparisons boundaries source vector tangent nonzero).get
        (Quadrant.next index)).traversal.initial.direction :=
  comparisons_meet boundaries vector (preparations boundaries vector)
    (comparisons boundaries source vector tangent nonzero) index

/-- Compose the four actual field scans in the original quarter order. -/
def wholeTurn (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : Turn.Lifted (1 : Rational) :=
  let scans := comparisons boundaries source vector tangent nonzero
  Turn.Lifted.compose (Turn.Lifted.compose (scans.get 0).traversal.turn (scans.get 1).traversal.turn)
    (Turn.Lifted.compose (scans.get 2).traversal.turn (scans.get 3).traversal.turn)

/-- The complete ordered field lift equals the independently scanned original source lift. -/
theorem wholeTurn_eq_source (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    wholeTurn boundaries source vector tangent nonzero =
      (Reductions.ofComparisons original).wholeTurn := by
  let reductions := Reductions.ofComparisons original
  have reading (index : Quadrant) : (reductions.get index).turn = (original.get index).traversal.turn := by
    change ((reductions.get index).val).traversal.turn = _
    rewrite [Reductions.ofComparisons_comparison]
    rfl
  have same (index : Quadrant) :
      ((comparisons boundaries source vector tangent nonzero).get index).traversal.turn =
        (reductions.get index).turn :=
    (comparison_turn boundaries source original vector tangent nonzero index).trans (reading index).symm
  exact congrArg₂ Turn.Lifted.compose
    (congrArg₂ Turn.Lifted.compose (same 0) (same 1))
    (congrArg₂ Turn.Lifted.compose (same 2) (same 3))

/-- The actual ordered transported-field lift retains one complete positive winding. -/
theorem winding_eq (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    (wholeTurn boundaries source vector tangent nonzero).winding = 1 := by
  rewrite [wholeTurn_eq_source boundaries source original vector tangent nonzero]
  exact Reductions.winding_eq _

/-- The original chronological word visits the four boundary quarters once. -/
@[expose] def word : List Quadrant := [0, 1, 2, 3]

/-- The four actual field samples form a closed path in the original cyclic order. -/
theorem closedPath (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    PathEndpoints
      (fun index => ((comparisons boundaries source vector tangent nonzero).get index).traversal.initial.direction)
      (fun index => ((comparisons boundaries source vector tangent nonzero).get index).traversal.terminal.direction)
      word
      ((comparisons boundaries source vector tangent nonzero).get 0).traversal.initial.direction
      ((comparisons boundaries source vector tangent nonzero).get 0).traversal.initial.direction := by
  have first := comparison_meets boundaries source vector tangent nonzero 0
  have second := comparison_meets boundaries source vector tangent nonzero 1
  have third := comparison_meets boundaries source vector tangent nonzero 2
  have last := comparison_meets boundaries source vector tangent nonzero 3
  change _ = ((comparisons boundaries source vector tangent nonzero).get 1).traversal.initial.direction at first
  change _ = ((comparisons boundaries source vector tangent nonzero).get 2).traversal.initial.direction at second
  change _ = ((comparisons boundaries source vector tangent nonzero).get 3).traversal.initial.direction at third
  change _ = ((comparisons boundaries source vector tangent nonzero).get 0).traversal.initial.direction at last
  apply PathEndpoints.cons
  apply PathEndpoints.castStart first.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart second.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart third.symm
  apply PathEndpoints.cons
  exact PathEndpoints.castFinish last (PathEndpoints.nil _)

/-- The list fold reads the same four actual lifted turns as the retained grouped composition. -/
theorem sum_eq_wholeTurn (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    Turn.Lifted.sum (by decide) (fun index =>
      ((comparisons boundaries source vector tangent nonzero).get index).traversal.turn) word =
      wholeTurn boundaries source vector tangent nonzero := by
  change Turn.Lifted.compose _ (Turn.Lifted.compose _ (Turn.Lifted.compose _
    (Turn.Lifted.compose _ (Turn.Lifted.zero (by decide))))) = _
  rewrite [Turn.Lifted.compose_zero, ← Turn.Lifted.compose_assoc]
  rfl

/-- The raw programs of the actual field edges agree with four times their complete lifted winding. -/
theorem raw_eq_four_mul (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    (word.map (fun index => ((preparations boundaries vector).get index).edge.doubledWinding)).foldl Int.add 0 =
      4 * (wholeTurn boundaries source vector tangent nonzero).winding := by
  let scans := comparisons boundaries source vector tangent nonzero
  let path := closedPath boundaries source vector tangent nonzero
  have raw := Turn.Path.Winding.Comparison.closed_sum_raw (fun index => scans.get index) word path
  have count := Turn.Path.Winding.Comparison.sum_winding_of_path (fun index => scans.get index)
    (by decide) word path
  have carry : Turn.Direction.branchCarry (scans.get 0).traversal.initial.direction
      (scans.get 0).traversal.initial.direction = 0 := by
    have actual := Turn.Direction.carry_one_right (by decide : (0 : Rational) < 1)
      (scans.get 0).traversal.initial.direction
    change Turn.Direction.branchCarry (scans.get 0).traversal.initial.direction
      (Turn.Direction.multiply (by decide) (scans.get 0).traversal.initial.direction Turn.Direction.one) = 0 at actual
    rewrite [Turn.Direction.multiply_one] at actual
    exact actual
  rewrite [sum_eq_wholeTurn, carry] at count
  omega0

/-- Adopt the original field comparison bank on the actual reversed prepared edges. -/
def reversals (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    DependentVector (fun index : Quadrant =>
      Turn.Path.Winding.Reversal ((preparations boundaries vector).get index).edge.reverse 1) :=
  let scans := comparisons boundaries source vector tangent nonzero
  DependentVector.ofFn (fun index => Turn.Path.Winding.Reversal.ofComparison (scans.get index))

/-- A reversed scan starts at the terminal direction of its retained forward scan. -/
theorem reversal_initial (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((reversals boundaries source vector tangent nonzero).get index).initial =
      ((comparisons boundaries source vector tangent nonzero).get index).traversal.terminal.direction := by
  rewrite [reversals, DependentVector.ofFn_get]
  let edge := ((preparations boundaries vector).get index).edge
  let scan := (comparisons boundaries source vector tangent nonzero).get index
  change (scan.cast edge.reverse_reverse.symm).traversal.terminal.direction = _
  exact scan.cast_terminal_direction edge.reverse_reverse.symm

/-- A reversed scan terminates at the initial direction of its retained forward scan. -/
theorem reversal_terminal (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((reversals boundaries source vector tangent nonzero).get index).terminal =
      ((comparisons boundaries source vector tangent nonzero).get index).traversal.initial.direction := by
  rewrite [reversals, DependentVector.ofFn_get]
  let edge := ((preparations boundaries vector).get index).edge
  let scan := (comparisons boundaries source vector tangent nonzero).get index
  change (scan.cast edge.reverse_reverse.symm).traversal.initial.direction = _
  exact scan.cast_initial_direction edge.reverse_reverse.symm

/-- Each reversed scan retains the inverse of the complete original field lift. -/
theorem reversal_turn (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((reversals boundaries source vector tangent nonzero).get index).turn =
      ((comparisons boundaries source vector tangent nonzero).get index).traversal.turn.inverse := by
  rewrite [reversals, DependentVector.ofFn_get]
  exact Turn.Path.Winding.Reversal.ofComparison_turn _

/-- The actual descending quarter traversal uses the reverse chronological word. -/
@[expose] def reverseWord : List Quadrant := [3, 2, 1, 0]

/-- Consecutive descending scans meet at the actual retained field directions. -/
theorem reversal_meets (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (index : Quadrant) :
    ((reversals boundaries source vector tangent nonzero).get (Quadrant.next index)).terminal =
      ((reversals boundaries source vector tangent nonzero).get index).initial := by
  rewrite [reversal_terminal, reversal_initial]
  exact (comparison_meets boundaries source vector tangent nonzero index).symm

/-- The four descending scans form a closed path through their actual endpoint caches. -/
theorem reverseClosedPath (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    PathEndpoints (fun index => ((reversals boundaries source vector tangent nonzero).get index).initial)
      (fun index => ((reversals boundaries source vector tangent nonzero).get index).terminal)
      reverseWord ((reversals boundaries source vector tangent nonzero).get 3).initial
      ((reversals boundaries source vector tangent nonzero).get 3).initial := by
  have first := reversal_meets boundaries source vector tangent nonzero 2
  have second := reversal_meets boundaries source vector tangent nonzero 1
  have third := reversal_meets boundaries source vector tangent nonzero 0
  have last := reversal_meets boundaries source vector tangent nonzero 3
  change _ = ((reversals boundaries source vector tangent nonzero).get 2).initial at first
  change _ = ((reversals boundaries source vector tangent nonzero).get 1).initial at second
  change _ = ((reversals boundaries source vector tangent nonzero).get 0).initial at third
  change _ = ((reversals boundaries source vector tangent nonzero).get 3).initial at last
  apply PathEndpoints.cons
  apply PathEndpoints.castStart first.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart second.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart third.symm
  apply PathEndpoints.cons
  exact PathEndpoints.castFinish last (PathEndpoints.nil _)

/-- Compose the actual descending field lifts in reverse chronological order. -/
def reverseWholeTurn (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : Turn.Lifted (1 : Rational) :=
  let reversed := reversals boundaries source vector tangent nonzero
  Turn.Lifted.sum (by decide) (fun index =>
    (reversed.get index).turn) reverseWord

/-- The complete descending lift is the inverse of the complete original field lift. -/
theorem reverseWholeTurn_eq (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    reverseWholeTurn boundaries source vector tangent nonzero =
      (wholeTurn boundaries source vector tangent nonzero).inverse := by
  let forward := fun index => ((comparisons boundaries source vector tangent nonzero).get index).traversal.turn
  have same := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) reverseWord
    (fun index => ((reversals boundaries source vector tangent nonzero).get index).turn)
    (fun index => (forward index).inverse)
    (fun index _ => reversal_turn boundaries source vector tangent nonzero index)
  change Turn.Lifted.sum _ _ _ = _ at same
  calc
    _ = Turn.Lifted.sum (by decide) (fun index => (forward index).inverse) reverseWord := same
    _ = Turn.Lifted.sum (by decide) (fun index => (forward index).inverse) word := by
      exact Turn.Lifted.sum_reverse (by decide) _ word
    _ = (Turn.Lifted.sum (by decide) forward word).inverse :=
      (Turn.Lifted.inverse_sum (by decide) forward word).symm
    _ = _ := congrArg Turn.Lifted.inverse (sum_eq_wholeTurn boundaries source vector tangent nonzero)

/-- The descending field word is one negative complete turn, including its cut carry. -/
theorem reverseWholeTurn_eq_negative (boundaries : Sector.Boundaries)
    (source : Sector.Boundaries.Preparations boundaries) (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    reverseWholeTurn boundaries source vector tangent nonzero = Turn.Lifted.integerTurns (by decide) (-1) := by
  rewrite [reverseWholeTurn_eq, wholeTurn_eq_source boundaries source original vector tangent nonzero,
    Reductions.wholeTurn_eq]
  apply Turn.Lifted.ext
  · apply Turn.Direction.ext
    apply Pair.ext
    · change (1 : Rational) = 1
      rfl
    · change -(0 : Rational) = 0
      decide
  · change -(1 : Int) - Turn.Direction.branchCarry Turn.Direction.one Turn.Direction.one = -1
    rewrite [Turn.Direction.branchCarry_of_not_before Turn.Direction.one Turn.Direction.one
      (Turn.Direction.before_irrefl Turn.Direction.one)]
    omega0

/-- The descending raw readings are taken from the four actual reversed field edges. -/
def reverseRaw (boundaries : Sector.Boundaries) (vector : Vector3 Rational) : Int :=
  let prepared := preparations boundaries vector
  (reverseWord.map (fun index => (prepared.get index).edge.reverse.doubledWinding)).foldl
    Int.add 0

/-- Reversing each actual edge and its chronological order negates the original raw index. -/
theorem reverseRaw_eq (boundaries : Sector.Boundaries) (vector : Vector3 Rational) :
    reverseRaw boundaries vector =
      -(word.map (fun index => ((preparations boundaries vector).get index).edge.doubledWinding)).foldl Int.add 0 := by
  change (((0 + ((preparations boundaries vector).get 3).edge.reverse.doubledWinding) +
    ((preparations boundaries vector).get 2).edge.reverse.doubledWinding) +
    ((preparations boundaries vector).get 1).edge.reverse.doubledWinding) +
    ((preparations boundaries vector).get 0).edge.reverse.doubledWinding =
      -((((0 + ((preparations boundaries vector).get 0).edge.doubledWinding) +
        ((preparations boundaries vector).get 1).edge.doubledWinding) +
        ((preparations boundaries vector).get 2).edge.doubledWinding) +
        ((preparations boundaries vector).get 3).edge.doubledWinding)
  rewrite [Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse,
    Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse,
    Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse,
    Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse]
  omega0

/-- The actual reversed raw index equals four times the signed descending lift. -/
theorem reverseRaw_eq_four_mul (boundaries : Sector.Boundaries)
    (source : Sector.Boundaries.Preparations boundaries) (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    reverseRaw boundaries vector = 4 * (reverseWholeTurn boundaries source vector tangent nonzero).winding := by
  have raw := raw_eq_four_mul boundaries source vector tangent nonzero
  have winding := winding_eq boundaries source original vector tangent nonzero
  rewrite [reverseRaw_eq, reverseWholeTurn_eq_negative boundaries source original vector tangent nonzero]
  change -_ = 4 * (-1 : Int)
  omega0

/-- The descending field lift determines its correction to the zero return branch. -/
def reverseCorrection (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    Turn.Lifted.Correction (reverseWholeTurn boundaries source vector tangent nonzero)
      (Turn.Lifted.zero (by decide)) := by
  have same := reverseWholeTurn_eq_negative boundaries source original vector tangent nonzero
  have directions := congrArg Turn.Lifted.direction same
  exact Turn.Lifted.Correction.ofDirections _ _ directions

/-- The descending lift's signed correction to the zero branch is positive one. -/
theorem reverseCorrection_value (boundaries : Sector.Boundaries)
    (source : Sector.Boundaries.Preparations boundaries) (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    (reverseCorrection boundaries source original vector tangent nonzero).value = 1 := by
  have reading := (reverseCorrection boundaries source original vector tangent nonzero).value_eq
  have winding := congrArg Turn.Lifted.winding
    (reverseWholeTurn_eq_negative boundaries source original vector tangent nonzero)
  change (reverseWholeTurn boundaries source vector tangent nonzero).winding = -1 at winding
  change _ = (0 : Int) - (reverseWholeTurn boundaries source vector tangent nonzero).winding at reading
  omega0

/-- Compute the correction from the actual field lift to its zero return branch. -/
def correction (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    Turn.Lifted.Correction (wholeTurn boundaries source vector tangent nonzero) (Turn.Lifted.zero (by decide)) := by
  let reductions := Reductions.ofComparisons original
  have same := (wholeTurn_eq_source boundaries source original vector tangent nonzero).trans reductions.wholeTurn_eq
  have directions := congrArg Turn.Lifted.direction same
  exact Turn.Lifted.Correction.ofDirections _ _ directions

/-- The correction computed from the independently scanned field lift is minus one. -/
theorem correction_value (boundaries : Sector.Boundaries) (source : Sector.Boundaries.Preparations boundaries)
    (original : Sector.Boundaries.Comparisons source)
    (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    (correction boundaries source original vector tangent nonzero).value = -1 := by
  have reading := (correction boundaries source original vector tangent nonzero).value_eq
  have winding := winding_eq boundaries source original vector tangent nonzero
  change _ = 0 - (wholeTurn boundaries source vector tangent nonzero).winding at reading
  omega0

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-- The actual field correction cancels the independently integrated original hemisphere output.

The retained hemisphere programs and their period comparison supply the
curvature side. The signed correction comes from the four actual transported
field scans and preserves the original boundary preparations.
-/
def filled_balance (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint Cells.Integral.boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : Equivalence.NamedEquivalent
    (CoherentNamed.add Winding.hemisphereOutput
      (intMultiple (correction Cells.Integral.boundaries Cells.Integral.preparations Winding.comparisons
        vector tangent nonzero).value Atlas.circleOutput)).name (CoherentNamed.Coherence.exact 0).name := by
  have negative : Equivalence.NamedEquivalent
      (intMultiple (correction Cells.Integral.boundaries Cells.Integral.preparations Winding.comparisons
        vector tangent nonzero).value Atlas.circleOutput).name (CoherentNamed.neg Atlas.circleOutput).name := by
    rewrite [correction_value]
    exact intMultiple_neg_one Atlas.circleOutput
  exact (Congruence.coherentAdd_respects Winding.hemisphereOutput Atlas.circleOutput _ _
    Winding.curvature_period negative).trans (Arithmetic.Neg.coherentAdd_neg_right Atlas.circleOutput)

/-- The descending correction balances the negative of the original hemisphere output.

The negative curvature name uses the original retained hemisphere and its
period comparison. This does not assert a physical opposite-hemisphere construction.
-/
def reverse_filled_balance (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (basePoint Cells.Integral.boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) : Equivalence.NamedEquivalent
    (CoherentNamed.add (CoherentNamed.neg Winding.hemisphereOutput)
      (intMultiple (reverseCorrection Cells.Integral.boundaries Cells.Integral.preparations Winding.comparisons
        vector tangent nonzero).value Atlas.circleOutput)).name (CoherentNamed.Coherence.exact 0).name := by
  have positive : Equivalence.NamedEquivalent
      (intMultiple (reverseCorrection Cells.Integral.boundaries Cells.Integral.preparations Winding.comparisons
        vector tangent nonzero).value Atlas.circleOutput).name Atlas.circleOutput.name := by
    rewrite [reverseCorrection_value]
    exact Arithmetic.Add.coherentAdd_zero_right Atlas.circleOutput
  exact (Congruence.coherentAdd_respects (CoherentNamed.neg Winding.hemisphereOutput)
    (CoherentNamed.neg Atlas.circleOutput) _ _
    (Coherent.Additive.coherentNeg_respects _ _ Winding.curvature_period) positive).trans
      (Arithmetic.Neg.coherentAdd_neg_left Atlas.circleOutput)

end Purelib.Geometry.Space.Sphere.Equator.TransportWinding
