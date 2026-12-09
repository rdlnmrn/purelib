module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
public import Purelib.Geometry.Plane.Point.Vector.Pivot
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Surface.Triangulation.Incidence.Sum
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite half-plane fillings of original paths

The supplied original triangulation and checked occurrence tables retain
their bounded corners, boundary slots and internal pairs. Each slot reads
one original polynomial path and its stored independent comparison. Local
whole-edge certificates or true coordinate products prove face cancellation; actual reversed polynomial
paths cancel internal pairs. No filling-existence or source-integral claim
is part of this finite geometric result.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr mem_ofFn ofFn_succ ofFn_blocks)
open Purelib.Data.Fin (block)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Winding (Comparison Reversal)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {parameter : Rational}

/-- The exact stored original polynomial path bank, indexed by the original bounded slot codes. -/
abbrev Paths (owner : Stokes.Triangulation vertexCount faceCount) := VectorData PolynomialEdge (slotCount owner)

/-- Read the same stored original polynomial path at its original edge-cell slot. -/
@[expose] def path (paths : Paths owner) (slot : Slot owner) : PolynomialEdge := paths slot.code

/-- Original scan caches form the existing dependent-vector family over those exact stored polynomial paths. -/
abbrev Comparisons (paths : Paths owner) (parameter : Rational) :=
  DependentVector (fun index => Comparison (paths index) parameter)

/-- Read the supplied comparison at its same original bounded slot without rescanning or normalizing endpoints. -/
@[expose] def comparison {paths : Paths owner} (comparisons : Comparisons paths parameter) (slot : Slot owner) :
    Comparison (path paths slot) parameter := comparisons.get slot.code

/-- The actual original slot's retained geometric crossing count. -/
@[expose] def crossings {paths : Paths owner} (comparisons : Comparisons paths parameter) (slot : Slot owner) : Int :=
  (comparison comparisons slot).traversal.crossings

/-- All original paths use the same unit parameter endpoints while retaining their distinct coefficient tables. -/
abbrev UnitParameters (paths : Paths owner) : Prop :=
  ∀ slot, (path paths slot).start = 0 ∧ (path paths slot).stop = 1

/-- Every original path has the original vertex-bank values at its actual oriented endpoints. -/
abbrev Endpoints (paths : Paths owner) (vertices : Fin vertexCount → Pair Rational parameter) : Prop :=
  ∀ slot, value (path paths slot) parameter (path paths slot).start = vertices slot.edge.start ∧
    value (path paths slot) parameter (path paths slot).stop = vertices slot.edge.finish

/-- Both actual polynomial paths of each internal cell are related by the genuine reverse parameter substitution. -/
abbrev Opposite (paths : Paths owner) : Prop := ∀ index : Fin owner.internalEdges.length,
  path paths (.interior index true) = (path paths (.interior index false)).affine 1 (-1) 0 1

/-- Genuine original whole-edge certificates select one common coordinate axis per original face.

This is a dependent function type over the existing certificates, not a
second half-plane record. Each corner uses the comparison stored at its
exact matched original slot; different faces may select different axes.
-/
abbrev Certificates {paths : Paths owner} (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    (imaginary : Fin faceCount → Bool) : Type := ∀ corner : Corner owner,
  if imaginary corner.face then
    StrictSign (path paths (checked.slot corner)).imagPart (comparison comparisons (checked.slot corner)).interval
  else StrictSign (path paths (checked.slot corner)).realPart (comparison comparisons (checked.slot corner)).interval

/-- True coordinate products retain every original corner's matched path and independent scan.

Each face selects one coordinate axis, while every whole original edge
keeps the positive product with its own actual initial value. Physical
endpoint meetings then derive the common face sign without requiring a
conservative strict-sign checker to succeed.
-/
abbrev CoordinateProducts {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) (imaginary : Fin faceCount → Bool) : Prop :=
  ∀ corner : Corner owner,
    Comparison.CoordinateProducts (comparison comparisons (checked.slot corner)) (imaginary corner.face)

/-- Original strict certificates supply the same actual whole-edge coordinate products. -/
theorem coordinateProducts_of_certificates {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) (imaginary : Fin faceCount → Bool)
    (certificates : Certificates checked comparisons imaginary) : CoordinateProducts checked comparisons imaginary := by
  intro corner
  have actual := certificates corner
  cases selected : imaginary corner.face
  · rewrite [selected] at actual
    intro time inside
    exact actual.eval_mul_pos
      ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, (comparison comparisons (checked.slot corner)).interval.valid⟩
      inside
  · rewrite [selected] at actual
    intro time inside
    exact actual.eval_mul_pos
      ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, (comparison comparisons (checked.slot corner)).interval.valid⟩
      inside

/-- Actual face-center floors and true edge displacements construct the same original semantic half-plane filling.

Each original face selects the larger coordinate square of its supplied
center. Every original edge value is within one quarter of that center's
positive squared floor. Both endpoints of each required product therefore
lie in the same genuine coordinate half-plane; no scan or desired count is
supplied or constructed by this proof.
-/
theorem coordinateProducts_of_displacement {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) (centers : VectorData (Point Rational) faceCount)
    (lower : Fin faceCount → Rational) (positive : ∀ face, 0 < lower face)
    (floor : ∀ face, lower face ≤ (centers face).x ^ 2 + (centers face).y ^ 2)
    (near : ∀ (corner : Corner owner) time, (comparison comparisons (checked.slot corner)).interval.Contains time →
      ((value (path paths (checked.slot corner)) parameter time).re - (centers corner.face).x) ^ 2 +
        ((value (path paths (checked.slot corner)) parameter time).im - (centers corner.face).y) ^ 2 <
          lower corner.face / 4) :
    CoordinateProducts checked comparisons (fun face => Pivot.axis (centers face)) := by
  intro corner time inside
  let original := comparison comparisons (checked.slot corner)
  let first : Point Rational := ⟨(path paths (checked.slot corner)).realPart.eval original.interval.lower,
    (path paths (checked.slot corner)).imagPart.eval original.interval.lower⟩
  let last : Point Rational := ⟨(path paths (checked.slot corner)).realPart.eval time,
    (path paths (checked.slot corner)).imagPart.eval time⟩
  have firstNear := near corner original.interval.lower
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, original.interval.valid⟩
  have lastNear := near corner time inside
  have product := Pivot.products_positive_of_displacements (centers corner.face) first last (lower corner.face)
    (positive corner.face) (floor corner.face) firstNear lastNear
  change 0 < (if Pivot.axis (centers corner.face) then (path paths (checked.slot corner)).imagPart
      else (path paths (checked.slot corner)).realPart).eval original.interval.lower *
    (if Pivot.axis (centers corner.face) then (path paths (checked.slot corner)).imagPart
      else (path paths (checked.slot corner)).realPart).eval time
  cases selected : Pivot.axis (centers corner.face) with
  | false =>
      rewrite [selected] at product
      exact product
  | true =>
      rewrite [selected] at product
      exact product

/-- The independently retained crossing sum on the original boundary-slot bank. -/
@[expose] def boundaryCrossings {paths : Paths owner} (comparisons : Comparisons paths parameter) : Int :=
  sumFin (fun index => crossings comparisons (.boundary index))

/-- Actual original vertex readbacks identify the end of a face edge with the next original edge's source. -/
private theorem meeting {paths : Paths owner} (checked : Incidence gluing)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (corner : Corner owner) :
    value (path paths (checked.slot corner)) parameter (path paths (checked.slot corner)).stop =
      value (path paths (checked.slot corner.next)) parameter (path paths (checked.slot corner.next)).start := by
  have first := (endpoints (checked.slot corner)).2
  have second := (endpoints (checked.slot corner.next)).1
  rewrite [checked.slot_edge] at first second
  exact first.trans second.symm

/-- A face's three actual original scans telescope to zero from its supplied common-axis whole-edge witnesses. -/
theorem face_crossings_eq_zero {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (imaginary : Fin faceCount → Bool)
    (certificates : Certificates checked comparisons imaginary) (face : Fin faceCount) :
    crossings comparisons (checked.slot ⟨face, 0⟩) + crossings comparisons (checked.slot ⟨face, 1⟩) +
      crossings comparisons (checked.slot ⟨face, 2⟩) = 0 := by
  have first := certificates ⟨face, 0⟩
  have second := certificates ⟨face, 1⟩
  have third := certificates ⟨face, 2⟩
  cases axis : imaginary face
  · rewrite [axis] at first second third
    exact Comparison.triangle_crossings_eq_zero_of_real _ _ _ first second third
      (meeting checked endpoints ⟨face, 0⟩) (meeting checked endpoints ⟨face, 1⟩)
      (meeting checked endpoints ⟨face, 2⟩)
  · rewrite [axis] at first second third
    exact Comparison.triangle_crossings_eq_zero_of_imaginary _ _ _ first second third

/-- Genuine whole-edge products derive each original face's independent scan cancellation. -/
theorem face_crossings_eq_zero_of_coordinate_products {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) (face : Fin faceCount) :
    crossings comparisons (checked.slot ⟨face, 0⟩) + crossings comparisons (checked.slot ⟨face, 1⟩) +
      crossings comparisons (checked.slot ⟨face, 2⟩) = 0 :=
  Comparison.triangle_crossings_eq_zero_of_coordinate_products _ _ _ (imaginary face)
    (products ⟨face, 0⟩) (products ⟨face, 1⟩) (products ⟨face, 2⟩)
    (meeting checked endpoints ⟨face, 0⟩) (meeting checked endpoints ⟨face, 1⟩)
    (meeting checked endpoints ⟨face, 2⟩)

/-- Both independently supplied internal scans cancel under their actual original reverse polynomial relation. -/
theorem opposite_crossings {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (opposite : Opposite paths) (index : Fin owner.internalEdges.length) :
    crossings comparisons (.interior index true) = -crossings comparisons (.interior index false) := by
  let forward := comparison comparisons (.interior index false)
  let backward := comparison comparisons (.interior index true)
  have initial : (1 : Rational) + -1 * 0 = (path paths (.interior index false)).reverse.start := by
    change (1 : Rational) + -1 * 0 = (path paths (.interior index false)).stop
    rewrite [(unit (.interior index false)).2]
    decide
  have terminal : (1 : Rational) + -1 * 1 = (path paths (.interior index false)).reverse.stop := by
    change (1 : Rational) + -1 * 1 = (path paths (.interior index false)).start
    rewrite [(unit (.interior index false)).1]
    decide
  have reading := (Reversal.ofComparison forward).affine_crossings (backward.cast (opposite index))
    (by decide : (-1 : Rational) ≠ 0) initial terminal
  exact (Comparison.cast_crossings backward (opposite index)).symm.trans reading

/-- The original bounded incidence sums the derived local counts and both actual opposite scan caches. -/
private theorem boundary_crossings_of_faces {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter)
    (internal : ∀ index : Fin owner.internalEdges.length,
      crossings comparisons (.interior index false) + crossings comparisons (.interior index true) = 0)
    (faceZero : ∀ face : Fin faceCount,
      crossings comparisons (checked.slot ⟨face, 0⟩) + crossings comparisons (checked.slot ⟨face, 1⟩) +
        crossings comparisons (checked.slot ⟨face, 2⟩) = 0) : boundaryCrossings comparisons = 0 := by
  have faces := sumFin_congr faceZero
  have pairs := sumFin_congr internal
  have incidence := checked.sum_slots (crossings comparisons)
  rewrite [sumFin_zero] at faces pairs
  change _ = boundaryCrossings comparisons + _ at incidence
  omega0

/-- A supplied finite original half-plane filling has zero total independently scanned boundary crossings.

The proof first cancels each face from actual strict certificates, then
uses the same original bounded incidence bijection. Internal cancellations
come from the two supplied actual reverse paths and their retained scans.
-/
theorem boundary_crossings_eq_zero {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (certificates : Certificates checked comparisons imaginary) :
    boundaryCrossings comparisons = 0 := by
  exact boundary_crossings_of_faces checked comparisons
    (fun index => by
      have reading := opposite_crossings comparisons unit opposite index
      omega0)
    (face_crossings_eq_zero checked comparisons endpoints imaginary certificates)

/-- Actual whole-coordinate products derive zero independently scanned boundary count through original incidence. -/
theorem boundary_crossings_eq_zero_of_coordinate_products {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (products : CoordinateProducts checked comparisons imaginary) :
    boundaryCrossings comparisons = 0 := by
  exact boundary_crossings_of_faces checked comparisons
    (fun index => by
      have reading := opposite_crossings comparisons unit opposite index
      omega0)
    (face_crossings_eq_zero_of_coordinate_products checked comparisons endpoints imaginary products)

/-- The same original boundary raw programs retain all endpoint phases and the original factor four. -/
theorem boundary_raw_eq {paths : Paths owner} (comparisons : Comparisons paths parameter) :
    sumFin (fun index => (path paths (.boundary index)).doubledWinding) =
      sumFin (fun index =>
        Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).stop -
          Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).start) +
        4 * boundaryCrossings comparisons := by
  exact (sumFin_congr (fun index => (comparison comparisons (.boundary index)).raw_eq)).trans
    ((sumFin_add _ _).trans (congrArg (fun reading : Int => _ + reading) (sumFin_mul_left 4 _)))

/-- Original endpoint phase differences cancel through the same retained finite occurrence bijection. -/
theorem boundary_phases_eq_zero {paths : Paths owner} (checked : Incidence gluing)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices) :
    sumFin (fun index =>
      Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).stop -
        Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).start) = 0 := by
  let phase (point : Pair Rational parameter) := Cut.quarterPhase
    (Sign.ofCoordinate point.re) (Sign.ofCoordinate point.im)
  have each (index : Fin owner.boundary.length) :
      Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).stop -
          Winding.quarterPhase (path paths (.boundary index)) (path paths (.boundary index)).start =
        phase (vertices (Slot.boundary (owner := owner) index).edge.finish) -
          phase (vertices (Slot.boundary (owner := owner) index).edge.start) :=
    congrArg₂ (· - ·) (congrArg phase (endpoints (.boundary index)).2)
      (congrArg phase (endpoints (.boundary index)).1)
  exact (sumFin_congr each).trans (checked.boundary_difference_eq_zero (fun vertex => phase (vertices vertex)))

/-- The actual boundary raw-index sum is zero for a supplied finite original half-plane filling. -/
theorem boundary_raw_eq_zero {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (certificates : Certificates checked comparisons imaginary) :
    sumFin (fun index => (path paths (.boundary index)).doubledWinding) = 0 := by
  have raw := boundary_raw_eq comparisons
  rewrite [boundary_phases_eq_zero checked endpoints,
    boundary_crossings_eq_zero checked comparisons endpoints unit opposite imaginary certificates] at raw
  exact raw

/-- The same independently retained raw programs cancel from true coordinate products and original incidence. -/
theorem boundary_raw_eq_zero_of_coordinate_products {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (products : CoordinateProducts checked comparisons imaginary) :
    sumFin (fun index => (path paths (.boundary index)).doubledWinding) = 0 := by
  have raw := boundary_raw_eq comparisons
  rewrite [boundary_phases_eq_zero checked endpoints,
    boundary_crossings_eq_zero_of_coordinate_products checked comparisons endpoints unit opposite
      imaginary products] at raw
  exact raw

/-- The actual endpoint caches of consecutive original face occurrences have the same normalized direction. -/
private theorem meeting_direction {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (corner : Corner owner) :
    (comparison comparisons (checked.slot corner)).traversal.terminal.direction =
      (comparison comparisons (checked.slot corner.next)).traversal.initial.direction := by
  apply Sample.direction_eq_of_source_eq
  rewrite [(comparison comparisons (checked.slot corner)).stop_eq,
    (comparison comparisons (checked.slot corner.next)).start_eq]
  exact meeting checked endpoints corner

/-- Endpoint meetings and the derived actual face count determine the complete retained lifted face turn. -/
private theorem face_turn_of_crossings {paths : Paths owner} (positive : 0 < parameter) (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (face : Fin faceCount)
    (counts : crossings comparisons (checked.slot ⟨face, 0⟩) + crossings comparisons (checked.slot ⟨face, 1⟩) +
      crossings comparisons (checked.slot ⟨face, 2⟩) = 0) :
    Lifted.compose (Lifted.compose (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.turn
      (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.turn)
      (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.turn = Lifted.zero positive := by
  have first := meeting_direction checked comparisons endpoints ⟨face, 0⟩
  have second := meeting_direction checked comparisons endpoints ⟨face, 1⟩
  have closing := meeting_direction checked comparisons endpoints ⟨face, 2⟩
  change (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.crossings +
    (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.crossings +
      (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.crossings = 0 at counts
  change (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.terminal.direction =
    (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.initial.direction at first
  change (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.terminal.direction =
    (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.initial.direction at second
  change (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.terminal.direction =
    (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.initial.direction at closing
  let a := Lifted.positiveTurn positive (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.initial.direction
  let b := Lifted.positiveTurn positive (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.initial.direction
  let c := Lifted.positiveTurn positive (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.initial.direction
  let x := Lifted.integerTurns positive (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.crossings
  let y := Lifted.integerTurns positive (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.crossings
  let z := Lifted.integerTurns positive (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.crossings
  dsimp only [Traversal.turn]
  rewrite [first, second, closing]
  change Lifted.compose
    (Lifted.compose (Lifted.compose (Lifted.compose a.inverse b) x) (Lifted.compose (Lifted.compose b.inverse c) y))
    (Lifted.compose (Lifted.compose c.inverse a) z) = _
  rewrite [Lifted.compose_interchange (Lifted.compose a.inverse b) x (Lifted.compose b.inverse c) y,
    Lifted.displacement_compose, Lifted.integerTurns_compose, Lifted.compose_interchange,
    Lifted.displacement_compose, Lifted.integerTurns_compose, Lifted.inverse_compose, Lifted.zero_compose, counts]
  rfl

/-- One actual original face has zero complete lifted displacement from its common half-plane certificates.

Original endpoint normalization caches meet through the supplied original
vertex bank. The three independently scanned crossing counts cancel by
the genuine whole-edge sign certificates, including all axis endpoints.
-/
theorem face_turn_eq_zero {paths : Paths owner} (positive : 0 < parameter) (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (imaginary : Fin faceCount → Bool)
    (certificates : Certificates checked comparisons imaginary) (face : Fin faceCount) :
    Lifted.compose (Lifted.compose (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.turn
      (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.turn)
      (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.turn = Lifted.zero positive := by
  exact face_turn_of_crossings positive checked comparisons endpoints face
    (face_crossings_eq_zero checked comparisons endpoints imaginary certificates face)

/-- Genuine coordinate products and actual endpoint meetings derive the complete original face turn zero. -/
theorem face_turn_eq_zero_of_coordinate_products {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) (face : Fin faceCount) :
    Lifted.compose (Lifted.compose (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.turn
      (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.turn)
      (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.turn = Lifted.zero positive := by
  exact face_turn_of_crossings positive checked comparisons endpoints face
    (face_crossings_eq_zero_of_coordinate_products checked comparisons endpoints imaginary products face)

/-- Original internal scans have inverse turns from their genuine reversed polynomial paths. -/
theorem opposite_turns {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (opposite : Opposite paths) (index : Fin owner.internalEdges.length) :
    (comparison comparisons (.interior index true)).traversal.turn =
      (comparison comparisons (.interior index false)).traversal.turn.inverse := by
  let forward := comparison comparisons (.interior index false)
  let backward := comparison comparisons (.interior index true)
  have initial : (1 : Rational) + -1 * 0 = (path paths (.interior index false)).reverse.start := by
    change (1 : Rational) + -1 * 0 = (path paths (.interior index false)).stop
    rewrite [(unit (.interior index false)).2]
    decide
  have terminal : (1 : Rational) + -1 * 1 = (path paths (.interior index false)).reverse.stop := by
    change (1 : Rational) + -1 * 1 = (path paths (.interior index false)).start
    rewrite [(unit (.interior index false)).1]
    decide
  have reading := (Reversal.ofComparison forward).affine_turn_eq (backward.cast (opposite index))
    (by decide : (-1 : Rational) ≠ 0) initial terminal
  exact (Comparison.cast_turn (opposite index) backward).symm.trans reading

/-- The original row-major corner enumeration retains each face's three actual bounded slot occurrences. -/
private theorem face_occurrences (checked : Incidence gluing) :
    checked.faceOccurrences = (List.ofFn (fun face : Fin faceCount =>
      [checked.slot ⟨face, 0⟩, checked.slot ⟨face, 1⟩, checked.slot ⟨face, 2⟩])).flatten := by
  rewrite [Incidence.faceOccurrences, ofFn_blocks]
  apply congrArg List.flatten
  apply ofFn_congr
  intro face
  have each (column : Fin 3) : Corner.ofCode owner (block face column) = ⟨face, column⟩ := by
    have code : (⟨face, column⟩ : Corner owner).code = block face column := by
      apply Fin.ext
      rfl
    rewrite [← code]
    exact Corner.ofCode_code _
  rewrite [ofFn_succ, ofFn_succ, ofFn_succ, List.ofFn_zero,
    each, each, each]
  rfl

/-- Local derived face turns sew through the same original incidence and opposite path caches. -/
private theorem boundary_turn_of_faces {paths : Paths owner} (positive : 0 < parameter) (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter)
    (internal : ∀ index : Fin owner.internalEdges.length,
      (comparison comparisons (.interior index true)).traversal.turn =
        (comparison comparisons (.interior index false)).traversal.turn.inverse)
    (faceZero : ∀ face : Fin faceCount,
      Lifted.compose (Lifted.compose (comparison comparisons (checked.slot ⟨face, 0⟩)).traversal.turn
        (comparison comparisons (checked.slot ⟨face, 1⟩)).traversal.turn)
        (comparison comparisons (checked.slot ⟨face, 2⟩)).traversal.turn = Lifted.zero positive) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive := by
  let turn (slot : Slot owner) := (comparison comparisons slot).traversal.turn
  have faces : Lifted.sum positive turn checked.faceOccurrences = Lifted.zero positive := by
    rewrite [face_occurrences, Lifted.sum_flatten]
    have each : ∀ entries ∈ List.ofFn (fun face : Fin faceCount =>
        [checked.slot ⟨face, 0⟩, checked.slot ⟨face, 1⟩, checked.slot ⟨face, 2⟩]),
        Lifted.sum positive turn entries = Lifted.zero positive := by
      intro entries member
      obtain ⟨face, same⟩ := mem_ofFn.mp member
      cases same
      change Lifted.compose (turn _) (Lifted.compose (turn _) (Lifted.compose (turn _) (Lifted.zero positive))) = _
      rewrite [Lifted.compose_zero, ← Lifted.compose_assoc]
      exact faceZero face
    exact (Lifted.sum_congr positive _ _ _ each).trans (Lifted.sum_zero positive _)
  have pairs : ∀ pair ∈ Slot.internalPairs owner, Lifted.compose (turn pair.1) (turn pair.2) =
      Lifted.zero positive := by
    intro pair member
    rcases pair with ⟨first, second⟩
    have shape := Slot.internalPairs_shape first second member
    cases first with
    | boundary index => exact shape.elim
    | interior index reversed =>
        cases reversed with
        | false =>
            cases shape
            change Lifted.compose (comparison comparisons (.interior index false)).traversal.turn
              (comparison comparisons (.interior index true)).traversal.turn = _
            rewrite [internal index]
            exact Lifted.compose_inverse _
        | true => exact shape.elim
  exact (Lifted.sum_sewn_eq positive turn checked.faceOccurrences (Slot.boundaryOccurrences owner)
    (Slot.internalPairs owner) checked.occurrence_permutation pairs).symm.trans faces

/-- Original half-plane face witnesses and the checked incidence permutation derive zero outer lifted displacement.

Every corner occurrence is retained through the original finite bijection.
The two original internal orientations cancel by their actual reverse
polynomial relation, using both supplied independent comparison caches.
-/
theorem boundary_turn_eq_zero {paths : Paths owner} (positive : 0 < parameter) (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (certificates : Certificates checked comparisons imaginary) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive := by
  exact boundary_turn_of_faces positive checked comparisons (opposite_turns comparisons unit opposite)
    (face_turn_eq_zero positive checked comparisons endpoints imaginary certificates)

/-- True coordinate products sew the same independently scanned finite boundary to zero.

Actual physical endpoint meetings derive each local face cancellation.
The original bounded incidence permutation and genuine opposite polynomial
paths then cancel internal occurrences without a supplied balance premise.
-/
theorem boundary_turn_eq_zero_of_coordinate_products {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive := by
  exact boundary_turn_of_faces positive checked comparisons (opposite_turns comparisons unit opposite)
    (face_turn_eq_zero_of_coordinate_products positive checked comparisons endpoints imaginary products)

/-- A separately retained original scan has the inverse turn of its actual reversed filling-edge polynomial. -/
theorem reference_turn_eq_inverse {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (slot : Slot owner) {reference : PolynomialEdge}
    (referenceComparison : Comparison reference parameter)
    (opposite : reference = (path paths slot).affine 1 (-1) 0 1) :
    referenceComparison.traversal.turn = (comparison comparisons slot).traversal.turn.inverse := by
  have initial : (1 : Rational) + -1 * 0 = (path paths slot).reverse.start := by
    change (1 : Rational) + -1 * 0 = (path paths slot).stop
    rewrite [(unit slot).2]
    decide
  have terminal : (1 : Rational) + -1 * 1 = (path paths slot).reverse.stop := by
    change (1 : Rational) + -1 * 1 = (path paths slot).start
    rewrite [(unit slot).1]
    decide
  have reading := (Reversal.ofComparison (comparison comparisons slot)).affine_turn_eq
    (referenceComparison.cast opposite) (by decide : (-1 : Rational) ≠ 0) initial terminal
  exact (Comparison.cast_turn opposite referenceComparison).symm.trans reading

/-- The same original outer occurrence partition reads the derived finite boundary cancellation. -/
private theorem outer_turns_of_boundary {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths)
    (zero : Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (referenceOpposite : ∀ pair ∈ pairs, referencePaths pair.2 = (path paths pair.1).affine 1 (-1) 0 1) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => (referenceComparisons item).traversal.turn) referenceWord := by
  let turn (slot : Slot owner) := (comparison comparisons slot).traversal.turn
  let referenceTurn (item : Item) := (referenceComparisons item).traversal.turn
  have paired : Lifted.sum positive turn (pairs.map Prod.fst) =
      (Lifted.sum positive referenceTurn referenceWord).inverse := by
    rewrite [reference_eq, Lifted.sum_map, Lifted.sum_map, Lifted.inverse_sum]
    apply Lifted.sum_congr
    intro pair member
    have reading := reference_turn_eq_inverse comparisons unit pair.1 (referenceComparisons pair.2)
      (referenceOpposite pair member)
    exact ((congrArg Lifted.inverse reading).trans (Lifted.inverse_inverse _)).symm
  rewrite [Lifted.sum_permutation positive turn partition, Lifted.sum_append, paired] at zero
  have cancelled := congrArg (fun total => Lifted.compose total (Lifted.sum positive referenceTurn referenceWord)) zero
  rewrite [Lifted.compose_assoc, Lifted.inverse_compose, Lifted.compose_zero, Lifted.zero_compose] at cancelled
  exact cancelled

/-- A supplied actual finite filling identifies the two separately retained outer scan folds.

The original face and internal-edge certificates first derive zero total
boundary turn. Each reference occurrence then consumes its own original
comparison and its genuine reverse-polynomial relation to the paired
original boundary occurrence. The ordered occurrence partition derives
the outer equality; no turn, raw or winding equality is an input. Physical
path adjacency remains the original endpoint certificate of each word.
-/
theorem outer_turns_eq {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : Opposite paths) (imaginary : Fin faceCount → Bool)
    (certificates : Certificates checked comparisons imaginary) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (referenceOpposite : ∀ pair ∈ pairs, referencePaths pair.2 = (path paths pair.1).affine 1 (-1) 0 1) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => (referenceComparisons item).traversal.turn) referenceWord := by
  exact outer_turns_of_boundary positive comparisons unit
    (boundary_turn_eq_zero positive checked comparisons endpoints unit opposite imaginary certificates)
    left referencePaths referenceComparisons pairs referenceWord reference_eq partition referenceOpposite

/-- Genuine semantic half-plane fillings compare both retained outer path words.

Whole-edge products derive each actual local count. The same original
incidence and physical reverse-polynomial occurrences then identify the
outer full lifted turns, including their independently scanned windings.
No outer turn, correction total or source-integral equality is supplied.
-/
theorem outer_turns_eq_of_coordinate_products {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : Opposite paths) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary)
    (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (referenceOpposite : ∀ pair ∈ pairs, referencePaths pair.2 = (path paths pair.1).affine 1 (-1) 0 1) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => (referenceComparisons item).traversal.turn) referenceWord := by
  exact outer_turns_of_boundary positive comparisons unit
    (boundary_turn_eq_zero_of_coordinate_products positive checked comparisons endpoints
      unit opposite imaginary products)
    left referencePaths referenceComparisons pairs referenceWord reference_eq partition referenceOpposite

/-- A genuine finite half-plane filling derives zero total correction for its actual boundary branches.

Each original branch retains the supplied vertex lift at its initial ray
and the complete independently scanned path. Its computed terminal
correction reads both endpoint windings and those original crossings.
The checked incidence cancels endpoint occurrences, while the actual
whole-edge certificates and reverse paths cancel the crossing sums.
No correction total, boundary turn or source-integral equality is an input.
-/
theorem boundary_correction_sum_eq_zero {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths) (opposite : Opposite paths)
    (imaginary : Fin faceCount → Bool) (certificates : Certificates checked comparisons imaginary)
    (endpoint : Fin vertexCount → Lifted parameter)
    (branches : ∀ slot : Slot owner, Branch (comparison comparisons slot).traversal (endpoint slot.edge.start))
    (terminal_eq : ∀ slot : Slot owner,
      (endpoint slot.edge.finish).direction = (comparison comparisons slot).traversal.terminal.direction) :
    (((Slot.boundaryOccurrences owner).map (fun slot =>
      ((branches slot).correction (endpoint slot.edge.finish) (terminal_eq slot)).value)).foldl Int.add 0) = 0 := by
  have each (index : Fin owner.boundary.length) :
      ((branches (.boundary index)).correction (endpoint (Slot.boundary (owner := owner) index).edge.finish)
        (terminal_eq (.boundary index))).value =
        (endpoint (Slot.boundary (owner := owner) index).edge.finish).winding -
          (endpoint (Slot.boundary (owner := owner) index).edge.start).winding -
            crossings comparisons (.boundary index) := by
    have actual := (branches (.boundary index)).correction_value
      (endpoint (Slot.boundary (owner := owner) index).edge.finish) (terminal_eq (.boundary index))
    change _ = _ - (_ + crossings comparisons (.boundary index)) at actual
    omega0
  have reading := sumFin_congr each
  rewrite [sumFin_sub, checked.boundary_difference_eq_zero (fun vertex => (endpoint vertex).winding)] at reading
  have counts := boundary_crossings_eq_zero checked comparisons endpoints unit opposite imaginary certificates
  change sumFin (fun index => crossings comparisons (.boundary index)) = 0 at counts
  rewrite [counts] at reading
  change ((List.ofFn (fun index => Slot.boundary (owner := owner) index)).map _).foldl Int.add 0 = 0
  rewrite [OfFn.Basic.map_ofFn]
  exact reading

/-- An actual filling side is opposite the effective orientation of one retained reference path.

A forward reference has the genuine reversed polynomial of the filling
side. A backward reference retains that same side polynomial and reverses
only its effective traversal. Both independent comparisons remain supplied.
-/
abbrev ReferenceRelation (paths : Paths owner) (slot : Slot owner) (reference : PolynomialEdge)
    (forward : Bool) : Prop :=
  if forward then reference = (path paths slot).affine 1 (-1) 0 1
  else reference = path paths slot

/-- Actual same-edge or reverse-polynomial geometry identifies both endpoint caches, signed cuts and raw programs.

The raw reading retains its original factor-four normalization. In the
reverse case the original descending comparison is a view of the supplied
whole scan; no additional scanner, endpoint normalization or path is built.
-/
theorem reference_readbacks {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (slot : Slot owner) {reference : PolynomialEdge}
    (referenceComparison : Comparison reference parameter) (forward : Bool)
    (related : ReferenceRelation paths slot reference forward) :
    referenceComparison.traversal.initial.direction =
        (if forward then (comparison comparisons slot).traversal.terminal.direction
        else (comparison comparisons slot).traversal.initial.direction) ∧
      referenceComparison.traversal.terminal.direction =
        (if forward then (comparison comparisons slot).traversal.initial.direction
        else (comparison comparisons slot).traversal.terminal.direction) ∧
      referenceComparison.traversal.crossings =
        (if forward then -(comparison comparisons slot).traversal.crossings
        else (comparison comparisons slot).traversal.crossings) ∧
      reference.doubledWinding =
        (if forward then -(path paths slot).doubledWinding else (path paths slot).doubledWinding) := by
  cases forward with
  | false =>
      change reference = path paths slot at related
      cases related
      have endpoints := referenceComparison.directions_eq (comparison comparisons slot)
      exact ⟨endpoints.1, endpoints.2, referenceComparison.crossings_eq (comparison comparisons slot), rfl⟩
  | true =>
      change reference = (path paths slot).affine 1 (-1) 0 1 at related
      let original := comparison comparisons slot
      have initial : (1 : Rational) + -1 * 0 = (path paths slot).reverse.start := by
        change (1 : Rational) + -1 * 0 = (path paths slot).stop
        rewrite [(unit slot).2]
        decide
      have terminal : (1 : Rational) + -1 * 1 = (path paths slot).reverse.stop := by
        change (1 : Rational) + -1 * 1 = (path paths slot).start
        rewrite [(unit slot).1]
        decide
      have endpoints := (Reversal.ofComparison original).affine_directions
        (referenceComparison.cast related) initial terminal
      have cuts := (Reversal.ofComparison original).affine_crossings
        (referenceComparison.cast related) (by decide : (-1 : Rational) ≠ 0) initial terminal
      have raw := (Reversal.ofComparison original).affine_raw_eq
        (referenceComparison.cast related) (by decide : (-1 : Rational) ≠ 0) initial terminal
      change ((path paths slot).affine 1 (-1) 0 1).doubledWinding =
        (path paths slot).reverse.doubledWinding at raw
      rewrite [← related] at raw
      have originalRaw := original.raw_eq
      have reversedRaw := original.reverse_raw_eq
      have negative : (path paths slot).reverse.doubledWinding = -(path paths slot).doubledWinding := by
        omega0
      exact ⟨(Comparison.cast_initial_direction referenceComparison related).symm.trans endpoints.1,
        (Comparison.cast_terminal_direction referenceComparison related).symm.trans endpoints.2,
        (Comparison.cast_crossings referenceComparison related).symm.trans cuts, raw.trans negative⟩

/-- A retained filling occurrence has the inverse complete turn of its actual signed reference occurrence. -/
theorem reference_signed_turn {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (slot : Slot owner) {reference : PolynomialEdge}
    (referenceComparison : Comparison reference parameter) (forward : Bool)
    (related : ReferenceRelation paths slot reference forward) :
    (comparison comparisons slot).traversal.turn =
      (if forward then referenceComparison.traversal.turn else referenceComparison.traversal.turn.inverse).inverse := by
  cases forward with
  | false =>
      change reference = path paths slot at related
      cases related
      exact ((comparison comparisons slot).turn_eq referenceComparison).trans
        (Lifted.inverse_inverse referenceComparison.traversal.turn).symm
  | true =>
      have actual := reference_turn_eq_inverse comparisons unit slot referenceComparison related
      exact ((congrArg Lifted.inverse actual).trans
        (Lifted.inverse_inverse (comparison comparisons slot).traversal.turn)).symm

/-- Derived local filling cancellation identifies the same original signed outer occurrence folds. -/
private theorem outer_signed_turns_of_boundary {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (comparisons : Comparisons paths parameter)
    (zero : Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (forward : Item → Bool) (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (pairedTurns : ∀ pair ∈ pairs, (comparison comparisons pair.1).traversal.turn =
      (if forward pair.2 then (referenceComparisons pair.2).traversal.turn
        else (referenceComparisons pair.2).traversal.turn.inverse).inverse) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => if forward item then (referenceComparisons item).traversal.turn
        else (referenceComparisons item).traversal.turn.inverse) referenceWord := by
  let turn (slot : Slot owner) := (comparison comparisons slot).traversal.turn
  let referenceTurn (item : Item) :=
    if forward item then (referenceComparisons item).traversal.turn
    else (referenceComparisons item).traversal.turn.inverse
  have paired : Lifted.sum positive turn (pairs.map Prod.fst) =
      (Lifted.sum positive referenceTurn referenceWord).inverse := by
    rewrite [reference_eq, Lifted.sum_map, Lifted.sum_map, Lifted.inverse_sum]
    apply Lifted.sum_congr
    intro pair member
    exact pairedTurns pair member
  rewrite [Lifted.sum_permutation positive turn partition, Lifted.sum_append, paired] at zero
  have cancelled := congrArg (fun total => Lifted.compose total (Lifted.sum positive referenceTurn referenceWord)) zero
  rewrite [Lifted.compose_assoc, Lifted.inverse_compose, Lifted.compose_zero, Lifted.zero_compose] at cancelled
  exact cancelled

/-- A genuine finite half-plane filling compares separately retained outer words with their actual reference signs.

Local coordinate products and physical endpoint meetings derive face
cancellation. Genuine internal reverse paths and the original occurrence
permutation then identify the signed reference fold. Each reference sign
is justified by same-edge or reverse-polynomial geometry, retaining its
whole independent scan rather than a desired turn or Euler premise.
-/
theorem outer_signed_turns_eq_of_coordinate_products {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : Opposite paths) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (forward : Item → Bool) (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (related : ∀ pair ∈ pairs, ReferenceRelation paths pair.1 (referencePaths pair.2) (forward pair.2)) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => if forward item then (referenceComparisons item).traversal.turn
        else (referenceComparisons item).traversal.turn.inverse) referenceWord :=
  outer_signed_turns_of_boundary positive comparisons
    (boundary_turn_eq_zero_of_coordinate_products positive checked comparisons endpoints unit opposite
      imaginary products)
    left referencePaths referenceComparisons forward pairs referenceWord reference_eq partition
    (fun pair member => reference_signed_turn comparisons unit pair.1 (referenceComparisons pair.2)
      (forward pair.2) (related pair member))

/-- Original strict face certificates sew the same signed reference occurrences without changing either scan bank. -/
theorem outer_signed_turns_eq {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : Opposite paths) (imaginary : Fin faceCount → Bool)
    (certificates : Certificates checked comparisons imaginary) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (forward : Item → Bool) (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (related : ∀ pair ∈ pairs, ReferenceRelation paths pair.1 (referencePaths pair.2) (forward pair.2)) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => if forward item then (referenceComparisons item).traversal.turn
        else (referenceComparisons item).traversal.turn.inverse) referenceWord :=
  outer_signed_turns_eq_of_coordinate_products positive checked comparisons endpoints unit opposite imaginary
    (coordinateProducts_of_certificates checked comparisons imaginary certificates)
    left referencePaths referenceComparisons forward pairs referenceWord reference_eq partition related

/-- Paired actual original occurrences traverse the same physical polynomial image in opposite unit directions.

The two independently retained polynomial tables may differ. This exact
proposition concerns their complete physical values and leaves the original
paths, comparisons and scan covers as separate supplied owners.
-/
abbrev OppositeValues (paths : Paths owner) (parameter : Rational) : Prop :=
  ∀ (index : Fin owner.internalEdges.length) time,
    value (path paths (.interior index true)) parameter time =
      value (path paths (.interior index false)) parameter (1 - time)

/-- Actual internal physical reversal and a genuine face half-plane derive both retained scans' signed readings. -/
private theorem opposite_readbacks_of_values {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) (unit : UnitParameters paths)
    (opposite : OppositeValues paths parameter) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) (index : Fin owner.internalEdges.length) :
    crossings comparisons (.interior index false) + crossings comparisons (.interior index true) = 0 ∧
      (comparison comparisons (.interior index true)).traversal.turn =
        (comparison comparisons (.interior index false)).traversal.turn.inverse ∧
      (path paths (.interior index false)).doubledWinding +
        (path paths (.interior index true)).doubledWinding = 0 := by
  let corner := checked.corner (.interior index false)
  have genuine := products corner
  rewrite [Incidence.slot_corner] at genuine
  exact (comparison comparisons (.interior index false)).reversal_readbacks_of_coordinate_products
    (comparison comparisons (.interior index true)) (imaginary corner.face) genuine
    (unit (.interior index false)) (unit (.interior index true)) (opposite index)

/-- Genuine physical reversal sews a finite original half-plane filling's actual crossing counts to zero.

Local zero counts follow from whole-edge coordinate products and physical
endpoint meetings. Independently scanned opposite internal occurrences
cancel by their full physical reversal before the original incidence sum
selects the actual outer boundary.
-/
theorem boundary_crossings_eq_zero_of_values {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths)
    (opposite : OppositeValues paths parameter) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) : boundaryCrossings comparisons = 0 := by
  exact boundary_crossings_of_faces checked comparisons
    (fun index => (opposite_readbacks_of_values checked comparisons unit opposite imaginary products index).1)
    (face_crossings_eq_zero_of_coordinate_products checked comparisons endpoints imaginary products)

/-- The same actual physical filling retains cancellation of every outer endpoint phase and raw factor-four term. -/
theorem boundary_raw_eq_zero_of_values {paths : Paths owner} (checked : Incidence gluing)
    (comparisons : Comparisons paths parameter) {vertices : Fin vertexCount → Pair Rational parameter}
    (endpoints : Endpoints paths vertices) (unit : UnitParameters paths)
    (opposite : OppositeValues paths parameter) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) :
    sumFin (fun index => (path paths (.boundary index)).doubledWinding) = 0 := by
  have raw := boundary_raw_eq comparisons
  rewrite [boundary_phases_eq_zero checked endpoints,
    boundary_crossings_eq_zero_of_values checked comparisons endpoints unit opposite imaginary products] at raw
  exact raw

/-- Whole-physical reverse internal occurrences derive zero complete outer lifted turn through original incidence.

The actual two comparison caches are retained even when their coefficient
tables differ. Genuine coordinate products determine each local turn, and
actual reversed physical images cancel the full internal displacements and
cut contributions before the same original occurrence permutation is used.
-/
theorem boundary_turn_eq_zero_of_values {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : OppositeValues paths parameter)
    (imaginary : Fin faceCount → Bool) (products : CoordinateProducts checked comparisons imaginary) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero positive := by
  exact boundary_turn_of_faces positive checked comparisons
    (fun index => (opposite_readbacks_of_values checked comparisons unit opposite imaginary products index).2.1)
    (face_turn_eq_zero_of_coordinate_products positive checked comparisons endpoints imaginary products)

/-- A signed original reference occurrence follows the same physical path with its genuine displayed orientation.

Both original polynomial tables and scan caches remain independent. The
forward reference reverses the paired filling occurrence, while a backward
reference has its same physical unit-parameter image. No scan reading or
coefficient-table equality is part of this geometric proposition.
-/
abbrev ReferenceValues (paths : Paths owner) (slot : Slot owner) (reference : PolynomialEdge)
    (parameter : Rational) (forward : Bool) : Prop :=
  ∀ time, value reference parameter time = value (path paths slot) parameter (if forward then 1 - time else time)

/-- Genuine physical same-path or reverse-path readings determine the retained signed reference's complete turn.

The selected original face supplies whole-edge coordinate products. The
actual reference keeps its own unit endpoints and independent scan; its
physical value map transports the half-plane before the signed full-turn
comparison is derived, including all cut and winding contributions.
-/
theorem reference_signed_turn_of_values {paths : Paths owner} (comparisons : Comparisons paths parameter)
    (unit : UnitParameters paths) (slot : Slot owner) {reference : PolynomialEdge}
    (referenceComparison : Comparison reference parameter) (forward imaginary : Bool)
    (products : Comparison.CoordinateProducts (comparison comparisons slot) imaginary)
    (referenceUnit : reference.start = 0 ∧ reference.stop = 1)
    (related : ReferenceValues paths slot reference parameter forward) :
    (comparison comparisons slot).traversal.turn =
      (if forward then referenceComparison.traversal.turn else referenceComparison.traversal.turn.inverse).inverse := by
  let original := comparison comparisons slot
  cases forward with
  | false =>
      have inside (time : Rational) (member : referenceComparison.interval.Contains time) :
          original.interval.Contains time := by
        have lower := member.1
        have upper := member.2
        rewrite [referenceComparison.start_eq, referenceUnit.1] at lower
        rewrite [referenceComparison.stop_eq, referenceUnit.2] at upper
        constructor
        · rewrite [original.start_eq, (unit slot).1]
          exact lower
        · rewrite [original.stop_eq, (unit slot).2]
          exact upper
      have referenceProducts := original.coordinateProducts_of_value_map referenceComparison imaginary products
        (fun time => time) inside (fun time _ => related time)
      have initial := Sample.direction_eq_of_source_eq referenceComparison.traversal.initial
        original.traversal.initial (by
        rewrite [referenceComparison.start_eq, referenceUnit.1, original.start_eq, (unit slot).1]
        exact related 0)
      have terminal := Sample.direction_eq_of_source_eq referenceComparison.traversal.terminal
        original.traversal.terminal (by
          rewrite [referenceComparison.stop_eq, referenceUnit.2, original.stop_eq, (unit slot).2]
          exact related 1)
      have actual := original.turn_eq_of_coordinate_products referenceComparison imaginary products referenceProducts
        initial terminal
      exact actual.symm.trans (Lifted.inverse_inverse referenceComparison.traversal.turn).symm
  | true =>
      have actual := original.reversal_readbacks_of_coordinate_products referenceComparison imaginary products
        (unit slot) referenceUnit related
      exact ((congrArg Lifted.inverse actual.2.1).trans (Lifted.inverse_inverse original.traversal.turn)).symm

/-- A genuine semantic filling identifies its separately retained signed outer reference word.

The same original endpoint meetings, whole-face products and physical
internal reversals derive the boundary cancellation. Actual same/reverse
physical reference maps and the original ordered occurrence permutation
then identify the full reference fold, without a proposed winding, Euler
coefficient, source integral or outer balance as an input.
-/
theorem outer_signed_turns_eq_of_values {Item : Type} {paths : Paths owner} (positive : 0 < parameter)
    (checked : Incidence gluing) (comparisons : Comparisons paths parameter)
    {vertices : Fin vertexCount → Pair Rational parameter} (endpoints : Endpoints paths vertices)
    (unit : UnitParameters paths) (opposite : OppositeValues paths parameter) (imaginary : Fin faceCount → Bool)
    (products : CoordinateProducts checked comparisons imaginary) (left : List (Slot owner))
    (referencePaths : Item → PolynomialEdge) (referenceComparisons : ∀ item, Comparison (referencePaths item) parameter)
    (forward : Item → Bool) (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (referenceUnit : ∀ pair ∈ pairs, (referencePaths pair.2).start = 0 ∧ (referencePaths pair.2).stop = 1)
    (related : ∀ pair ∈ pairs, ReferenceValues paths pair.1 (referencePaths pair.2) parameter (forward pair.2)) :
    Lifted.sum positive (fun slot => (comparison comparisons slot).traversal.turn) left =
      Lifted.sum positive (fun item => if forward item then (referenceComparisons item).traversal.turn
        else (referenceComparisons item).traversal.turn.inverse) referenceWord := by
  apply outer_signed_turns_of_boundary positive comparisons
    (boundary_turn_eq_zero_of_values positive checked comparisons endpoints unit opposite imaginary products)
    left referencePaths referenceComparisons forward pairs referenceWord reference_eq partition
  intro pair member
  let corner := checked.corner pair.1
  have genuine := products corner
  rewrite [Incidence.slot_corner] at genuine
  exact reference_signed_turn_of_values comparisons unit pair.1 (referenceComparisons pair.2) (forward pair.2)
    (imaginary corner.face) genuine (referenceUnit pair member) (related pair member)

namespace Comparisons

/-- Materialize parameter-adopted views of the same retained comparison bank.

Each original path, interval, resolution, cover, endpoint length and signed
crossing cache remains owned by its original comparison. The stored spine
contains only the existing coordinate-preserving parameter adopters; it
performs no scan or endpoint normalization and asserts no algebra isomorphism.
-/
def withParameter {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) : Comparisons paths target :=
  DependentVector.ofFn (fun index => (saved.get index).withParameter positive)

/-- Internal complete factory equation for materialized parameter adoption. -/
private theorem withParameter_original_proof {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) :
    withParameter saved positive =
      DependentVector.ofFn (fun index => (saved.get index).withParameter positive) := rfl

/-- Parameter adoption uses exactly the original per-entry comparison operation. -/
theorem withParameter_original {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) :
    withParameter saved positive =
      DependentVector.ofFn (fun index => (saved.get index).withParameter positive) :=
  withParameter_original_proof saved positive

/-- Every adopted entry is the complete coordinate-preserving view of its original comparison. -/
theorem withParameter_get {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) (index : Fin (slotCount owner)) :
    (withParameter saved positive).get index = (saved.get index).withParameter positive := by
  rewrite [withParameter_original]
  exact DependentVector.ofFn_get _ index

/-- A retained slot selects the same complete adopted comparison as its original bank entry. -/
theorem withParameter_comparison {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) (slot : Slot owner) :
    comparison (withParameter saved positive) slot = (comparison saved slot).withParameter positive :=
  withParameter_get saved positive slot.code

/-- Each adopted slot retains its original interval, resolution, traversal and signed crossings.

The traversal is precisely the original named parameter view, including
its unchanged cover and endpoint lengths. Complete entry agreement also
retains the original cover and endpoint adoption equations without casts
between different quadratic pair algebras.
-/
theorem withParameter_caches {paths : Paths owner} {source target : Rational}
    (saved : Comparisons paths source) (positive : 0 < target) (slot : Slot owner) :
    let actual := comparison (withParameter saved positive) slot
    let original := comparison saved slot
    actual.interval = original.interval ∧
      HEq actual.resolution original.resolution ∧
      HEq actual.traversal (original.traversal.withParameter positive) ∧
      actual.traversal.crossings = original.traversal.crossings := by
  rewrite [withParameter_comparison]
  exact ⟨Comparison.withParameter_interval _ positive,
    (Comparison.withParameter_caches _ positive).1,
    (Comparison.withParameter_caches _ positive).2,
    Comparison.withParameter_crossings _ positive⟩

end Comparisons

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling
