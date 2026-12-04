module

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sum
import Purelib.Data.List.Permutation
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Polygon.Turning
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Two-cell geometric winding filling

The original two-triangle disk retains six separate oriented slots and
both independent diagonal scans. All original paths stay in the strict
right half-plane. Incidence cancellation compares two different outer
paths from the lower-left to upper-right corner, with genuine cut
crossings and different retained scan partitions.
-/

namespace TestPurelib.Geometry.Rational.TurningFillings

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon
open Path.Winding (Comparison Resolution)

/-- The two actual cyclic face occurrences share the original zero-to-two diagonal oppositely. -/
private def faces (face : Fin 2) : Stokes.OrientedTriangle 4 :=
  if face.val = 0 then ⟨0, 1, 2⟩ else ⟨0, 2, 3⟩

/-- The original finite cancellation algorithm materializes this same disk's incidence banks. -/
private def owner : Stokes.Triangulation 4 2 := EdgeCancellation.triangulateFaces faces

/-- The six retained row-major occurrences keep their actual original boundary or diagonal slots. -/
private def matching (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 1 else if index.val = 2 then 4
  else if index.val = 3 then 5 else if index.val = 4 then 2 else 3

/-- Store both actual inverse occurrence maps once. -/
private def gluing : Gluing owner := Gluing.ofMaps matching matching

/-- Exact original face, inverse-table and endpoint checks certify the original disk incidence. -/
private theorem checked : Incidence gluing := Incidence.ofConditions
  (by unfold Corner.DistinctFaces; decide) (by decide) (by decide) (by decide)

/-- The initial nearer rectangle keeps the original inputs of its inconclusive scanner attempts. -/
private def coarseVertex (index : Fin 4) : Canonical :=
  if index.val = 0 then ⟨1, -1⟩ else if index.val = 1 then ⟨3, -1⟩
  else if index.val = 2 then ⟨3, 1⟩ else ⟨1, 1⟩

/-- The certified rectangle's exact rational vertices lie farther inside the strict right half-plane. -/
private def vertex (index : Fin 4) : Canonical := ⟨(coarseVertex index).re + 1, (coarseVertex index).im⟩

/-- Retain the initial rectangle's actual path bank alongside its unresolved original scan outcomes. -/
private def coarsePaths : Path.Filling.Paths owner := vectorOfFn fun index =>
  let edge := (Slot.ofCode owner index).edge
  Segment.segment coordinatePolynomial (coarseVertex edge.start) (coarseVertex edge.finish)

/-- Materialize the original affine coordinate-polynomial path for each distinct original slot occurrence once. -/
private def paths : Path.Filling.Paths owner := vectorOfFn fun index =>
  let edge := (Slot.ofCode owner index).edge
  Segment.segment coordinatePolynomial (vertex edge.start) (vertex edge.finish)

/-- All actual scanner cells retain their original complete unit interval. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The independently scanned reversed diagonal has a different actual cut partition. -/
private def cut (index : Fin 6) : Rational := if index.val = 5 then 1 / 3 else 1 / 2

/-- Every retained cut is strictly after the original source parameter. -/
private theorem cut_lower (index : Fin 6) : 0 < cut index := by unfold cut; split <;> decide

/-- Every retained cut is strictly before the original target parameter. -/
private theorem cut_upper (index : Fin 6) : cut index < 1 := by unfold cut; split <;> decide

/-- The same two original scanner outcomes retain both whole-cell indices and possible unresolved results. -/
private abbrev ScanPair (edge : PolynomialEdge) (middle : Rational) (lower : 0 < middle) (upper : middle < 1) :=
  Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨0, middle, lower.le⟩) ×
    Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨middle, 1, upper.le⟩)

/-- Run each of the two actual original cell scanners once. -/
private def scan (edge : PolynomialEdge) (middle : Rational) (lower : 0 < middle) (upper : middle < 1) :
    ScanPair edge middle lower upper :=
  (Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨0, middle, lower.le⟩,
    Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨middle, 1, upper.le⟩)

/-- Retain all twelve actual scanner outcomes in their existing dependent-vector owner. -/
private def attempts := DependentVector.ofFn fun index : Fin 6 =>
  scan (paths index) (cut index) (cut_lower index) (cut_upper index)

/-- Preserve the initial nearer rectangle's actual independent finite attempts without claiming a zero. -/
private def coarseAttempts := DependentVector.ofFn fun index : Fin 6 =>
  scan (coarsePaths index) (cut index) (cut_lower index) (cut_upper index)

/-- At least one actual initial finite scan remains unresolved on its retained original input and cut. -/
theorem original_attempt_inconclusive : ∃ index : Fin 6,
    (coarseAttempts.get index).1.isSome = false ∨ (coarseAttempts.get index).2.isSome = false :=
  ⟨5, .inr (by decide)⟩

/-- Every retained original left scan is independently successful. -/
private theorem left_success : ∀ index : Fin 6, (attempts.get index).1.isSome = true := by decide

/-- Every original right scan except the actual reversed diagonal succeeds without refinement. -/
private theorem right_success : ∀ index : Fin 6, index ≠ 5 → (attempts.get index).2.isSome = true := by decide

/-- Preserve the exact unresolved original diagonal cell and its finite stopping result. -/
theorem diagonal_attempt_inconclusive : (attempts.get 5).2.isSome = false := by decide

/-- Refine only the unresolved actual diagonal cell, retaining both new original scanner outcomes once. -/
private def diagonalRightAttempts :=
  (Prepare.cauchyEventResolution? (paths (5 : Fin 6)).realPart (paths (5 : Fin 6)).imagPart
      (⟨1 / 3, 2 / 3, by decide⟩ : Interval.Bounds),
    Prepare.cauchyEventResolution? (paths (5 : Fin 6)).realPart (paths (5 : Fin 6)).imagPart
      (⟨2 / 3, 1, by decide⟩ : Interval.Bounds))

/-- The first actual child of the unresolved original diagonal interval is certified. -/
private theorem diagonal_left_success : diagonalRightAttempts.1.isSome = true := by decide

/-- The second actual child of the unresolved original diagonal interval is certified. -/
private theorem diagonal_right_success : diagonalRightAttempts.2.isSome = true := by decide

/-- Store the two actual child certificates in their one retained original subinterval resolution. -/
private def diagonalRightResolution : Resolution (paths (5 : Fin 6)) ⟨1 / 3, 1, by decide⟩ :=
  .split (2 / 3) (by decide) (by decide)
    (.cell (diagonalRightAttempts.1.get diagonal_left_success))
    (.cell (diagonalRightAttempts.2.get diagonal_right_success))

/-- Successful cells adopt their exact original caches; only the unresolved original cell adopts its two children. -/
private def rightResolution (index : Fin 6) : Resolution (paths index) ⟨cut index, 1, (cut_upper index).le⟩ :=
  if last : index = 5 then by
    subst index
    exact diagonalRightResolution
  else .cell ((attempts.get index).2.get (right_success index last))

/-- Adopt the supplied original outcomes in one complete comparison, retaining their original scan certificates. -/
private def certify (edge : PolynomialEdge) (source : interval.lower = edge.start)
    (target : interval.upper = edge.stop) (middle : Rational) (lower : 0 < middle) (upper : middle < 1)
    (outcomes : ScanPair edge middle lower upper) (left : outcomes.1.isSome = true)
    (right : Resolution edge ⟨middle, 1, upper.le⟩) :
    Comparison edge (1 : Rational) :=
  Comparison.ofResolution (interval := interval) (by decide) source target
    (.split middle lower upper (.cell (outcomes.1.get left)) right)

/-- The stored original polynomial paths all have their exact original unit endpoints. -/
private theorem path_parameters : ∀ index : Fin 6, (paths index).start = 0 ∧ (paths index).stop = 1 := by decide

/-- Explicit original slot coding transports a finite code-bank proof to each original occurrence. -/
private theorem slots_all {predicate : Slot owner → Prop}
    (all : ∀ index : Fin 6, predicate (Slot.ofCode owner index)) (slot : Slot owner) : predicate slot := by
  have actual := all slot.code
  rewrite [Slot.ofCode_code] at actual
  exact actual

/-- The same actual slot bank keeps the original unit endpoints at every occurrence. -/
private theorem parameters : Path.Filling.UnitParameters paths := slots_all (by decide)

/-- Store each supplied independent comparison once at its same original bounded slot. -/
private def comparisons : Path.Filling.Comparisons paths (1 : Rational) := DependentVector.ofFn fun index =>
  certify (paths index) (path_parameters index).1.symm
    (path_parameters index).2.symm (cut index) (cut_lower index) (cut_upper index)
    (attempts.get index) (left_success index) (rightResolution index)

/-- Every retained comparison has the same original unit bounds, without replacing its independent partition. -/
private theorem comparison_interval : ∀ slot : Slot owner,
    (Path.Filling.comparison comparisons slot).interval = interval := slots_all (by decide)

/-- The actual original path endpoints read the same original rectangle vertex bank. -/
private theorem endpoints : Path.Filling.Endpoints paths
    (fun index => (⟨(vertex index).re, (vertex index).im⟩ : Pair Rational 1)) := slots_all (by decide)

/-- Both independent original diagonal paths are genuine reverse polynomial substitutions. -/
private theorem opposite : Path.Filling.Opposite paths := by decide

/-- Each original path retains a genuine full-interval real-coordinate strict-sign certificate. -/
private def realCertificate (slot : Slot owner) :
    StrictSign (Path.Filling.path paths slot).realPart (Path.Filling.comparison comparisons slot).interval :=
  { sample := 1 / 2
    sampleInside := by rewrite [comparison_interval]; constructor <;> decide
    margin := by
      have actual : ∀ slot : Slot owner,
          Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound
            (Path.Filling.path paths slot).realPart interval *
            Interval.Radius.sampleRadiusSq interval (1 / 2) <
              (Path.Filling.path paths slot).realPart.eval (1 / 2) ^ 2 := slots_all (by decide)
      rewrite [comparison_interval]
      exact actual slot }

/-- All original face corners adopt their actual matched slot's whole-edge real certificate. -/
private def certificates : Path.Filling.Certificates checked comparisons (fun _ => false) :=
  fun corner => realCertificate (checked.slot corner)

/-- The same retained strict margins supply true products on the original matched coordinate paths. -/
private theorem coordinate_products : Path.Filling.CoordinateProducts checked comparisons (fun _ => false) :=
  Path.Filling.coordinateProducts_of_certificates checked comparisons (fun _ => false) certificates

/-- Both actual face crossing sums vanish by their retained geometric half-plane certificates. -/
theorem face_cancellation (face : Fin 2) :
    Path.Filling.crossings comparisons (checked.slot ⟨face, 0⟩) +
      Path.Filling.crossings comparisons (checked.slot ⟨face, 1⟩) +
      Path.Filling.crossings comparisons (checked.slot ⟨face, 2⟩) = 0 :=
  Path.Filling.face_crossings_eq_zero_of_coordinate_products checked comparisons endpoints
    (fun _ => false) coordinate_products face

/-- The original occurrence bijection and independently scanned reversed diagonal derive zero boundary crossings. -/
theorem boundary_cancellation : Path.Filling.boundaryCrossings comparisons = 0 :=
  Path.Filling.boundary_crossings_eq_zero_of_coordinate_products checked comparisons endpoints parameters opposite
    (fun _ => false) coordinate_products

/-- The same semantic products and original incidence derive zero full lifted boundary displacement. -/
theorem boundary_turn_zero :
    Lifted.sum (by decide) (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences owner) = Lifted.zero (by decide) :=
  Path.Filling.boundary_turn_eq_zero_of_coordinate_products (by decide) checked comparisons endpoints
    parameters opposite (fun _ => false) coordinate_products

/-- The original raw boundary programs retain factor four beside their actual endpoint-phase sum. -/
theorem boundary_raw_normalization :
    Purelib.Algebra.FiniteSum.Fin.sumFin (fun index =>
      (Path.Filling.path paths (.boundary index)).doubledWinding) =
        Purelib.Algebra.FiniteSum.Fin.sumFin (fun index =>
          Path.Winding.quarterPhase (Path.Filling.path paths (.boundary index))
            (Path.Filling.path paths (.boundary index)).stop -
          Path.Winding.quarterPhase (Path.Filling.path paths (.boundary index))
            (Path.Filling.path paths (.boundary index)).start) +
          4 * Path.Filling.boundaryCrossings comparisons := Path.Filling.boundary_raw_eq comparisons

/-- The actual right original boundary path crosses the included positive-real cut once. -/
theorem original_cut_crossing : Path.Filling.crossings comparisons (.boundary ⟨1, by decide⟩) = 1 := by decide

/-- The independently scanned diagonal pair retains its genuine minus sign. -/
theorem original_diagonal_reversal :
    Path.Filling.crossings comparisons (.interior ⟨0, by decide⟩ true) =
      -Path.Filling.crossings comparisons (.interior ⟨0, by decide⟩ false) :=
  Path.Filling.opposite_crossings comparisons parameters opposite ⟨0, by decide⟩

/-- The original opposite diagonal scans retain distinct actual cut parameters. -/
theorem distinct_diagonal_partitions :
    cut (Slot.interior (owner := owner) ⟨0, by decide⟩ false).code = 1 / 2 ∧
      cut (Slot.interior (owner := owner) ⟨0, by decide⟩ true).code = 1 / 3 := by
  constructor <;> decide

/-- Every original edge occurrence excludes zero on its complete actual parameter interval. -/
theorem original_zero_exclusion (slot : Slot owner) (time : Rational) (inside : interval.Contains time) :
    Path.value (Path.Filling.path paths slot) (1 : Rational) time ≠ 0 := by
  apply Path.value_ne_zero (Path.Filling.comparison comparisons slot).traversal.cover
  rewrite [comparison_interval]
  exact inside

/-- The original bottom/right outer path retains its two supplied independent scanner comparisons. -/
private def forward : Turning.Chain coordinatePolynomial (1 : Rational) (by decide) (vertex 0)
    [vertex 1, vertex 2] :=
  .cons (Path.Filling.comparison comparisons (.boundary ⟨0, by decide⟩))
    (.cons (Path.Filling.comparison comparisons (.boundary ⟨1, by decide⟩)) (.nil (vertex 2) (by decide)))

/-- The original top/left backward path retains its distinct two supplied independent scanner comparisons. -/
private def backward : Turning.Chain coordinatePolynomial (1 : Rational) (by decide) (vertex 2)
    [vertex 3, vertex 0] :=
  .cons (Path.Filling.comparison comparisons (.boundary ⟨2, by decide⟩))
    (.cons (Path.Filling.comparison comparisons (.boundary ⟨3, by decide⟩)) (.nil (vertex 0) (by decide)))

/-- Read the original bottom/right comparison through its bounded original dependent-path position. -/
private def forwardStep (index : Fin 2) := Purelib.Data.List.Path.step forward index

/-- Read the original top/left comparison without reconstructing its nominal polynomial-edge index. -/
private def backwardStep (index : Fin 2) := Purelib.Data.List.Path.step backward index

/-- Materialize the two original forward occurrence codes once from the stored chain spine. -/
private def forwardPositions := forward.positions

/-- Materialize the two original backward occurrence codes once from its independently scanned stored spine. -/
private def backwardPositions := backward.positions

/-- Both bounded readers return the exact four separately retained original comparison caches. -/
theorem bounded_step_caches :
    forwardStep 0 = Path.Filling.comparison comparisons (.boundary ⟨0, by decide⟩) ∧
      forwardStep 1 = Path.Filling.comparison comparisons (.boundary ⟨1, by decide⟩) ∧
      backwardStep 0 = Path.Filling.comparison comparisons (.boundary ⟨2, by decide⟩) ∧
      backwardStep 1 = Path.Filling.comparison comparisons (.boundary ⟨3, by decide⟩) := by
  constructor
  · rfl
  · constructor
    · rfl
    · constructor <;> rfl

/-- Actual counted positions retain each original outer-path occurrence exactly once and in order. -/
theorem bounded_occurrence_order : forwardPositions = [0, 1] ∧ backwardPositions = [0, 1] := by
  constructor <;> rfl

/-- The opposite outer route uses the original whole-chain reversed view and all its original edge/sample caches. -/
private def reverse := backward.reverse

/-- The actual closed outer chain concatenates the original two paths at their actual shared original vertex. -/
private def outer := forward.append backward

/-- The original boundary-slot sum is the sum on those same actual outer path occurrences. -/
private theorem boundary_readback : Path.Filling.boundaryCrossings comparisons =
    forward.crossings + backward.crossings := by
  change sumFin (fun index : Fin 4 => Path.Filling.crossings comparisons (.boundary index)) = _
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
  change Path.Filling.crossings comparisons (.boundary ⟨0, by decide⟩) +
    (Path.Filling.crossings comparisons (.boundary ⟨1, by decide⟩) +
      (Path.Filling.crossings comparisons (.boundary ⟨2, by decide⟩) +
        (Path.Filling.crossings comparisons (.boundary ⟨3, by decide⟩) + 0))) =
    (Path.Filling.crossings comparisons (.boundary ⟨0, by decide⟩) +
      (Path.Filling.crossings comparisons (.boundary ⟨1, by decide⟩) + 0)) +
    (Path.Filling.crossings comparisons (.boundary ⟨2, by decide⟩) +
      (Path.Filling.crossings comparisons (.boundary ⟨3, by decide⟩) + 0))
  omega0

/-- The two different actual original outer routes have equal independent geometric crossing sums by the filling. -/
theorem outer_crossings_agree : forward.crossings = reverse.crossings := by
  have boundary := boundary_readback.symm.trans boundary_cancellation
  have reversed := reverse.crossings_eq
  change reverse.crossings = -backward.crossings at reversed
  omega0

/-- The complete original outer loop has zero signed lifted turn, derived from its finite filling. -/
theorem outer_turn_zero : outer.turn = Lifted.zero (by decide) := by
  have crossings : outer.crossings = 0 :=
    (Turning.Chain.crossings_append forward backward).trans (boundary_readback.symm.trans boundary_cancellation)
  have closed := outer.turn_of_closed (by rfl)
  rewrite [crossings] at closed
  exact closed

/-- Both actual open outer paths retain their cut phases and factor-four raw readings under the filling agreement. -/
theorem outer_raw_agree :
    Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial (vertex 0) [vertex 1, vertex 2] =
      Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial reverse.source reverse.targets := by
  have first := forward.raw_eq
  have second := reverse.raw_eq_crossings
  rewrite [reverse.source_eq] at second
  change Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial (vertex 0) [vertex 3, vertex 2] =
    Turning.vertexQuarterPhase coordinatePolynomial (vertex 2) -
      Turning.vertexQuarterPhase coordinatePolynomial (vertex 0) + 4 * reverse.crossings at second
  change Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial (vertex 0) [vertex 1, vertex 2] =
    Turning.vertexQuarterPhase coordinatePolynomial (vertex 2) -
      Turning.vertexQuarterPhase coordinatePolynomial (vertex 0) + 4 * forward.crossings at first
  exact first.trans ((congrArg (fun count : Int => Turning.vertexQuarterPhase coordinatePolynomial (vertex 2) -
    Turning.vertexQuarterPhase coordinatePolynomial (vertex 0) + 4 * count) outer_crossings_agree).trans second.symm)

/-- The actual original cut between two scanned cells lies on the included positive real axis. -/
theorem original_cut_axis : Path.value (Path.Filling.path paths (.boundary ⟨1, by decide⟩))
    (1 : Rational) (1 / 2) = ⟨4, 0⟩ := by decide

/-- The same actual outer endpoints retain their distinct original L1 normalization factors. -/
theorem original_normalization_caches :
    (Path.Filling.comparison comparisons (.boundary ⟨0, by decide⟩)).traversal.initial.length = 3 ∧
      (Path.Filling.comparison comparisons (.boundary ⟨1, by decide⟩)).traversal.terminal.length = 5 := by
  constructor <;> decide

/-- The original boundary raw programs vanish by actual phase and geometric crossing cancellation. -/
theorem boundary_raw_zero : sumFin (fun index => (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 :=
  Path.Filling.boundary_raw_eq_zero checked comparisons endpoints parameters opposite (fun _ => false) certificates

/-- Original upper-half-plane triangle vertices include both sides of the imaginary axis. -/
private def upperVertex (index : Fin 3) : Canonical :=
  if index.val = 0 then ⟨-1, 3⟩ else if index.val = 1 then ⟨1, 3⟩ else ⟨0, 4⟩

/-- The three genuine original cyclic triangle paths retain their actual coefficient and endpoint owners. -/
private def upperPaths : VectorData PolynomialEdge 3 := vectorOfFn fun index =>
  Segment.segment coordinatePolynomial (upperVertex index) (upperVertex (Corner.nextPosition index))

/-- Retain all six independent original upper-triangle scanner outcomes once. -/
private def upperAttempts := DependentVector.ofFn fun index : Fin 3 =>
  scan (upperPaths index) (1 / 2) (by decide) (by decide)

/-- Both original cell scans succeed at every actual upper-triangle edge occurrence. -/
private theorem upper_success : ∀ index : Fin 3,
    (upperAttempts.get index).1.isSome = true ∧ (upperAttempts.get index).2.isSome = true := by decide

/-- Every original upper-triangle edge retains its actual unit parameter endpoints. -/
private theorem upper_parameters : ∀ index : Fin 3,
    interval.lower = (upperPaths index).start ∧ interval.upper = (upperPaths index).stop := by decide

/-- Materialize the same original upper-triangle comparisons from their supplied independent scanner outcomes. -/
private def upperComparisons := DependentVector.ofFn fun index : Fin 3 =>
  certify (upperPaths index) (upper_parameters index).1 (upper_parameters index).2
    (1 / 2) (by decide) (by decide) (upperAttempts.get index) (upper_success index).1
    (.cell ((upperAttempts.get index).2.get (upper_success index).2))

/-- The upper-triangle comparison caches retain the same actual original interval bounds. -/
private theorem upper_interval : ∀ index : Fin 3, (upperComparisons.get index).interval = interval := by decide

/-- Each actual upper-triangle path retains its genuine whole-edge imaginary-coordinate margin. -/
private def upperCertificate (index : Fin 3) :
    StrictSign (upperPaths index).imagPart (upperComparisons.get index).interval :=
  { sample := 1 / 2
    sampleInside := by rewrite [upper_interval]; constructor <;> decide
    margin := by
      have actual : ∀ index : Fin 3,
          Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound
            (upperPaths index).imagPart interval * Interval.Radius.sampleRadiusSq interval (1 / 2) <
              (upperPaths index).imagPart.eval (1 / 2) ^ 2 := by decide
      rewrite [upper_interval]
      exact actual index }

/-- The actual upper paths meet in their original cyclic order and return to the original source value. -/
theorem upper_triangle_meetings :
    Path.value (upperPaths 0) (1 : Rational) 1 = Path.value (upperPaths 1) 1 0 ∧
      Path.value (upperPaths 1) (1 : Rational) 1 = Path.value (upperPaths 2) 1 0 ∧
      Path.value (upperPaths 2) (1 : Rational) 1 = Path.value (upperPaths 0) 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply Purelib.Algebra.Quadratic.Pair.ext <;> decide +kernel

/-- The actual upper-triangle coordinates keep true products over each retained whole interval. -/
private theorem upper_products (index : Fin 3) :
    Comparison.CoordinateProducts (upperComparisons.get index) true := by
  intro time inside
  exact (upperCertificate index).eval_mul_pos
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, (upperComparisons.get index).interval.valid⟩ inside

/-- Genuine common imaginary-coordinate certificates cancel the three independently scanned original paths. -/
theorem upper_triangle_cancellation :
    (upperComparisons.get 0).traversal.crossings + (upperComparisons.get 1).traversal.crossings +
      (upperComparisons.get 2).traversal.crossings = 0 :=
  Comparison.triangle_crossings_eq_zero_of_coordinate_products _ _ _ true
    (upper_products 0) (upper_products 1) (upper_products 2)
    upper_triangle_meetings.1 upper_triangle_meetings.2.1 upper_triangle_meetings.2.2

/-- The original triangle passes through the imaginary axis without leaving its certified strict upper half-plane. -/
theorem original_imaginary_axis : Path.value (upperPaths 0) (1 : Rational) (1 / 2) = ⟨0, 3⟩ := by decide

/-- Select original endpoint lifts from the already retained outgoing boundary samples, without normalizing again. -/
private def vertexLifts : VectorData (Lifted 1) 4 := vectorOfFn fun index =>
  Lifted.positiveTurn (by decide) (Path.Filling.comparison comparisons (.boundary index)).traversal.initial.direction

/-- The actual boundary source labels read the original rectangle vertex indices. -/
private theorem boundary_start (index : Fin 4) : (Slot.boundary (owner := owner) index).edge.start = index := by
  have all : ∀ index : Fin 4, (Slot.boundary (owner := owner) index).edge.start = index := by decide
  exact all index

/-- Each original source sample has the same retained ray as its original vertex lift. -/
private theorem branch_initial (slot : Slot owner) :
    (vertexLifts slot.edge.start).direction = (Path.Filling.comparison comparisons slot).traversal.initial.direction :=
  by
    dsimp only [vertexLifts]
    rewrite [vectorOfFn_apply]
    apply Path.Sample.direction_eq_of_source_eq
    rewrite [(Path.Filling.comparison comparisons (.boundary slot.edge.start)).start_eq,
      (Path.Filling.comparison comparisons slot).start_eq,
      (endpoints (.boundary slot.edge.start)).1, (endpoints slot).1, boundary_start]
    rfl

/-- Each original terminal sample has the same retained ray as its original vertex lift. -/
private theorem branch_terminal (slot : Slot owner) :
    (vertexLifts slot.edge.finish).direction =
      (Path.Filling.comparison comparisons slot).traversal.terminal.direction := by
  dsimp only [vertexLifts]
  rewrite [vectorOfFn_apply]
  apply Path.Sample.direction_eq_of_source_eq
  rewrite [(Path.Filling.comparison comparisons (.boundary slot.edge.finish)).start_eq,
    (Path.Filling.comparison comparisons slot).stop_eq,
    (endpoints (.boundary slot.edge.finish)).1, (endpoints slot).2, boundary_start]
  rfl

/-- Materialize one final branch per original slot using its stored traversal and endpoint sample. -/
private def branchCache := DependentVector.ofFn fun index : Fin 6 =>
  Path.Branch.ofComparison (Path.Filling.comparison comparisons (Slot.ofCode owner index))
    (vertexLifts (Slot.ofCode owner index).edge.start) (branch_initial (Slot.ofCode owner index))

/-- Read the same cached original branch through the original bounded slot coding identity. -/
private def branch (slot : Slot owner) :
    Path.Branch (Path.Filling.comparison comparisons slot).traversal (vertexLifts slot.edge.start) := by
  have actual := branchCache.get slot.code
  rewrite [Slot.ofCode_code] at actual
  exact actual

/-- The original four boundary occurrences preserve their exact source and target vertex inventories. -/
private theorem branch_endpoint_permutation :
    List.Perm ((Slot.boundaryOccurrences owner).map (fun slot => slot.edge.start))
      ((Slot.boundaryOccurrences owner).map (fun slot => slot.edge.finish)) := by
  change List.Perm [(0 : Fin 4), 1, 2, 3] [1, 2, 3, 0]
  exact Purelib.Data.List.Permutation.move_head 0 [1, 2, 3] []

/-- Retain the actual terminal correction values in the original boundary occurrence order. -/
private def branchCorrectionValues : List Int := (Slot.boundaryOccurrences owner).map fun slot =>
  ((branch slot).correction (vertexLifts slot.edge.finish) (branch_terminal slot)).value

/-- The original finite branch word determines its whole-path integer turn from the actual correction fold.

The endpoint inventory is a proved original occurrence permutation. The
four path turns still consume their separate retained covers and samples,
including the nonzero positive-real-cut crossings on the vertical sides.
-/
theorem original_branch_telescope :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) (Slot.boundaryOccurrences owner) =
        Lifted.integerTurns (by decide) (-branchCorrectionValues.foldl Int.add 0) :=
  Path.Branch.sum_turns_eq_integerTurns (by decide)
    (fun slot => (Path.Filling.comparison comparisons slot).traversal)
    (fun vertex => vertexLifts vertex) (fun slot => slot.edge.start) (fun slot => slot.edge.finish)
    branch branch_terminal (Slot.boundaryOccurrences owner) branch_endpoint_permutation

/-- Actual face certificates, reverse-path scans and incidence derive zero total branch correction. -/
theorem original_filling_correction_zero : branchCorrectionValues.foldl Int.add 0 = 0 :=
  Path.Filling.boundary_correction_sum_eq_zero checked comparisons endpoints parameters opposite
    (fun _ => false) certificates (fun vertex => vertexLifts vertex) branch branch_terminal

/-- Each selected original endpoint lift has zero winding, retaining its exact cached direction. -/
private theorem vertex_lift_winding (index : Fin 4) : (vertexLifts index).winding = 0 := by
  dsimp only [vertexLifts]
  rewrite [vectorOfFn_apply]
  rfl

/-- The original path's computed terminal correction is the negative of its independently scanned cut count. -/
private theorem branch_correction (slot : Slot owner) :
    ((branch slot).correction (vertexLifts slot.edge.finish) (branch_terminal slot)).value =
      -Path.Filling.crossings comparisons slot := by
  have actual := (branch slot).correction_value (vertexLifts slot.edge.finish) (branch_terminal slot)
  rewrite [vertex_lift_winding, vertex_lift_winding] at actual
  change _ = 0 - (0 + Path.Filling.crossings comparisons slot) at actual
  omega0

/-- The genuine original upward and downward paths have opposite nonzero terminal branch corrections. -/
theorem original_nonzero_branch_corrections :
    ((branch (.boundary ⟨1, by decide⟩)).correction
        (vertexLifts (Slot.boundary (owner := owner) ⟨1, by decide⟩).edge.finish)
        (branch_terminal (.boundary ⟨1, by decide⟩))).value = -1 ∧
      ((branch (.boundary ⟨3, by decide⟩)).correction
        (vertexLifts (Slot.boundary (owner := owner) ⟨3, by decide⟩).edge.finish)
        (branch_terminal (.boundary ⟨3, by decide⟩))).value = 1 := by
  have downward : Path.Filling.crossings comparisons (.boundary (3 : Fin 4)) = -1 := by decide
  constructor
  · exact (branch_correction (.boundary ⟨1, by decide⟩)).trans (congrArg Neg.neg original_cut_crossing)
  · exact (branch_correction (.boundary ⟨3, by decide⟩)).trans (congrArg Neg.neg downward)

/-- Retain the original bottom/right occurrence order of the first actual outer route. -/
private def forwardSlots : List (Slot owner) := [.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩]

/-- Read the original retained path table at the same backward chain's bounded occurrence. -/
private def referenceEdge (index : Fin 2) : PolynomialEdge :=
  Path.Filling.path paths (.boundary ⟨index.val + 2, Nat.add_lt_add_right index.isLt 2⟩)

/-- Both bounded original chain edge indices are the exact original stored filling path owners. -/
private theorem reference_edge (index : Fin 2) :
    Segment.segment coordinatePolynomial (backward.sourceIndex index) (backward.targetIndex index) =
      referenceEdge index := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => rfl
  | succ index =>
      cases index with
      | zero => rfl
      | succ index => exact False.elim (by omega0)

/-- Adopt the same separately retained backward comparison through its original path-index equation. -/
private def referenceComparison (index : Fin 2) : Comparison (referenceEdge index) (1 : Rational) :=
  (backwardStep index).cast (reference_edge index)

/-- The exact reference index transport preserves its original complete comparison turn cache. -/
private theorem reference_comparison_turn (index : Fin 2) :
    (referenceComparison index).traversal.turn = (backwardStep index).traversal.turn :=
  (backwardStep index).cast_turn (reference_edge index)

/-- The actual reversed route reads the same original backward comparison positions in descending order. -/
private def referencePositions : List (Fin 2) := backwardPositions.reverse

/-- Original boundary occurrences pair with that same descending reference code order. -/
private def referencePairs : List (Slot owner × Fin 2) :=
  [(.boundary ⟨3, by decide⟩, 1), (.boundary ⟨2, by decide⟩, 0)]

/-- The original reverse operation retains both actual bounded reference occurrences once. -/
private theorem reference_positions : referencePositions = referencePairs.map Prod.snd := rfl

/-- The same original boundary inventory permits the actual descending order of the reference route. -/
private theorem reference_partition : List.Perm (Slot.boundaryOccurrences owner)
    (forwardSlots ++ referencePairs.map Prod.fst) := by
  change List.Perm [(.boundary ⟨0, by decide⟩ : Slot owner), .boundary ⟨1, by decide⟩,
    .boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩]
    [.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩,
      .boundary ⟨3, by decide⟩, .boundary ⟨2, by decide⟩]
  exact .cons _ (.cons _ (.swap _ _ []))

/-- Each effective descending reference is the reverse of its actual paired original filling side. -/
private theorem reference_relations : ∀ pair ∈ referencePairs,
    Path.Filling.ReferenceRelation paths pair.1 (referenceEdge pair.2) false := by
  intro pair member
  cases member with
  | head => rfl
  | tail _ member =>
      cases member with
      | head => rfl
      | tail _ never => cases never

/-- The signed bounded reference fold reads the same independently cached original whole-chain reversal. -/
private theorem reference_turn : reverse.turn =
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => (referenceComparison index).traversal.turn.inverse) referencePositions := by
  have retained := congrArg Lifted.inverse backward.turn_eq_sum
  have each := Lifted.sum_congr (by decide : (0 : Rational) < 1) backward.positions
    (fun index => (backward.step index).traversal.turn.inverse)
    (fun index => (referenceComparison index).traversal.turn.inverse)
    (fun index _ => congrArg Lifted.inverse (reference_comparison_turn index).symm)
  exact reverse.turn_eq.trans (retained.trans
    ((Lifted.inverse_sum (by decide : (0 : Rational) < 1)
      (fun index => (backward.step index).traversal.turn) backward.positions).trans
        (each.trans (Lifted.sum_reverse (by decide : (0 : Rational) < 1)
          (fun index => (referenceComparison index).traversal.turn.inverse) backward.positions).symm)))

/-- The actual bottom/right and retained descending left/top routes agree by the same genuine finite filling.

The reference keeps both original comparisons and the original reversed
position order. Actual coordinate products and the original incidence
derive cancellation; no reference turn or cut count is a hypothesis.
-/
theorem outer_turns_agree : forward.turn = reverse.turn := by
  have filled := Path.Filling.outer_signed_turns_eq_of_coordinate_products (by decide) checked comparisons
    endpoints parameters opposite (fun _ => false) coordinate_products forwardSlots referenceEdge referenceComparison
    (fun _ => false) referencePairs referencePositions reference_positions reference_partition reference_relations
  have first : forward.turn = Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) forwardSlots := rfl
  exact first.trans (filled.trans reference_turn.symm)

/-- The effective descending reference keeps both original independent comparison caches and their true order. -/
theorem retained_reference_scans : referencePositions = [1, 0] ∧
    HEq (referenceComparison 0) (backwardStep 0) ∧ HEq (referenceComparison 1) (backwardStep 1) :=
  ⟨rfl, (backwardStep 0).cast_original (reference_edge 0), (backwardStep 1).cast_original (reference_edge 1)⟩

/-- The separately scanned diagonal pair retains actual reversed endpoint rays, negative cuts and raw readings.

The original two scans have distinct cut partitions, and their geometric
reverse relation identifies these readbacks without replacing either one.
Their actual raw readings keep the original factor-four endpoint convention.
-/
theorem signed_diagonal_readbacks :
    (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ true)).traversal.initial.direction =
        (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ false)).traversal.terminal.direction ∧
      (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ true)).traversal.terminal.direction =
        (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ false)).traversal.initial.direction ∧
      (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ true)).traversal.crossings =
        -(Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ false)).traversal.crossings ∧
      (Path.Filling.path paths (.interior ⟨0, by decide⟩ true)).doubledWinding =
        -(Path.Filling.path paths (.interior ⟨0, by decide⟩ false)).doubledWinding :=
  Path.Filling.reference_readbacks comparisons parameters (.interior ⟨0, by decide⟩ false)
    (Path.Filling.comparison comparisons (.interior ⟨0, by decide⟩ true)) true (opposite ⟨0, by decide⟩)

end TestPurelib.Geometry.Rational.TurningFillings
