module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetClipping
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterPreparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Target
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Tactic.Ring

/-! # Check every original cell before reading the prepared atlas clips -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open GaussMap
open FaceLift.CurvatureObservation (ProjectiveImage)
open FaceLift.CurvatureObservation.CornerCrossings (ProjectedFanAttempt)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub sumFin_succ)
open Purelib.Algebra.FiniteSum.Fin (sumFinBalanced sumFinBalanced_eq)
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (OverlapEntry absoluteAreaSum)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}

/-- The original sample term at this precise original source cell. -/
public def sampleTerm (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (face : Fin prepared.flat.faceCount) (row column : Fin (original.faces.get face).2.cells.length) : Rational :=
  (((original.faces.get face).2.samples.get row).get column).term

/-- The selected dominant image and checked projection outcome of one exact original radial cell. -/
public abbrev ProjectionAttempt (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) :=
  Σ image : ProjectiveImage (original.faces.get face).2 row column, ProjectedFanAttempt image cornerDepth

/-- Projection outcomes in the exact original face, radial row, and radial column order. -/
public abbrev ProjectionAttempts (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) :=
  DependentVector fun face : Fin prepared.flat.faceCount =>
    DependentVector fun row : Fin (original.faces.get face).2.cells.length =>
      DependentVector fun column : Fin (original.faces.get face).2.cells.length =>
        ProjectionAttempt original cornerDepth face row column

namespace ProjectionAttempts

/-- Prepare the same original projection and all its typed stops under either ordered schedule. -/
private def inspectUsing (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) (early : spatialDepth ≤ extraDepth) (parallel : Bool) :
    ProjectionAttempts original cornerDepth :=
  let jets := DependentVector.ofFn (fun axis : Fin 3 =>
    let partition := chartPartition axis input.partition
    let chart := chartEquation axis equation
    DependentVector.ofFn (fun leaf : Fin input.partition.leaves.length =>
      let box := partition.partition.leaves.get (partition.leaf leaf)
      let first := DerivativeRanges.ofEquation chart box
      (⟨first, PolynomialJet.ofRanges first⟩ : Σ first : DerivativeRanges chart box, PolynomialJet first)))
  let read (face : Fin prepared.flat.faceCount) (secants : NormalSecants (original.faces.get face).2.first) :
      DependentVector fun row : Fin (original.faces.get face).2.cells.length =>
        DependentVector fun column : Fin (original.faces.get face).2.cells.length =>
          ProjectionAttempt original cornerDepth face row column :=
    let observed := original.faces.get face
    DependentVector.ofFn fun row =>
      DependentVector.ofFn fun column =>
        let image := ProjectiveImage.build observed.2 secants early row column
        let jet := (jets.get image.chart.axis).get (divNat observed.1.cell)
        ⟨image, ProjectedFanAttempt.inspect image cornerDepth jet.1 jet.2⟩
  if parallel then original.readWithNormalSecantsParallel read else original.readWithNormalSecants read

/-- Check the exact original cells while sharing each charted derivative cache across its ambient leaf.

A failed pivot keeps the same original image and checked nonpositive
floor. An admitted cell builds its actual radial corners once.
-/
public def inspect (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) (early : spatialDepth ≤ extraDepth) : ProjectionAttempts original cornerDepth :=
  inspectUsing original cornerDepth early false

/-- Prepare the same original projection outcomes with the existing bounded ordered curvature workers. -/
public def inspectParallel (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) (early : spatialDepth ≤ extraDepth) : ProjectionAttempts original cornerDepth :=
  inspectUsing original cornerDepth early true

/-- The parallel bank retains exactly the original ordered projection outcomes and their original typed stops. -/
public theorem inspectParallel_eq (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) (early : spatialDepth ≤ extraDepth) :
    inspectParallel original cornerDepth early = inspect original cornerDepth early := by
  unfold inspectParallel inspect inspectUsing
  exact original.readWithNormalSecantsParallel_eq _

/-- Read an outcome at the original three indices without changing its owner. -/
public def get (attempts : ProjectionAttempts original cornerDepth)
    (face : Fin prepared.flat.faceCount) (row column : Fin (original.faces.get face).2.cells.length) :
    ProjectionAttempt original cornerDepth face row column :=
  ((DependentVector.get attempts face).get row).get column

end ProjectionAttempts

namespace ProjectionAttempt

variable {face : Fin prepared.flat.faceCount} {row column : Fin (original.faces.get face).2.cells.length}

/-- The admitted row keeps this attempt's exact original corners and selected chart. -/
public def rows (attempt : ProjectionAttempt original cornerDepth face row column) :
    List (ProjectedRow original cornerDepth) :=
  match attempt.2 with
  | .ready _ corners charted => [ProjectedRow.ofCorners face row column attempt.1.chart.axis corners charted]
  | .unresolved _ => []

/-- The signed quarter term from the checked original projection, or zero for an unresolved pivot. -/
public def term (attempt : ProjectionAttempt original cornerDepth face row column) : Rational :=
  match attempt.2 with
  | .ready _ _ charted => charted.projectedQuarterTerm
  | .unresolved _ => 0

/-- Use the selected source allowance on original admitted or unresolved cells. -/
private def allowanceUsing (attempt : ProjectionAttempt original cornerDepth face row column)
    (envelope : Bool) : Rational :=
  match attempt.2 with
  | .ready _ _ charted =>
    if envelope then charted.projectedEnvelope else charted.projectedAllowance attempt.1
  | .unresolved _ => ratAbs (sampleTerm original face row column)

/-- Pay the actual projected error or the whole omitted original term. -/
public def allowance (attempt : ProjectionAttempt original cornerDepth face row column) : Rational :=
  attempt.allowanceUsing false

/-- Pay the same projected or omitted cell using the coarse endpoint envelope. -/
public def allowanceEnvelope (attempt : ProjectionAttempt original cornerDepth face row column) : Rational :=
  attempt.allowanceUsing true

/-- The geometric envelope bounds the complete allowance on every original outcome. -/
public theorem allowance_le_envelope (attempt : ProjectionAttempt original cornerDepth face row column) :
    attempt.allowance ≤ attempt.allowanceEnvelope := by
  obtain ⟨image, outcome⟩ := attempt
  cases outcome with
  | ready _ _ charted => exact charted.projectedAllowance_le_envelope image
  | unresolved _ => exact le_rfl

/-- This original cell's allowance bounds the actual original and projected term difference. -/
public theorem abs_sample_sub_term_le (attempt : ProjectionAttempt original cornerDepth face row column)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth) :
    ratAbs (sampleTerm original face row column - attempt.term) ≤ attempt.allowance := by
  obtain ⟨image, outcome⟩ := attempt
  cases outcome with
  | ready positive corners charted =>
    exact charted.abs_term_sub_preparedFan_le image rfl positive early late
  | unresolved nonpositive =>
    change ratAbs (sampleTerm original face row column - 0) ≤ ratAbs (sampleTerm original face row column)
    rw [show sampleTerm original face row column - 0 = sampleTerm original face row column by ring1]

/-- A ready source occurs exactly once and contributes its own signed quarter term. -/
private theorem rows_term (attempt : ProjectionAttempt original cornerDepth face row column) :
    ((attempt.rows.map fun row => row.source.projectedQuarterTerm).sum) = attempt.term := by
  obtain ⟨image, outcome⟩ := attempt
  cases outcome with
  | ready positive corners charted =>
    change (ProjectedRow.ofCorners face row column image.chart.axis corners charted).source.projectedQuarterTerm +
      0 = charted.projectedQuarterTerm
    rw [ProjectedRow.ofCorners_term]
    ring1
  | unresolved nonpositive => rfl

end ProjectionAttempt

namespace ProjectionAttempts

/-- Flatten the admitted actual rows in the existing face, row, and column order. -/
public def rows (attempts : ProjectionAttempts original cornerDepth) : List (ProjectedRow original cornerDepth) :=
  (List.ofFn (fun face => (List.ofFn (fun row =>
    (List.ofFn (fun column => (attempts.get face row column).rows)).flatten)).flatten)).flatten

/-- Read the exact retained face, radial row, and radial column concatenation. -/
public theorem rows_eq (attempts : ProjectionAttempts original cornerDepth) :
    attempts.rows = (List.ofFn (fun face => (List.ofFn (fun row =>
      (List.ofFn (fun column => (attempts.get face row column).rows)).flatten)).flatten)).flatten :=
  (rfl)

/-- Flattening bounded indexed groups uses at most their count times their common size. -/
private theorem length_flatten_ofFn_le {Item : Type u} {count limit : Nat} (group : Fin count → List Item)
    (bounded : ∀ i, (group i).length ≤ limit) : ((List.ofFn group).flatten).length ≤ count * limit := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ count previous =>
    rw [OfFn.Basic.ofFn_succ, List.flatten_cons, Append.length_append]
    calc
      _ ≤ limit + count * limit := Nat.add_le_add (bounded 0) (previous _ (fun i => bounded i.succ))
      _ = (count + 1) * limit := by rw [Nat.succ_mul, Nat.add_comm]

/-- Each original radial row and column emits at most one projected row. -/
private theorem attempt_rows_length_le {face : Fin prepared.flat.faceCount}
    {row column : Fin (original.faces.get face).2.cells.length}
    (attempt : ProjectionAttempt original cornerDepth face row column) :
    attempt.rows.length ≤ 1 := by
  obtain ⟨image, outcome⟩ := attempt
  cases outcome with
  | ready => exact Nat.le_refl 1
  | unresolved => exact Nat.zero_le 1

/-- Every original face has at most the square of its exact dyadic radial count in projected rows. -/
public theorem rows_length_le (attempts : ProjectionAttempts original cornerDepth) :
    attempts.rows.length ≤ prepared.flat.faceCount * ((2 ^ spatialDepth) * (2 ^ spatialDepth)) := by
  rw [attempts.rows_eq]
  apply length_flatten_ofFn_le
  intro face
  let observation := (original.faces.get face).2
  have size : observation.cells.length = 2 ^ spatialDepth :=
    (congrArg List.length observation.cells_eq).trans
      (Purelib.Integration.Partition.Interval.dyadic_count QuarterPeriod.span spatialDepth)
  have bound := length_flatten_ofFn_le
    (fun row : Fin observation.cells.length =>
      (List.ofFn (fun column => (attempts.get face row column).rows)).flatten)
    (fun row => length_flatten_ofFn_le (fun column => (attempts.get face row column).rows)
      (fun column => attempt_rows_length_le (attempts.get face row column)))
  exact bound.trans_eq (by rw [Nat.mul_one, size])

/-- Finite row groups keep their values and occurrence order when flattened. -/
private theorem sum_groups {count : Nat} (groups : Fin count → List (ProjectedRow original cornerDepth)) :
    ((List.ofFn groups).flatten.map fun row => row.source.projectedQuarterTerm).sum =
      sumFin (fun index => ((groups index).map fun row => row.source.projectedQuarterTerm).sum) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [OfFn.Basic.ofFn_succ, List.flatten_cons, Map.map_append,
      Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, sumFin_succ, ih]

/-- The indexed row fold reads all cached original occurrences in order. -/
private theorem sum_rows (rows : List (ProjectedRow original cornerDepth)) :
    (rows.map fun row => row.source.projectedQuarterTerm).sum =
      sumFin (fun i : Fin rows.length => (rows.get i).source.projectedQuarterTerm) := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    rw [sumFin_succ]
    exact congrArg (head.source.projectedQuarterTerm + ·) ih

/-- The clipped source rows recover the projected term of every original cell exactly once. -/
public theorem rows_term (attempts : ProjectionAttempts original cornerDepth) :
    sumFin (fun i : Fin attempts.rows.length => (attempts.rows.get i).source.projectedQuarterTerm) =
      sumFin (fun face => sumFin (fun row => sumFin (fun column => (attempts.get face row column).term))) := by
  rw [← sum_rows]
  unfold rows
  rw [sum_groups]
  apply sumFin_congr
  intro face
  rw [sum_groups]
  apply sumFin_congr
  intro row
  rw [sum_groups]
  exact sumFin_congr (fun column => ProjectionAttempt.rows_term (attempts.get face row column))

/-- Fold the selected cell bounds across the same ordered original face grid. -/
private def faceAllowanceUsing (attempts : ProjectionAttempts original cornerDepth)
    (face : Fin prepared.flat.faceCount) (envelope : Bool) : Rational :=
  sumFin (fun row => sumFin (fun column => (attempts.get face row column).allowanceUsing envelope))

/-- The original projection and omission allowance on this exact face occurrence. -/
public def faceAllowance (attempts : ProjectionAttempts original cornerDepth)
    (face : Fin prepared.flat.faceCount) : Rational :=
  attempts.faceAllowanceUsing face false

/-- The geometric envelope of the same original face, including all its omitted cells. -/
public def faceEnvelope (attempts : ProjectionAttempts original cornerDepth)
    (face : Fin prepared.flat.faceCount) : Rational :=
  attempts.faceAllowanceUsing face true

/-- The ordered original face allowances are bounded by the corresponding geometric envelopes. -/
private theorem faceAllowance_le_envelope (attempts : ProjectionAttempts original cornerDepth)
    (face : Fin prepared.flat.faceCount) :
    attempts.faceAllowance face ≤ attempts.faceEnvelope face :=
  sumFin_le (fun row => sumFin_le (fun column => (attempts.get face row column).allowance_le_envelope))

/-- Sum the per-original-cell paid projection and omission errors in quarter units. -/
public def allowance (attempts : ProjectionAttempts original cornerDepth) : Rational :=
  sumFin attempts.faceAllowance

/-- A selected original face contributes a nonnegative bound below the complete projection allowance. -/
public theorem faceAllowance_bounds (attempts : ProjectionAttempts original cornerDepth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (face : Fin prepared.flat.faceCount) :
    0 ≤ attempts.faceAllowance face ∧ attempts.faceAllowance face ≤ attempts.allowance := by
  have nonnegative (selected : Fin prepared.flat.faceCount) : 0 ≤ attempts.faceAllowance selected :=
    weight_sum_nonnegative _ (fun row => weight_sum_nonnegative _ (fun column =>
      (Arithmetic.abs_nonneg_direct _).trans ((attempts.get selected row column).abs_sample_sub_term_le early late)))
  exact ⟨nonnegative face, entry_le_sumFin attempts.faceAllowance nonnegative face⟩

/-- Read the same individual allowances in the existing bounded order and add them in a balanced tree. -/
public def allowanceParallel (attempts : ProjectionAttempts original cornerDepth) : Rational :=
  let saved := curvatureFaces true attempts.faceAllowance
  sumFinBalanced saved.val.get

/-- Bounded evaluation and balanced summation preserve the exact original allowance. -/
public theorem allowanceParallel_eq (attempts : ProjectionAttempts original cornerDepth) :
    attempts.allowanceParallel = attempts.allowance := by
  unfold allowanceParallel allowance
  rw [sumFinBalanced_eq]
  apply sumFin_congr
  intro face
  exact (congrArg (fun entries => entries.get face) (curvatureFaces true attempts.faceAllowance).property).trans
    (DependentVector.ofFn_get attempts.faceAllowance face)

/-- Materialize the exact original face envelopes with the existing bounded ordered worker pool. -/
public def allowanceEnvelopeFaces (attempts : ProjectionAttempts original cornerDepth) :
    {entries : DependentVector (fun _ : Fin prepared.flat.faceCount => Rational) //
      entries = DependentVector.ofFn attempts.faceEnvelope} :=
  curvatureFaces true attempts.faceEnvelope

/-- The folded coarse bank bounds the ordinary allowance on the same complete original face family. -/
public theorem allowanceParallel_le_envelopes (attempts : ProjectionAttempts original cornerDepth)
    (entries : DependentVector (fun _ : Fin prepared.flat.faceCount => Rational))
    (same : entries = DependentVector.ofFn attempts.faceEnvelope) :
    attempts.allowanceParallel ≤ sumFin entries.get := by
  rw [allowanceParallel_eq, same]
  unfold allowance
  apply sumFin_le
  intro face
  rw [DependentVector.ofFn_get]
  exact attempts.faceAllowance_le_envelope face

/-- Every original quarter term is retained in the exact source sum. -/
public def sampleTerms (original : CurvatureReading prepared spatialDepth extraDepth quarter) : Rational :=
  sumFin (fun face => sumFin (fun row => sumFin (fun column => sampleTerm original face row column)))

/-- The exact original curvature reading normalizes the original quarter terms once. -/
public theorem value_eq_sampleTerms (original : CurvatureReading prepared spatialDepth extraDepth quarter) :
    original.value = sampleTerms original / quarter.fullTurnDenominator := by
  unfold sampleTerms
  rw [original.value_eq, Fraction.Field.div_eq_mul_inv_direct, ← sumFin_mul_right]
  exact sumFin_congr (fun face => (original.faces.get face).2.value_eq.trans (by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    rfl))

/-- Original quarter terms and the exact flattened projected rows differ by the retained allowance. -/
public theorem abs_sampleTerms_sub_rows_le (attempts : ProjectionAttempts original cornerDepth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth) :
    ratAbs (sampleTerms original -
      sumFin (fun i : Fin attempts.rows.length => (attempts.rows.get i).source.projectedQuarterTerm)) ≤
      attempts.allowance := by
  rw [attempts.rows_term]
  let difference (face : Fin prepared.flat.faceCount)
      (row column : Fin (original.faces.get face).2.cells.length) :=
    sampleTerm original face row column - (attempts.get face row column).term
  let faceDiff (face : Fin prepared.flat.faceCount) := sumFin (fun row => sumFin (difference face row))
  have exactDiff : sampleTerms original -
      sumFin (fun face => sumFin (fun row => sumFin (fun column => (attempts.get face row column).term))) =
      sumFin faceDiff := by
    unfold sampleTerms
    rw [← sumFin_sub]
    apply sumFin_congr
    intro face
    rw [← sumFin_sub]
    apply sumFin_congr
    intro row
    exact (sumFin_sub _ _).symm
  rw [exactDiff]
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro face
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro row
  exact (abs_sumFin_le _).trans
    (sumFin_le (fun column => (attempts.get face row column).abs_sample_sub_term_le early late))

/-- The original discarded chart-root mass pays the outside term from every flattened row. -/
public def outsideAllowance (attempts : ProjectionAttempts original cornerDepth) {target : Box}
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target) : Rational :=
  sumFin fun i =>
    (absoluteAreaSum (attempts.rows.get i).fan - absoluteAreaSum (root i).1.val) *
      ratAbs (attempts.rows.get i).coefficient

/-- Each original clipped-away term is paid by a nonnegative part of the outside allowance. -/
public theorem outsideAllowance_nonnegative (attempts : ProjectionAttempts original cornerDepth) {target : Box}
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target) :
    0 ≤ attempts.outsideAllowance root :=
  weight_sum_nonnegative _ (fun i => (Arithmetic.abs_nonneg_direct _).trans
    ((attempts.rows.get i).abs_outsideTerm_le (root i)))

/-- The retained original sample allowance and root losses pay the actual clipped atlas comparison. -/
public theorem abs_sampleTerms_sub_atoms_le (attempts : ProjectionAttempts original cornerDepth)
    {target : Box} {depth : Nat} (bank : AtlasClipping attempts.rows target depth)
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth) :
    ratAbs (sampleTerms original - sumFin (fun axis => sumFin (bank.atom axis))) ≤
      attempts.allowance + attempts.outsideAllowance root := by
  let actual := sumFin (fun axis => sumFin (bank.atom axis))
  let outside := sumFin fun i => (attempts.rows.get i).outsideTerm (root i)
  have source := attempts.abs_sampleTerms_sub_rows_le early late
  rw [← bank.sum_atoms_add_outside root] at source
  have outer : ratAbs outside ≤ attempts.outsideAllowance root :=
    (abs_sumFin_le _).trans (sumFin_le (fun i => (attempts.rows.get i).abs_outsideTerm_le (root i)))
  change ratAbs (sampleTerms original - actual) ≤ _
  rw [show sampleTerms original - actual = (sampleTerms original - (actual + outside)) + outside by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct source outer)

/-- The actual original curvature and normalized clipped atlas are paid in the same full-turn units. -/
public theorem abs_value_sub_atoms_le (attempts : ProjectionAttempts original cornerDepth)
    {target : Box} {depth : Nat} (bank : AtlasClipping attempts.rows target depth)
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth) :
    ratAbs (original.value - sumFin (fun axis => sumFin (bank.atom axis)) / quarter.fullTurnDenominator) ≤
      (attempts.allowance + attempts.outsideAllowance root) / quarter.fullTurnDenominator := by
  let actual := sumFin (fun axis => sumFin (bank.atom axis))
  let denominator := quarter.fullTurnDenominator
  have positive : 0 < denominator := (show (0 : Rational) < 4 by decide +kernel).trans_le
    quarter.four_le_fullTurnDenominator
  have inverse : 0 ≤ denominator⁻¹ := (Field.inv_pos_direct positive).le
  change ratAbs (original.value - actual / denominator) ≤ _
  rw [value_eq_sampleTerms, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  rw [show sampleTerms original * denominator⁻¹ - actual * denominator⁻¹ =
    (sampleTerms original - actual) * denominator⁻¹ by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative inverse]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (attempts.abs_sampleTerms_sub_atoms_le bank root early late) inverse

end ProjectionAttempts

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
