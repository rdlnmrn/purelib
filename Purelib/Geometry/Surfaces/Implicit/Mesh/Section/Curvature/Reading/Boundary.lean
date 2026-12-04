module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.BoundaryPeriod
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Boundary payments for a checked implicit mesh

The combined edit retains the original face outcomes in the original
mesh order. Signed face allowances are already in full-turn units and
can be added directly, including when opposite signs reduce the bound.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation (BoundaryCell)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_neg sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational renaming Box → ParameterBox
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover separated_of_meetsCover_false)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat}
  {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- The boundary edit of the original checked mesh with one coverage word per original face.

Each retained face outcome refers to the exact original face
observation, with the original ordered grid and its bound on each
covered cell. Both endpoints fold the actual signed face allowances.
-/
public structure Boundary (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (covers : Fin prepared.flat.faceCount → List ParameterBox) where
  /-- The saved outcomes retain their original face indices and original finite observations. -/
  faces : DependentVector (fun index : Fin prepared.flat.faceCount =>
    CurvatureObservation.Boundary (original.faces.get index).2 (covers index))
  /-- The actual edited total in the original full-turn units. -/
  value : Rational
  /-- The edited total folds exactly the retained signed face values. -/
  value_eq : value = sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).value)
  /-- The signed allowance for the entire finite original reading. -/
  residual : Bounds
  /-- The lower endpoint is the exact fold of the retained lower face endpoints. -/
  lower_eq : residual.lower = sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).residual.lower)
  /-- The upper endpoint is the exact fold of the retained upper face endpoints. -/
  upper_eq : residual.upper = sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).residual.upper)

namespace Boundary

variable {original : CurvatureReading prepared spatialDepth extraDepth quarter}
  {covers : Fin prepared.flat.faceCount → List ParameterBox}

/-- Materialize the supplied original face outcomes once and fold their signed totals and bounds. -/
public def ofFaces (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (covers : Fin prepared.flat.faceCount → List ParameterBox)
    (readFace : ∀ index : Fin prepared.flat.faceCount,
      CurvatureObservation.Boundary (original.faces.get index).2 (covers index)) : Boundary original covers :=
  let faces := DependentVector.ofFn readFace
  let value := sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).value)
  let lower := sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).residual.lower)
  let upper := sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).residual.upper)
  ⟨faces, value, rfl, ⟨lower, upper, sumFin_le (fun index => (faces.get index).residual.valid)⟩, rfl, rfl⟩

/-- Each stored face outcome is exactly the supplied result at that original face occurrence. -/
public theorem ofFaces_get
    (readFace : ∀ index : Fin prepared.flat.faceCount,
      CurvatureObservation.Boundary (original.faces.get index).2 (covers index))
    (face : Fin prepared.flat.faceCount) : ((ofFaces original covers readFace).faces.get face) = readFace face :=
  DependentVector.ofFn_get readFace face

/-- Discard the selected cells of every original face using their own period numerator magnitudes. -/
public def discardPeriod (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (covers : Fin prepared.flat.faceCount → List ParameterBox) (refined : 0 < extraDepth) :
    Boundary original covers :=
  ofFaces original covers (fun face => CurvatureObservation.Boundary.discardPeriod
    (original.faces.get face).2 (covers face) refined)

/-- The stored period discard retains the original face result at every original occurrence. -/
public theorem discardPeriod_get (refined : 0 < extraDepth) (face : Fin prepared.flat.faceCount) :
    (discardPeriod original covers refined).faces.get face =
      CurvatureObservation.Boundary.discardPeriod (original.faces.get face).2 (covers face) refined :=
  ofFaces_get _ face

/-- Read the actual edit decision at the selected original face and original parameter cell. -/
public def decision (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) :
    BoundaryCell (original.faces.get face).2 (covers face) row column :=
  ((saved.faces.get face).decisions.get row).get column

/-- At an original face and cell, the whole edit reads the same stored face decision. -/
public theorem decision_eq (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) :
    saved.decision face row column = ((saved.faces.get face).decisions.get row).get column := (rfl)

/-- Read whether the retained decision replaces the original occurrence. -/
public def editsCell (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) : Bool :=
  match saved.decision face row column with
  | .keep _ => false
  | .replace _ _ _ _ => true

/-- The retained edits agree exactly with the closed cover test on the actual original parameter cells. -/
public theorem editsCell_eq_meetsCover (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) :
    saved.editsCell face row column =
      meetsCover ((original.faces.get face).2.parameterBox row column) (covers face) := by
  unfold editsCell
  cases saved.decision face row column with
  | keep clear => exact clear.symm
  | replace hit _ _ _ => exact hit.symm

/-- If the checked cover overlaps the actual cell, the edit retains that occurrence as covered.

The premise is stated on the two original closed rational enclosures.
No particular point of the underlying crossing must be rational.
-/
public theorem editsCell_of_overlap (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) {cover : ParameterBox} (member : cover ∈ covers face)
    (overlap : ¬((original.faces.get face).2.parameterBox row column).Separated cover) :
    saved.editsCell face row column = true := by
  rw [saved.editsCell_eq_meetsCover face row column]
  cases hit : meetsCover ((original.faces.get face).2.parameterBox row column) (covers face)
  · exact (overlap (separated_of_meetsCover_false _ hit member)).elim
  · rfl

/-- A clear cell preserves the exact signed quarter reading of that original face and spatial tag. -/
public theorem clear_read_eq (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length)
    (clear : meetsCover ((original.faces.get face).2.parameterBox row column) (covers face) = false) :
    (saved.decision face row column).reading =
      (((original.faces.get face).2.samples.get row).get column).quarterRead := by
  cases saved.decision face row column with
  | keep retained => exact BoundaryCell.keep_reading retained
  | replace hit _ _ _ => exact (Bool.false_ne_true (clear.symm.trans hit)).elim

/-- The original mesh reading minus the edited reading is enclosed by the combined signed face allowances. -/
public theorem contains_residual (saved : Boundary original covers) :
    saved.residual.Contains (original.value - saved.value) := by
  constructor
  · rw [saved.lower_eq, original.value_eq, saved.value_eq, ← sumFin_sub]
    exact sumFin_le (fun face => (saved.faces.get face).contains_residual.1)
  · rw [saved.upper_eq, original.value_eq, saved.value_eq, ← sumFin_sub]
    exact sumFin_le (fun face => (saved.faces.get face).contains_residual.2)

/-- The combined allowance never exceeds the sum of the individual face magnitudes. -/
public theorem magnitude_le_face_magnitudes (saved : Boundary original covers) :
    saved.residual.magnitude ≤
      sumFin (fun face : Fin prepared.flat.faceCount => (saved.faces.get face).residual.magnitude) := by
  apply Basic.max_le
  · rw [saved.lower_eq, ← sumFin_neg]
    exact sumFin_le (fun face => Basic.le_max_left _ _)
  · rw [saved.upper_eq]
    exact sumFin_le (fun face => Basic.le_max_right _ _)

/-- The magnitude of the combined interval bounds the actual original finite difference. -/
public theorem abs_residual_le (saved : Boundary original covers) :
    Fraction.abs (original.value - saved.value) ≤ saved.residual.magnitude :=
  saved.residual.abs_le_magnitude saved.contains_residual

/-- The whole-mesh omitted curvature is bounded by the actual radial area allowances of its selected cells. -/
public theorem discardPeriod_abs_residual_le (refined : 0 < extraDepth) :
    let saved := discardPeriod original covers refined
    Fraction.abs (original.value - saved.value) ≤ sumFin (fun face : Fin prepared.flat.faceCount =>
      let observation := (original.faces.get face).2
      let removed := saved.faces.get face
      observation.sumGrid (fun row column =>
        ((removed.decisions.get row).get column).selectedWeight *
          ((observation.samples.get row).get column).periodMagnitude) / quarter.fullTurnDenominator) := by
  let saved := discardPeriod original covers refined
  refine saved.abs_residual_le.trans (saved.magnitude_le_face_magnitudes.trans_eq ?_)
  apply sumFin_congr
  intro face
  rw [discardPeriod_get refined face]
  exact CurvatureObservation.Boundary.discardPeriod_magnitude_eq refined

/-- The squared allowance used in the check of the original request. -/
public def allowanceSq (saved : Boundary original covers) : Rational :=
  saved.residual.magnitude ^ 2

/-- The actual mesh error is bounded by the computed square of the combined allowance. -/
public theorem sq_residual_le (saved : Boundary original covers) :
    (original.value - saved.value) ^ 2 ≤ saved.allowanceSq := by
  have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) saved.abs_residual_le 2
  rw [Purelib.Data.Rat.Bounds.Abs.abs_sq_direct] at paid
  exact paid

/-- The request either pays the combined allowance or retains the actual reason the budget was insufficient. -/
public inductive Payment (saved : Boundary original covers) (request : Request) where
  /-- The retained combined allowance is strictly below the requested squared error. -/
  | paid (within : saved.allowanceSq < request.targetSq)
  /-- The retained allowance reaches or exceeds the request. -/
  | inconclusive (unpaid : request.targetSq ≤ saved.allowanceSq)

/-- Check the combined squared allowance against the actual requested tolerance. -/
public def pay (saved : Boundary original covers) (request : Request) : Payment saved request :=
  if within : saved.allowanceSq < request.targetSq then .paid within
  else .inconclusive (Arithmetic.le_of_not_gt_direct within)

/-- A paid request certifies the original finite mesh difference at its supplied squared accuracy. -/
public theorem accurate (saved : Boundary original covers) {request : Request}
    (within : saved.allowanceSq < request.targetSq) : (original.value - saved.value) ^ 2 < request.targetSq :=
  saved.sq_residual_le.trans_lt within

end Boundary

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
