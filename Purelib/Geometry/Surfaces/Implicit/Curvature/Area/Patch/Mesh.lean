module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Refinement
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Point
import Purelib.Tactic.Ring

/-! # Original tagged refinement of signed graph curvature area -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (Observation)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The two signed bounds of the same original scalar follow from its absolute-value bound. -/
private theorem signed_of_abs_le {value error : Rational} (paid : Fraction.abs value ≤ error) :
    -error ≤ value ∧ value ≤ error := by
  have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right value (-value)).trans paid)
  rw [show -(-value) = value by ring1] at lower
  exact ⟨lower, (Basic.le_max_left value (-value)).trans paid⟩

/-- The two signed bounds of one scalar pay that same scalar's absolute value. -/
private theorem abs_le_of_signed {value error : Rational} (paid : -error ≤ value ∧ value ≤ error) :
    Fraction.abs value ≤ error := by
  have lower := Arithmetic.neg_le_neg_direct paid.1
  rw [show -(-error) = error by ring1] at lower
  exact Basic.max_le paid.2 lower

namespace Graph.Patch

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {first : DerivativeRanges equation ambient}

/-- Both original planar widths are at most a paid nonnegative diagonal radius. -/
private theorem cell_widths_le (cell : Box) {span : Rational} (nonnegative : 0 ≤ span)
    (fine : cell.diagonalSq ≤ span ^ 2) : cell.widthX ≤ span ∧ cell.widthY ≤ span := by
  rw [cell.diagonalSq_eq_original] at fine
  constructor
  · apply Arithmetic.nonnegative_le_of_sq_le_sq nonnegative
    exact ((show cell.widthX ^ 2 = cell.widthX ^ 2 + 0 by ring1).le.trans
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct cell.widthY))).trans fine
  · apply Arithmetic.nonnegative_le_of_sq_le_sq nonnegative
    exact ((show cell.widthY ^ 2 = 0 + cell.widthY ^ 2 by ring1).le.trans
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct cell.widthX) le_rfl)).trans fine

/-- A finite original mesh pays fixed-depth curvature oscillation using its actual leaf fineness. -/
private theorem mesh_oscillates (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (variation : PolynomialJet.PeriodVariation jet normal) (grid : QuarterPeriod.Quadrature) (depth : Nat)
    {box : Box} (mesh : Mesh box) (refines : box.Refines patch.parameterBox)
    {span error : Rational} (spanNonnegative : 0 ≤ span) (errorNonnegative : 0 ≤ error)
    (fine : mesh.Fine (span ^ 2))
    (pay : variation.spatial * (patch.liftRadiusOfWidths span span depth depth) ^ 2 ≤
      (grid.fullTurnDenominator * error) ^ 2) :
    mesh.Oscillates (jet.fullTurnSource normal grid (patch.taggedLift depth)) error := by
  induction mesh with
  | @leaf box tag =>
    intro point inside
    have widths := cell_widths_le box spanNonnegative fine
    have radius := patch.liftRadiusOfWidths_mono widths.1 widths.2 depth depth
    have localPaid := (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.pow_le_pow_direct (patch.liftRadius_nonnegative box depth depth) radius 2)
        variation.spatial_nonnegative).trans pay
    exact signed_of_abs_le (patch.fullTurnSource_abs_sub_le_of_cell jet variation grid refines inside tag.inside
      depth depth errorNonnegative localPaid)
  | @vertical box cut inside left right leftIH rightIH =>
    exact ⟨leftIH ((box.verticalLeft_refines cut inside).trans refines) fine.1,
      rightIH ((box.verticalRight_refines cut inside).trans refines) fine.2⟩
  | @horizontal box cut inside lower upper lowerIH upperIH =>
    exact ⟨lowerIH ((box.horizontalLower_refines cut inside).trans refines) fine.1,
      upperIH ((box.horizontalUpper_refines cut inside).trans refines) fine.2⟩

/-- Changing the lift depth at the same original tag uses only the two retained bracket widths. -/
private theorem same_tag_abs_sub_le (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (variation : PolynomialJet.PeriodVariation jet normal) (grid : QuarterPeriod.Quadrature)
    (firstDepth lastDepth : Nat) (tag : Canonical) (inside : patch.parameterBox.Contains tag)
    {error : Rational} (nonnegative : 0 ≤ error)
    (pay : variation.spatial * (patch.liftRadiusOfWidths 0 0 firstDepth lastDepth) ^ 2 ≤
      (grid.fullTurnDenominator * error) ^ 2) :
    Fraction.abs (jet.fullTurnSource normal grid (patch.taggedLift firstDepth) tag -
      jet.fullTurnSource normal grid (patch.taggedLift lastDepth) tag) ≤ error := by
  let cell := Box.Point.pointBox tag
  have refines : cell.Refines patch.parameterBox := inside
  have fixed : patch.liftRadius cell firstDepth lastDepth = patch.liftRadiusOfWidths 0 0 firstDepth lastDepth := by
    change patch.liftRadiusOfWidths (tag.re - tag.re) (tag.im - tag.im) firstDepth lastDepth = _
    rw [sub_self, sub_self]
  apply patch.fullTurnSource_abs_sub_le_of_cell jet variation grid refines
    (Box.Point.pointBox_contains tag) (Box.Point.pointBox_contains tag) firstDepth lastDepth nonnegative
  rw [fixed]
  exact pay

/-- Compare the actual original observations of a mesh and its retained one-step rectangle refinement.

Both observations use the same auxiliary grid and may choose different
graph bracket depths. Each original leaf's fineness pays its new tags.
A separate same-tag allowance pays the change of bracket depths on the
refined mesh, and exact original content weights account for both errors.
-/
public theorem observed_refineOnce_abs_sub_le (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (variation : PolynomialJet.PeriodVariation jet normal) (grid : QuarterPeriod.Quadrature)
    (firstDepth lastDepth : Nat) (mesh : Mesh patch.parameterBox)
    (left : Observation mesh (jet.fullTurnSource normal grid (patch.taggedLift firstDepth)))
    (right : Observation mesh.refineOnce (jet.fullTurnSource normal grid (patch.taggedLift lastDepth)))
    {span spatialError depthError : Rational} (spanNonnegative : 0 ≤ span)
    (spatialNonnegative : 0 ≤ spatialError) (depthNonnegative : 0 ≤ depthError) (fine : mesh.Fine (span ^ 2))
    (spatialPay : variation.spatial * (patch.liftRadiusOfWidths span span firstDepth firstDepth) ^ 2 ≤
      (grid.fullTurnDenominator * spatialError) ^ 2)
    (depthPay : variation.spatial * (patch.liftRadiusOfWidths 0 0 firstDepth lastDepth) ^ 2 ≤
      (grid.fullTurnDenominator * depthError) ^ 2) :
    Fraction.abs (left.total - right.total) ≤ Box.Content.boxContent patch.parameterBox *
      (spatialError + depthError) := by
  let firstSource := jet.fullTurnSource normal grid (patch.taggedLift firstDepth)
  let lastSource := jet.fullTurnSource normal grid (patch.taggedLift lastDepth)
  let middle := mesh.refineOnce.reading firstSource
  let area := Box.Content.boxContent patch.parameterBox
  have space := mesh_oscillates patch jet variation grid firstDepth mesh (Box.refines_refl _) spanNonnegative
    spatialNonnegative fine spatialPay
  have spatialBound := abs_le_of_signed (mesh.refineOnce_reading_bounds firstSource spatialError space)
  have bracketBound := mesh.refineOnce.reading_sub_le firstSource lastSource (error := depthError)
    (fun tag inside => same_tag_abs_sub_le patch jet variation grid firstDepth lastDepth tag inside
      depthNonnegative depthPay)
  rw [left.total_reading, right.total_reading]
  have split : mesh.reading firstSource - mesh.refineOnce.reading lastSource =
      (mesh.reading firstSource - middle) + (middle - mesh.refineOnce.reading lastSource) := by ring1
  rw [split]
  have spatial : Fraction.abs (mesh.reading firstSource - middle) ≤ spatialError * area := by
    rw [abs_sub_comm_direct]
    exact spatialBound
  calc
    _ ≤ Fraction.abs (mesh.reading firstSource - middle) +
        Fraction.abs (middle - mesh.refineOnce.reading lastSource) := abs_add_le_direct _ _
    _ ≤ spatialError * area + area * depthError := Arithmetic.add_le_add_direct spatial bracketBound
    _ = _ := by ring1

end Graph.Patch

namespace CurvatureArea.Bank

/-- A comparison of two original totals pays the discrepancy of their resolved original signed areas.

Each independently retained boundary area is multiplied by its own
certified curvature magnitude. Both allowances are kept even if the
original meshes partition the same parameter domain.
-/
public theorem resolved_abs_sub_le {firstSource lastSource : Canonical → Rational}
    {firstRoot lastRoot : Box} {firstMesh : Mesh firstRoot} {lastMesh : Mesh lastRoot}
    {first : Observation firstMesh firstSource} {last : Observation lastMesh lastSource}
    {firstCover lastCover : List Box} {firstMargin lastMargin firstCeiling lastCeiling : Rational}
    {firstNonnegative : 0 ≤ firstMargin} {lastNonnegative : 0 ≤ lastMargin}
    (firstBank : Bank first firstCover firstMargin firstCeiling firstNonnegative)
    (lastBank : Bank last lastCover lastMargin lastCeiling lastNonnegative)
    {error : Rational} (paid : Fraction.abs (first.total - last.total) ≤ error) :
    Fraction.abs (firstBank.resolved.value - lastBank.resolved.value) ≤
      error + firstBank.boundaryArea * firstCeiling + lastBank.boundaryArea * lastCeiling := by
  have firstOmitted := abs_le_of_signed firstBank.boundary_bound
  have lastOmitted := abs_le_of_signed lastBank.boundary_bound
  have split : firstBank.resolved.value - lastBank.resolved.value =
    (first.total - last.total) + (firstBank.resolved.value - first.total) +
      (last.total - lastBank.resolved.value) := by ring1
  have firstPaid : Fraction.abs (firstBank.resolved.value - first.total) ≤ firstBank.boundaryArea * firstCeiling := by
    rw [abs_sub_comm_direct]
    exact firstOmitted
  rw [split]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paid firstPaid)) lastOmitted)

end CurvatureArea.Bank

end Purelib.Geometry.Surfaces.Implicit
