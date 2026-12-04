module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.BoundaryPeriod
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialProjective
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Cofactor
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Near-fold curvature allowances on the original lifted cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_mul_right)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}

namespace Sample

variable {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {row column : Cell}

/-- The original period numerator uses the squared volume of the retained frame. -/
public def periodFrameSq (sample : Sample seed jet quarter extraDepth row column) : Rational :=
  let original := sample.periodInput 0
  (Vector3.determinant original.first original.second original.transversal) ^ 2

/-- The actual original numerator uses the same ambient cofactor polynomial as the moving cell. -/
public theorem periodInput_cofactor_eq (sample : Sample seed jet quarter extraDepth row column) :
    let original := sample.periodInput 0
    Graph.pairing original.hessian.adjugate original.gradient original.gradient =
      (PolynomialJet.cofactorPolynomial equation).eval sample.crossing.point := by
  dsimp only
  rw [sample.periodInput_eq, sample.crossing.weightedPeriodInput_eq]
  exact (PolynomialJet.cofactorPolynomial_eval jet sample.crossing.point).symm

end Sample

/-- The ambient coordinate interval of the actual retained radial sample's physical motion.

Its center is the original bracket point. The radius pays every
sufficiently refined lift within the exact same original parameter cell.
-/
public def cofactorMotionInterval (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) : Bounds :=
  let center := ((original.samples.get row).get column).crossing.point axis
  let radius := coordinateMotion seed spatialDepth
  ⟨center - radius, center + radius,
    by
      have nonnegative := coordinateMotion_nonneg seed spatialDepth
      have twice := Arithmetic.add_le_add_direct nonnegative nonnegative
      rw [show (0 : Rational) + 0 = 0 by decide +kernel] at twice
      apply Arithmetic.sub_le_iff_le_add_direct.mpr
      exact (show center = center + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl center) twice).trans_eq (by ring1))⟩

/-- The coordinate interval has exactly twice the original cell's physical motion radius. -/
public theorem cofactorMotionInterval_width (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) :
    (original.cofactorMotionInterval row column axis).width = 2 * coordinateMotion seed spatialDepth := by
  change _ + coordinateMotion seed spatialDepth - (_ - coordinateMotion seed spatialDepth) = _
  ring1

/-- The centered ambient enclosure retains every original point paid by the actual physical motion. -/
private theorem cofactorMotionInterval_contains (row column : Fin original.cells.length) (axis : Fin 3)
    {point : Rational}
    (close : ratAbs (point - ((original.samples.get row).get column).crossing.point axis) ≤
      coordinateMotion seed spatialDepth) :
    (original.cofactorMotionInterval row column axis).Contains point := by
  let center := ((original.samples.get row).get column).crossing.point axis
  let radius := coordinateMotion seed spatialDepth
  have upper := (Basic.le_max_left (point - center) _).trans close
  have lower := (Basic.le_max_right (point - center) _).trans close
  rw [show -(point - center) = center - point by ring1] at lower
  change center - radius ≤ point ∧ point ≤ center + radius
  exact ⟨Arithmetic.sub_le_iff_le_add_direct.mpr
    ((Arithmetic.sub_le_iff_le_add_direct.mp lower).trans_eq (by ring1)),
    (Arithmetic.sub_le_iff_le_add_direct.mp upper).trans_eq (by ring1)⟩

/-- Evaluate an exact signed cofactor range on the original cell's physical enclosure. -/
public def cofactorRange (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Bounds :=
  (PolynomialJet.cofactorPolynomial equation).enclose (original.cofactorMotionInterval row column)

/-- Read the original signed enclosure from its exact cofactor polynomial and motion intervals. -/
public theorem cofactorRange_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : original.cofactorRange row column =
      (PolynomialJet.cofactorPolynomial equation).enclose (original.cofactorMotionInterval row column) :=
  (rfl)

/-- The cofactor enclosure width is at most the original polynomial rate times the displayed physical width. -/
public theorem cofactorRange_width_le (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) {radius : Rational}
    (magnitudes : ∀ axis, (original.cofactorMotionInterval row column axis).magnitude ≤ radius) :
    (original.cofactorRange row column).width ≤
      (PolynomialJet.cofactorPolynomial equation).widthCoefficient radius * (2 * coordinateMotion seed spatialDepth) :=
  (PolynomialJet.cofactorPolynomial equation).enclose_width_le (original.cofactorMotionInterval row column)
    magnitudes (fun axis => (original.cofactorMotionInterval_width row column axis).trans_le (Basic.le_refl _))

/-- The enclosure reads the cofactor of any actual, adequately refined query in this original parameter cell. -/
public theorem cofactorRange_contains_query (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (early : spatialDepth ≤ extraDepth) {point : Point Rational}
    (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩) {depth : Nat}
    (query : (original.cellLift row column point inside).CrossingSample depth) (late : spatialDepth ≤ depth) :
    (original.cofactorRange row column).Contains
      ((PolynomialJet.cofactorPolynomial equation).eval query.point) :=
  (PolynomialJet.cofactorPolynomial equation).eval_mem_enclose
    (original.cofactorMotionInterval row column) query.point fun axis =>
      cofactorMotionInterval_contains row column axis (original.cellLift_gap_le row column early inside query late axis)

/-- The retained original sample's period cofactor lies in the exact same range as later queries. -/
public theorem cofactorRange_contains_sample (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    let sample := ((original.samples.get row).get column).periodInput 0
    (original.cofactorRange row column).Contains
      (Graph.pairing sample.hessian.adjugate sample.gradient sample.gradient) := by
  dsimp only
  rw [((original.samples.get row).get column).periodInput_cofactor_eq]
  apply (PolynomialJet.cofactorPolynomial equation).eval_mem_enclose
  intro axis
  apply cofactorMotionInterval_contains row column axis
  rw [show ((original.samples.get row).get column).crossing.point axis -
    ((original.samples.get row).get column).crossing.point axis = 0 by ring1,
    show ratAbs (0 : Rational) = 0 by decide +kernel]
  exact coordinateMotion_nonneg seed spatialDepth

/-- The original quarter reading is small if the same cell sees a cofactor within the supplied tolerance of zero.

The allowance uses the actual original frame and the previously derived
positive denominator floor. Both the cofactor at the sample and the
near-zero cofactor value belong to the same original enclosure.
-/
public theorem quarterRead_abs_le_nearCofactor (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (refined : 0 < extraDepth) {near tolerance : Rational}
    (inside : (original.cofactorRange row column).Contains near) (small : ratAbs near ≤ tolerance) :
    let sample := (original.samples.get row).get column
    ratAbs sample.quarterRead ≤
      ((original.cofactorRange row column).width + tolerance) * sample.periodFrameSq /
        seed.uniformPeriodDenominatorFloor := by
  let sample := (original.samples.get row).get column
  let reading := sample.periodInput 0
  let cofactor := Graph.pairing reading.hessian.adjugate reading.gradient reading.gradient
  have changeBound := Bounds.abs_sub_le_width (original.cofactorRange_contains_sample row column) inside
  have magnitude : ratAbs cofactor ≤ (original.cofactorRange row column).width + tolerance := by
    rw [show cofactor = (cofactor - near) + near by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct changeBound small)
  exact (sample.quarterRead_abs_le_periodMagnitude refined).trans
    (sample.periodMagnitude_le_of_cofactor magnitude (Basic.le_refl sample.periodFrameSq))

/-- The original near-fold ceiling is the cofactor width times the actual squared frame over its positive floor. -/
public def nearFoldCeiling (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Rational :=
  (original.cofactorRange row column).width * ((original.samples.get row).get column).periodFrameSq /
    seed.uniformPeriodDenominatorFloor

/-- If the certified cofactor range meets zero, this original sample pays the computed near-fold ceiling. -/
public theorem quarterRead_abs_le_nearFold (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (refined : 0 < extraDepth)
    (meetsFold : (original.cofactorRange row column).Contains 0) :
    ratAbs ((original.samples.get row).get column).quarterRead ≤ original.nearFoldCeiling row column := by
  have zero : ratAbs (0 : Rational) ≤ 0 := by decide +kernel
  have paid := original.quarterRead_abs_le_nearCofactor row column refined meetsFold zero
  exact paid.trans_eq (by
    unfold nearFoldCeiling
    rw [show (original.cofactorRange row column).width + 0 =
      (original.cofactorRange row column).width by ring1])

/-- A shared positive floor pays any original near-fold width and frame ceiling.

The sufficient width can come either from the actual enclosure or its
explicit coefficient times the original physical displacement.
-/
public theorem nearFoldCeiling_le_of_floor (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) {floor numerator : Rational}
    (positive : 0 < floor) (below : floor ≤ seed.uniformPeriodDenominatorFloor)
    (bound : (original.cofactorRange row column).width * ((original.samples.get row).get column).periodFrameSq ≤
      numerator) :
    original.nearFoldCeiling row column ≤ numerator / floor := by
  let width := (original.cofactorRange row column).width
  let frame := ((original.samples.get row).get column).periodFrameSq
  have frameNonnegative : 0 ≤ frame := Arithmetic.sq_nonneg_direct _
  have numeratorNonnegative := (Arithmetic.mul_nonneg_direct
    ((original.cofactorRange row column).width_nonneg) frameNonnegative).trans bound
  change width * frame / seed.uniformPeriodDenominatorFloor ≤ _
  exact (Field.divide_mono bound seed.uniformPeriodDenominatorFloor_pos).trans
    (Field.div_le_div_of_nonneg_left_direct numeratorNonnegative positive below)

/-- Actual geometric enclosure widths pay the original near-fold ceiling at the common positive floor. -/
public theorem nearFoldCeiling_le_width_rate (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) {radius floor frame : Rational}
    (magnitudes : ∀ axis, (original.cofactorMotionInterval row column axis).magnitude ≤ radius)
    (positive : 0 < floor) (below : floor ≤ seed.uniformPeriodDenominatorFloor)
    (frameBound : ((original.samples.get row).get column).periodFrameSq ≤ frame) :
    original.nearFoldCeiling row column ≤
      ((PolynomialJet.cofactorPolynomial equation).widthCoefficient radius *
        (2 * coordinateMotion seed spatialDepth)) * frame / floor := by
  have frameNonnegative : 0 ≤ ((original.samples.get row).get column).periodFrameSq := Arithmetic.sq_nonneg_direct _
  have width := original.cofactorRange_width_le row column magnitudes
  exact original.nearFoldCeiling_le_of_floor row column positive below
    (Arithmetic.mul_le_mul_direct width frameBound frameNonnegative
      ((original.cofactorRange row column).width_nonneg.trans width))

namespace Boundary

variable {cover : List Box} {ceiling : Rational}

/-- Apply the original boundary editor to cover hits with an actual near-fold budget.

Every hit's original cofactor enclosure must meet zero and its actual
squared frame and denominator certify the same supplied ceiling. All
clear cells keep their exact original signed readings.
-/
public def discardNearFold (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (cover : List Box) (ceiling : Rational) (refined : 0 < extraDepth)
    (paid : ∀ row column, meetsCover (original.parameterBox row column) cover = true →
      (original.cofactorRange row column).Contains 0 ∧ original.nearFoldCeiling row column ≤ ceiling) :
    Boundary original cover :=
  discardWithCeilings original cover (fun _ _ => ceiling) (fun row column hit =>
    (original.quarterRead_abs_le_nearFold row column refined (paid row column hit).1).trans (paid row column hit).2)

/-- The covered near-fold omission costs its actual selected radial weight times the common ceiling. -/
public theorem discardNearFold_abs_residual_le (refined : 0 < extraDepth)
    (paid : ∀ row column, meetsCover (original.parameterBox row column) cover = true →
      (original.cofactorRange row column).Contains 0 ∧ original.nearFoldCeiling row column ≤ ceiling) :
    let saved := discardNearFold original cover ceiling refined paid
    ratAbs (original.value - saved.value) ≤ saved.selectedArea * ceiling / quarter.fullTurnDenominator := by
  let saved := discardNearFold original cover ceiling refined paid
  let selected := fun row column => ((saved.decisions.get row).get column).selectedWeight
  have actual : saved.residual.magnitude =
      original.sumGrid (fun row column => selected row column * ceiling) / quarter.fullTurnDenominator :=
    discardWithCeilings_magnitude_eq (fun _ _ => ceiling) (fun row column hit =>
      (original.quarterRead_abs_le_nearFold row column refined (paid row column hit).1).trans (paid row column hit).2)
  refine saved.abs_residual_le.trans_eq (actual.trans ?_)
  apply congrArg (fun sum : Rational => sum / quarter.fullTurnDenominator)
  rw [saved.selectedArea_eq, original.sumGrid_eq, original.sumGrid_eq, ← sumFin_mul_right]
  exact sumFin_congr (fun row => sumFin_mul_right (selected row) ceiling)

end Boundary
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
