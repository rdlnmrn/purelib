module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cover
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Connection
public import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Geodesic
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
-- The closed pivot-sign proof reduces the original height and normalized graph equation.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Chart
-- The same pivot proof reduces the original sparse derivative and signed enclosure.
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Field.Finite
import Purelib.Tactic.Ring

/-! # Signed curvature bounds for the original height-trim uncertainty cover -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- An ambient box containing exactly the needed coordinate ranges for the original unit graph. -/
private def ambient : Purelib.Geometry.Space.Box :=
  ⟨fun axis => if axis.val = 2 then ⟨0, 2, by decide +kernel⟩ else unit⟩

/-- The original ambient equation is the normal coordinate minus the original sparse height. -/
private abbrev equation := polynomialEquation height 2

/-- The original first derivative ranges on the displayed ambient box. -/
private def firstRanges : DerivativeRanges equation ambient :=
  DerivativeRanges.ofEquation equation ambient

/-- The original ambient polynomial jet with both first and second derivative caches. -/
private def jet : PolynomialJet firstRanges := PolynomialJet.ofRanges firstRanges

/-- The original graph equation has positive unit derivative in the actual normal direction. -/
private def regular : StrictSign (firstRanges.bounds.get 2) := by
  apply StrictSign.positive
  rw [firstRanges.bounds_eq]
  unfold equation polynomialEquation height
  decide +kernel

/-- Lift one original parameter tag to the actual polynomial graph in ambient variable order. -/
private def lift (point : Canonical) : Fin 3 → Rational :=
  ambientCoordinate (polynomialPosition height 2 ⟨point.re, point.im⟩)

/-- The original lifted parameter box lies inside the ambient box of the retained jet. -/
private theorem lift_mem (point : Canonical) (inside : Box.unit.Contains point) : ambient.Contains (lift point) := by
  have yNonnegative : 0 ≤ point.im := inside.2.2.1
  have xNonnegative : 0 ≤ point.re := inside.1
  have xUpper : point.re ≤ 1 := inside.2.1
  have yUpper : point.im ≤ 1 := inside.2.2.2
  intro axis
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact ⟨inside.1, inside.2.1⟩
  · exact ⟨inside.2.2.1, inside.2.2.2⟩
  · change 0 ≤ height.eval (⟨point.re, point.im⟩ : Point Rational).environment ∧
      height.eval (⟨point.re, point.im⟩ : Point Rational).environment ≤ 2
    rw [height_eval]
    have yFactor := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (show (0 : Rational) < 1 by decide +kernel) yNonnegative
    refine ⟨Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct xNonnegative xNonnegative)
      yFactor.le, ?_⟩
    have monotone := (fiber_le_of_x_le yNonnegative xNonnegative xUpper).trans (fiber_le_of_y_le 1 yUpper)
    exact monotone.trans_eq (by decide +kernel)

/-- The original normalized curvature density sampled on the actual polynomial graph. -/
public def curvatureSource (grid : QuarterPeriod.Quadrature) : Canonical → Rational :=
  jet.fullTurnSource 2 grid lift

/-- The original formal ambient gradient reads the transverse slope and the unit normal pivot. -/
private theorem originalGradient (point : Canonical) :
    PolynomialJet.gradient firstRanges 2 (lift point) =
      ⟨-(2 * point.re * (1 + point.im)), -(point.re ^ 2), 1⟩ := by
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  have first : equation.coordinateDerivative 0 = (Sparse.constant (-2)).mul (x.mul ((Sparse.constant 1).add y)) := rfl
  have last : equation.coordinateDerivative 1 = (Sparse.constant (-1)).mul (x.mul x) := rfl
  have normal : equation.coordinateDerivative 2 = Sparse.constant 1 := rfl
  rw [PolynomialJet.gradient_original]
  change (⟨(equation.coordinateDerivative 0).eval (lift point),
    (equation.coordinateDerivative 1).eval (lift point),
    (equation.coordinateDerivative 2).eval (lift point)⟩ : Vector3 Rational) = _
  rw [first, last, normal]
  dsimp only [x, y]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  have horizontal : lift point 0 = point.re := rfl
  have vertical : lift point 1 = point.im := rfl
  rw [horizontal, vertical]
  apply Vector3.ext <;> ring1

/-- The formal second ambient partials read the original second slope changes and vanish in normal directions. -/
private theorem originalHessian (point : Canonical) :
    jet.hessian 2 (lift point) = ⟨-(2 * (1 + point.im)), -(2 * point.re), 0,
      -(2 * point.re), 0, 0, 0, 0, 0⟩ := by
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let entry (row column : Fin 3) : Sparse Rational 3 :=
    if row.val = 0 ∧ column.val = 0 then (Sparse.constant (-2)).mul ((Sparse.constant 1).add y)
    else if (row.val = 0 ∧ column.val = 1) ∨ (row.val = 1 ∧ column.val = 0) then (Sparse.constant (-2)).mul x
    else Sparse.constant 0
  have computed : ∀ row column : Fin 3,
      (equation.coordinateDerivative row).coordinateDerivative column = entry row column := by
    intro row column
    rcases Purelib.Data.Fin.Cases.three row with rfl | rfl | rfl <;>
      rcases Purelib.Data.Fin.Cases.three column with rfl | rfl | rfl <;> rfl
  rw [jet.hessian_original]
  dsimp only
  simp only [computed]
  change (⟨((Sparse.constant (-2)).mul ((Sparse.constant 1).add y)).eval (lift point),
    ((Sparse.constant (-2)).mul x).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point),
    ((Sparse.constant (-2)).mul x).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point),
    (Sparse.constant 0 : Sparse Rational 3).eval (lift point)⟩ : Matrix3 Rational) = _
  have xRead : lift point 0 = point.re := rfl
  have yRead : lift point 1 = point.im := rfl
  dsimp only [x, y]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, xRead, yRead]
  have horizontal : (-2 : Rational) * (1 + point.im) = -(2 * (1 + point.im)) := by ring1
  have vertical : (-2 : Rational) * point.re = -(2 * point.re) := by ring1
  rw [horizontal, vertical]

/-- At each unchanged physical tag, the original ambient and intrinsic readings have the same Gaussian coefficient.

The retained ambient jet uses the literal original sparse level. The
intrinsic expression uses the induced Euclidean graph metric at that
same point. Both use the identical rational period grid and normalization.
-/
public theorem curvatureSource_intrinsic
    {partials : Field.Expressions (polynomialMetric height)}
    {connection : Connection.Expressions (polynomialMetric height) partials}
    (expression : Curvature.Expressions connection) (grid : QuarterPeriod.Quadrature) (point : Canonical) :
    let parameter : Point Rational := ⟨point.re, point.im⟩
    let metric := polynomialMetric height
    curvatureSource grid point =
      expression.gaussian.eval parameter.environment * grid.density (metric.formAt parameter).determinant /
        grid.fullTurnDenominator := by
  let parameter : Point Rational := ⟨point.re, point.im⟩
  let gradient := PolynomialJet.gradient firstRanges 2 (lift point)
  let ambientHessian := jet.hessian 2 (lift point)
  have gradientRead := originalGradient point
  have hessianRead := originalHessian point
  have pivot : gradient.s ≠ 0 := by
    change (PolynomialJet.gradient firstRanges 2 (lift point)).s ≠ 0
    rw [gradientRead]
    exact (by decide +kernel : (1 : Rational) ≠ 0)
  have slopeRead : Graph.slope gradient = polynomialSlope height parameter := by
    change Graph.slope (PolynomialJet.gradient firstRanges 2 (lift point)) = _
    rw [gradientRead, slope_eq]
    dsimp only [Graph.slope, parameter]
    simp only [-eq_self, -iff_self, Fraction.Field.Finite.rational_div_one]
    apply Point.ext <;> ring1
  have secondRead : Graph.hessian gradient.s ambientHessian (Graph.slope gradient) =
      polynomialHessian height parameter := by
    change Graph.hessian (PolynomialJet.gradient firstRanges 2 (lift point)).s (jet.hessian 2 (lift point))
      (Graph.slope gradient) = _
    rw [gradientRead, hessianRead, Arc.hessian_eq]
    apply Matrix.ext <;>
      dsimp only [Graph.hessian, Graph.pairing, Graph.tangentX, Graph.tangentY,
        Matrix3.rowMul, Vector3.dot, parameter] <;>
      simp only [-eq_self, -iff_self, Fraction.Field.Finite.rational_div_one] <;> ring1
  dsimp only
  rw [curvatureSource, PolynomialJet.fullTurnSource_eval, PolynomialJet.fullTurnValue_formula,
    polynomialGaussian_eq, polynomialMetric_formAt]
  change gaussian gradient ambientHessian * grid.density (gram (slope gradient)).determinant /
    grid.fullTurnDenominator = _
  rw [gaussian_eq_graph gradient ambientHessian pivot, secondRead, slopeRead]

/-- Every original ambient coordinate varies by at most five times the transverse absolute increments. -/
private theorem lift_variation {first last : Canonical} (firstInside : Box.unit.Contains first)
    (lastInside : Box.unit.Contains last) (axis : Fin 3) :
    Fraction.abs (lift first axis - lift last axis) ≤
      5 * (Fraction.abs (first.re - last.re) + Fraction.abs (first.im - last.im)) := by
  let dx := Fraction.abs (first.re - last.re)
  let dy := Fraction.abs (first.im - last.im)
  have dxNonnegative : 0 ≤ dx := Arithmetic.abs_nonneg_direct _
  have dyNonnegative : 0 ≤ dy := Arithmetic.abs_nonneg_direct _
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · change dx ≤ 5 * (dx + dy)
    calc
      dx = 1 * dx + 0 := by ring1
      _ ≤ 5 * dx + 5 * dy := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) dxNonnegative)
        (Arithmetic.mul_nonneg_direct (by decide +kernel) dyNonnegative)
      _ = _ := by ring1
  · change dy ≤ 5 * (dx + dy)
    calc
      dy = 0 + 1 * dy := by ring1
      _ ≤ 5 * dx + 5 * dy := Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) dxNonnegative)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) dyNonnegative)
      _ = _ := by ring1
  · change Fraction.abs (height.eval (⟨first.re, first.im⟩ : Point Rational).environment -
      height.eval (⟨last.re, last.im⟩ : Point Rational).environment) ≤ _
    rw [height_eval, height_eval]
    have diff : fiber first.im first.re - fiber last.im last.re =
        (first.re - last.re) * ((first.re + last.re) * (1 + first.im)) +
          last.re ^ 2 * (first.im - last.im) := by
      unfold fiber
      ring1
    have bothX : 0 ≤ first.re + last.re := add_nonnegative firstInside.1 lastInside.1
    have bothXUpper : first.re + last.re ≤ (2 : Rational) :=
      (Arithmetic.add_le_add_direct firstInside.2.1 lastInside.2.1).trans_eq (by decide +kernel)
    have firstY : 0 ≤ 1 + first.im := add_nonnegative (by decide +kernel) firstInside.2.2.1
    have firstYUpper : 1 + first.im ≤ (2 : Rational) :=
      (Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl) firstInside.2.2.2).trans_eq
        (by decide +kernel)
    have factor : (first.re + last.re) * (1 + first.im) ≤ (4 : Rational) :=
      (Arithmetic.mul_le_mul_direct bothXUpper firstYUpper firstY (by decide +kernel)).trans_eq (by decide +kernel)
    have square : last.re ^ 2 ≤ 1 :=
      (Bounds.Square.sq_le_sq_of_nonneg lastInside.2.1 lastInside.1 (by decide +kernel)).trans_eq
        (by decide +kernel)
    rw [diff]
    calc
      _ ≤ Fraction.abs ((first.re - last.re) * ((first.re + last.re) * (1 + first.im))) +
          Fraction.abs (last.re ^ 2 * (first.im - last.im)) := Bounds.Abs.abs_add_le_direct _ _
      _ = dx * ((first.re + last.re) * (1 + first.im)) + last.re ^ 2 * dy := by
        rw [Bounds.Abs.abs_mul_direct (first.re - last.re) _,
          Bounds.Abs.abs_mul_direct (last.re ^ 2) (first.im - last.im),
          Bounds.Abs.abs_of_nonnegative (Arithmetic.mul_nonneg_direct bothX firstY),
          Bounds.Abs.abs_of_nonnegative (Arithmetic.sq_nonneg_direct _)]
      _ ≤ dx * 4 + 1 * dy := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct factor dxNonnegative)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct square dyNonnegative)
      _ ≤ dx * 5 + 5 * dy := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) dxNonnegative)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) dyNonnegative)
      _ = _ := by ring1

/-- The original signed cofactor period variation uses the exact unit normal pivot. -/
private def originalVariation : PolynomialJet.PeriodVariation jet 2 :=
  jet.periodVariation 2 1 (by decide +kernel) fun point _ => by
    rw [PolynomialJet.gradient_pivot]
    have normal : equation.coordinateDerivative 2 = Sparse.constant 1 := rfl
    rw [normal, Sparse.eval_constant]
    decide +kernel

/-- A uniform rational spatial secant bound for the original normalized height curvature. -/
public def curvatureSpatialRate : Rational := 5 * (originalVariation.spatial + 1)

/-- The actual spatial secant rate is nonnegative. -/
public theorem curvatureSpatialRate_nonnegative : 0 ≤ curvatureSpatialRate :=
  Arithmetic.mul_nonneg_direct (by decide +kernel)
    (add_nonnegative originalVariation.spatial_nonnegative (by decide +kernel))

/-- The original masked coefficient's unmasked source varies over the unit box with one rational spatial rate.

The actual ambient lift is bounded using its two transverse increments.
Each original quarter tag compares the same cofactor and denominator
at that fixed tag. The common positive period normalization only lowers
the bound. All comparisons are rational.
-/
public theorem curvatureSource_secant (grid : QuarterPeriod.Quadrature) {first last : Canonical}
    (firstInside : Box.unit.Contains first) (lastInside : Box.unit.Contains last) :
    Fraction.abs (curvatureSource grid first - curvatureSource grid last) ≤ curvatureSpatialRate *
      (Fraction.abs (first.re - last.re) + Fraction.abs (first.im - last.im)) := by
  let distance := Fraction.abs (first.re - last.re) + Fraction.abs (first.im - last.im)
  let radius := 5 * distance
  let variation := originalVariation
  let slope := variation.spatial
  let target := (slope + 1) * radius
  have distanceNonnegative : 0 ≤ distance :=
    add_nonnegative (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _)
  have radiusNonnegative : 0 ≤ radius := Arithmetic.mul_nonneg_direct (by decide +kernel) distanceNonnegative
  have targetNonnegative : 0 ≤ target := Arithmetic.mul_nonneg_direct
    (add_nonnegative variation.spatial_nonnegative (by decide +kernel)) radiusNonnegative
  have slopeBound : slope ≤ (slope + 1) ^ 2 := by
    have extra := add_nonnegative (Arithmetic.sq_nonneg_direct slope)
      (add_nonnegative variation.spatial_nonnegative (by decide +kernel : (0 : Rational) ≤ 1))
    calc
      slope = slope + 0 := by ring1
      _ ≤ slope + (slope ^ 2 + (slope + 1)) := Arithmetic.add_le_add_direct le_rfl extra
      _ = _ := by ring1
  have movement (axis : Fin 3) : (lift first axis - lift last axis) ^ 2 ≤ radius ^ 2 := by
    have bound := Bounds.Square.sq_le_sq_of_nonneg (lift_variation firstInside lastInside axis)
      (Arithmetic.abs_nonneg_direct _) radiusNonnegative
    exact (Bounds.Abs.abs_sq_direct _).symm.trans_le bound
  have sameTime (cell : Clock) (member : cell ∈ grid.cells) :
      Fraction.abs (jet.periodValue 2 (lift first) cell.start - jet.periodValue 2 (lift last) cell.start) ≤ target := by
    have inside := (grid.contained member).1
    have paid := variation.paid (lift first) (lift last) cell.start cell.start (radius ^ 2)
      (lift_mem first firstInside) (lift_mem last lastInside) inside.1 inside.2 inside.1 inside.2
      (Arithmetic.sq_nonneg_direct _) movement
    have discard : slope * radius ^ 2 + variation.auxiliary * (cell.start - cell.start) ^ 2 =
        slope * radius ^ 2 := by ring1
    have squared : (jet.periodValue 2 (lift first) cell.start - jet.periodValue 2 (lift last) cell.start) ^ 2 ≤
        target ^ 2 := (paid.trans_eq discard).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound (Arithmetic.sq_nonneg_direct _)).trans_eq (by
        unfold target
        ring1))
    have signed := Bounds.Square.signed_bounds_of_sq_le_sq targetNonnegative squared
    exact Basic.max_le signed.2 ((Arithmetic.neg_le_neg_direct signed.1).trans_eq (neg_neg _))
  have paid := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => jet.periodValue 2 (lift first) cell.start)
    (fun cell => jet.periodValue 2 (lift last) cell.start) sameTime
  have unitWidth : (1 : Rational) - 0 = 1 := by decide +kernel
  rw [unitWidth, Fraction.Field.one_mul] at paid
  rw [curvatureSource, PolynomialJet.fullTurnSource_eval, PolynomialJet.fullTurnSource_eval,
    PolynomialJet.fullTurnValue_periodReading, PolynomialJet.fullTurnValue_periodReading]
  let before := Clock.taggedReading grid.cells (jet.periodValue 2 (lift first))
  let after := Clock.taggedReading grid.cells (jet.periodValue 2 (lift last))
  let divisor := grid.fullTurnDenominator
  change Fraction.abs (before / divisor - after / divisor) ≤ curvatureSpatialRate * distance
  have divided : before / divisor - after / divisor = (before - after) / divisor := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have absDiv : Fraction.abs ((before - after) / divisor) = Fraction.abs (before - after) / divisor := by
    have positive : (0 : Rational) < divisor :=
      (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le]
  rw [divided, absDiv]
  exact ((Field.divide_le_self (Arithmetic.abs_nonneg_direct _)
    ((by decide +kernel : (1 : Rational) ≤ 4).trans grid.four_le_fullTurnDenominator)).trans paid).trans_eq (by
      unfold target radius slope variation curvatureSpatialRate
      ring1)

/-- An executable signed ceiling for the original normalized curvature density.

Only the checked polynomial gradient and Hessian ranges on the original
ambient box and the retained quarter-period quadrature determine the ceiling.
-/
public def curvatureCeiling (grid : QuarterPeriod.Quadrature) :
    {ceiling : Rational // 0 ≤ ceiling ∧ ∀ point, Box.unit.Contains point →
      -ceiling ≤ curvatureSource grid point ∧ curvatureSource grid point ≤ ceiling} :=
  let magnitude := jet.fullTurnMagnitude 2 grid (jet.encloseCurvature 2 regular)
  ⟨magnitude.val, magnitude.property.1,
    fun point inside => by
      rw [curvatureSource, PolynomialJet.fullTurnSource_eval]
      exact magnitude.property.2 (lift point) (lift_mem point inside)⟩

/-- Retain the original curvature ceiling and one shared max-coordinate secant bound on the unit square. -/
public def curvatureSpatialBounds (grid : QuarterPeriod.Quadrature) : Box.AbsoluteBounds Box.unit
    (curvatureSource grid) := by
  let ceiling := curvatureCeiling grid
  have doubleNonnegative : (0 : Rational) ≤ 2 := by decide +kernel
  refine ⟨⟨ceiling.val, 2 * curvatureSpatialRate⟩, ceiling.property.1,
    Arithmetic.mul_nonneg_direct doubleNonnegative curvatureSpatialRate_nonnegative, ?_, ?_⟩
  · intro tag inside
    have paid := ceiling.property.2 tag inside
    exact Basic.max_le paid.2 ((Arithmetic.neg_le_neg_direct paid.1).trans_eq (neg_neg _))
  · intro first last firstInside lastInside
    let dx := Fraction.abs (first.re - last.re)
    let dy := Fraction.abs (first.im - last.im)
    let displacement := max dx dy
    have two : dx + dy ≤ 2 * displacement :=
      (Arithmetic.add_le_add_direct (Basic.le_max_left _ _) (Basic.le_max_right _ _)).trans_eq (by ring1)
    exact (curvatureSource_secant grid firstInside lastInside).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct two curvatureSpatialRate_nonnegative).trans_eq (by ring1))

/-- Read the original signed curvature samples in the actual finite boundary-cover mesh.

The mesh is selected with the existing extra-content request. Its selected
original tags read the same sparse graph, including those in the unresolved
strip. The cover order and all signed occurrences are retained by the mesh.
-/
public def boundaryReading (grid : QuarterPeriod.Quadrature) {depth : Nat}
    (slab : Slab unit depth) (verticalDepth : Nat) (extra : Rational) : Rational :=
  let cover := slab.enclosures verticalDepth
  let samples := ((coverMesh Box.unit cover extra).observe (curvatureSource grid)).boundarySamples cover
  (samples.map Sample.weighted).sum

/-- Pay the actual selected signed curvature by the two geometric widths and the mesh allowance.

The two dyadic terms come from the original horizontal and ordinate
refinements. The positive extra term pays the cover enlargement by the
existing mesh builder. This comparison holds at each retained quadrature.
-/
public theorem boundaryReading_bound (grid : QuarterPeriod.Quadrature) {depth : Nat}
    (slab : Slab unit depth) (verticalDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    let allowance := ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth + extra) *
      (curvatureCeiling grid).val;
    -allowance ≤ boundaryReading grid slab verticalDepth extra ∧
      boundaryReading grid slab verticalDepth extra ≤ allowance := by
  let cover := slab.enclosures verticalDepth
  let ceiling := curvatureCeiling grid
  have paid := coverMesh_observation_weighted_bounds Box.unit cover positive
    ceiling.property.1 (curvatureSource grid) ceiling.property.2
  have area := slab.enclosures_area verticalDepth
  have unitWidth : unit.width = 1 := by decide +kernel
  rw [unitWidth] at area
  simp only [mul_one] at area
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.add_le_add_right_direct area extra) ceiling.property.1
  exact ⟨(Arithmetic.neg_le_neg_direct scaled).trans paid.1, paid.2.trans scaled⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
