module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.AmbientTrim.Boundary.Turning
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.DeterminantRange
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.RangeBudget
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Rational enclosures of the original level's directed induced geodesic rate -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add_contains sub_contains mul_contains scale_contains floorAt floorAt_contains
  dividePositive dividePositive_contains)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Connection Gram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
  (Quadrature)
open ContactTurningRange (Budget)

/-- The original contact's signed speed for the choice of pivot made at its entry. -/
@[expose] public def contactClockSpeed {level : Sparse Rational 2} {source} {cell : ClipCell level source}
    {depth : Nat} (piece : ContactPiece cell depth) (tag : Canonical) : Rational :=
  let port := piece.port false
  orientedValue port.rising (clipDerivative level port.axis tag)

/-- The original level-rate coefficient on this piece's genuine directed transverse clock. -/
@[expose] public def contactClockTurning (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (grid : Quadrature)
    (tag : Canonical) : Rational :=
  levelClockTurning height level grid (polynomialConnection height) tag (contactClockSpeed piece tag)

/-- A boxed scalar range retains the proof for every original evaluation in its domain. -/
private abbrev BoxValue (box : Box) (value : Canonical → Rational) :=
  {range : Bounds // ∀ tag, box.Contains tag → range.Contains (value tag)}

namespace BoxValue

variable {box : Box} {a b : Canonical → Rational}

/-- The exact constant scalar on the original box. -/
private def literal (value : Rational) : BoxValue box (fun _ => value) :=
  ⟨constant value, fun _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- A sparse polynomial evaluated at the actual parameter coordinates. -/
private def ofPolynomial (polynomial : Sparse Rational 2) : BoxValue box (clipValue polynomial) :=
  ⟨polynomial.enclose (clipCoordinates box), fun _ inside =>
    polynomial.eval_mem_enclose _ _ (clipCoordinates_mem inside)⟩

/-- Enclose the sum of two original observations. -/
private def add (first : BoxValue box a) (last : BoxValue box b) : BoxValue box (fun tag => a tag + b tag) :=
  ⟨Interval.Arithmetic.add first.val last.val, fun tag inside =>
    add_contains _ _ (first.property tag inside) (last.property tag inside)⟩

/-- Enclose the difference of two original observations. -/
private def sub (first : BoxValue box a) (last : BoxValue box b) : BoxValue box (fun tag => a tag - b tag) :=
  ⟨Interval.Arithmetic.sub first.val last.val, fun tag inside =>
    sub_contains (first.property tag inside) (last.property tag inside)⟩

/-- Enclose the product of two original observations. -/
private def mul (first : BoxValue box a) (last : BoxValue box b) : BoxValue box (fun tag => a tag * b tag) :=
  ⟨Interval.Arithmetic.mul first.val last.val, fun tag inside =>
    mul_contains _ _ (first.property tag inside) (last.property tag inside)⟩

/-- The interval square preserves the square of the same original observation. -/
private def square (first : BoxValue box a) : BoxValue box (fun tag => a tag ^ 2) :=
  ⟨first.val.square, fun tag inside => Bounds.square_contains (first.property tag inside)⟩

/-- Enclose original quotient evaluation with a checked positive denominator range. -/
private def divide (first : BoxValue box a) (last : BoxValue box b) (positive : 0 < last.val.lower) :
    BoxValue box (fun tag => a tag / b tag) :=
  ⟨dividePositive first.val last.val positive, fun tag inside =>
    dividePositive_contains positive (first.property tag inside) (last.property tag inside)⟩

/-- Tighten the lower endpoint using an independent analytic floor on the same domain. -/
private def floor (value : BoxValue box a) (lower : Rational) (paid : ∀ tag, box.Contains tag → lower ≤ a tag) :
    BoxValue box a :=
  ⟨floorAt value.val lower, fun tag inside => floorAt_contains (value.property tag inside) (paid tag inside)⟩

/-- An exact pointwise source identity transports the same retained interval. -/
private def reads (value : BoxValue box a) (same : ∀ tag, a tag = b tag) : BoxValue box b :=
  ⟨value.val, fun tag inside => same tag ▸ value.property tag inside⟩

end BoxValue

/-- The graph's original metric quadrance is the planar square and the original height differential square. -/
private theorem graphQuadrance_eq (height : Sparse Rational 2) (point direction : Point Rational) :
    let slope := polynomialSlope height point
    ((polynomialMetric height).formAt point).quadrance direction = direction.x ^ 2 + direction.y ^ 2 +
      (slope.x * direction.x + slope.y * direction.y) ^ 2 := by
  rw [polynomialMetric_formAt]
  unfold Gram.quadrance Gram.pairing
  rw [gram, Gram.ofCoefficients_matrix]
  dsimp only [tangentX, tangentY, Vector3.dot]
  ring1

/-- The physical squared clock speed is bounded by the planar tangent quadrance. -/
private theorem clockSpeed_sq_le {level : Sparse Rational 2} {source} {cell : ClipCell level source}
    {depth : Nat} (piece : ContactPiece cell depth) (tag : Canonical) :
    let velocity := levelVelocity level ⟨tag.re, tag.im⟩
    contactClockSpeed piece tag ^ 2 ≤ velocity.x ^ 2 + velocity.y ^ 2 := by
  let tx := clipDerivative level .x tag
  let ty := clipDerivative level .y tag
  have opposite : (-ty) ^ 2 = ty ^ 2 := by ring1
  dsimp only
  rw [levelVelocity_eq_clipTangent]
  change (orientedValue (piece.port false).rising (clipDerivative level (piece.port false).axis tag)) ^ 2 ≤
    (-ty) ^ 2 + tx ^ 2
  cases (piece.port false).axis <;> cases (piece.port false).rising
  · exact (show (-tx) ^ 2 = tx ^ 2 by ring1).trans_le
      ((show tx ^ 2 = 0 + tx ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) le_rfl))
  · exact (show tx ^ 2 = 0 + tx ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) le_rfl)
  · exact (show (-ty) ^ 2 = (-ty) ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
  · exact opposite.symm.trans_le ((show (-ty) ^ 2 = (-ty) ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _)))

/-- Enclose the actual normalized geodesic coefficient on the same original leaf.

This enclosure uses exact rational slope and Hessian intervals. The
original pivot provides a positive clock and quadrance floor, and the
induced determinant has floor one. It can also be applied on a smaller
retained box inside the leaf, including the parameter bracket of a tag.
-/
public def contactTurningRange (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (grid : Quadrature)
    (box : Box) (insideLeaf : ∀ tag, box.Contains tag → cell.sample.box.Contains tag) :
    {range : Bounds // ∀ tag, box.Contains tag → range.Contains (contactClockTurning height piece grid tag)} := by
  let sx := BoxValue.ofPolynomial (box := box) (height.derivative 0)
  let sy := BoxValue.ofPolynomial (box := box) (height.derivative 1)
  let lx := BoxValue.ofPolynomial (box := box) (level.derivative 0)
  let ly := BoxValue.ofPolynomial (box := box) (level.derivative 1)
  let one := BoxValue.literal (box := box) 1
  let zero := BoxValue.literal (box := box) 0
  let vx := zero.sub ly
  let vy := lx
  let a := BoxValue.ofPolynomial (box := box) ((level.derivative 0).derivative 0)
  let b := BoxValue.ofPolynomial (box := box) ((level.derivative 0).derivative 1)
  let c := BoxValue.ofPolynomial (box := box) ((level.derivative 1).derivative 0)
  let d := BoxValue.ofPolynomial (box := box) ((level.derivative 1).derivative 1)
  let ax := zero.sub ((c.mul vx).add (d.mul vy))
  let ay := (a.mul vx).add (b.mul vy)
  let ha := BoxValue.ofPolynomial (box := box) ((height.derivative 0).derivative 0)
  let hb := BoxValue.ofPolynomial (box := box) ((height.derivative 0).derivative 1)
  let hc := BoxValue.ofPolynomial (box := box) ((height.derivative 1).derivative 0)
  let hd := BoxValue.ofPolynomial (box := box) ((height.derivative 1).derivative 1)
  let lift := ((ha.mul vx.square).add ((hb.add hc).mul (vx.mul vy))).add (hd.mul vy.square)
  let dot := (sx.mul vx).add (sy.mul vy)
  let rawDet := (one.add sx.square).add sy.square
  let det := rawDet.floor 1 (fun tag _ =>
    (gram_determinant_floor (polynomialSlope height ⟨tag.re, tag.im⟩)).trans_eq (gram_determinant _))
  have detPositive : 0 < det.val.lower :=
    (by decide +kernel : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let entry := piece.port false
  let slope := BoxValue.ofPolynomial (box := box) (level.coordinateDerivative (axisIndex entry.axis))
  let rawSpeed : BoxValue box (contactClockSpeed piece) :=
    ⟨orientedRange entry.rising slope.val, fun tag member =>
      orientedRange_contains entry.rising (slope.property tag member)⟩
  let floor := (piece.portDerivativeRange false).lower
  let speed := rawSpeed.floor floor (fun tag member =>
    (piece.port_derivative_inside false (insideLeaf tag member)).1)
  have speedPositive : 0 < speed.val.lower := (piece.port_regular false).trans_le (Basic.le_max_left _ _)

  let rawNorm := (vx.square.add vy.square).add dot.square
  let norm := rawNorm.floor (speed.val.lower ^ 2) (fun tag member => by
    have speedLower := (speed.property tag member).1
    have squareLower := Arithmetic.pow_le_pow_direct speedPositive.le speedLower 2
    have components := clockSpeed_sq_le piece tag
    have vxEq : (0 : Rational) - clipValue (level.derivative 1) tag =
        (levelVelocity level ⟨tag.re, tag.im⟩).x := by dsimp only [levelVelocity, polynomialSlope, clipValue]; ring1
    change speed.val.lower ^ 2 ≤
      (0 - clipValue (level.derivative 1) tag) ^ 2 + (clipValue (level.derivative 0) tag) ^ 2 +
        (clipValue (height.derivative 0) tag * (0 - clipValue (level.derivative 1) tag) +
          clipValue (height.derivative 1) tag * clipValue (level.derivative 0) tag) ^ 2
    rw [vxEq]
    exact (show speed.val.lower ^ 2 = speed.val.lower ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (squareLower.trans components) (Arithmetic.sq_nonneg_direct _)))
  have normPositive : 0 < norm.val.lower :=
    (Arithmetic.pow_pos_direct speedPositive 2).trans_le (Basic.le_max_left _ _)
  let cx := ax.add ((sx.divide det detPositive).mul lift)
  let cy := ay.add ((sy.divide det detPositive).mul lift)
  let covariant := ((vx.mul cy).sub (cx.mul vy)).divide norm normPositive
  let density : BoxValue box (fun tag => grid.density
      (1 + (clipValue (height.derivative 0) tag) ^ 2 + (clipValue (height.derivative 1) tag) ^ 2)) :=
    ⟨grid.determinantDensityRange det.val detPositive, fun tag member =>
      grid.determinantDensityRange_contains det.val detPositive (det.property tag member)⟩
  let normalized := ((density.mul covariant).divide speed speedPositive).divide
    (BoxValue.literal grid.fullTurnDenominator)
    ((by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator)
  refine normalized.reads fun tag => ?_
  unfold contactClockTurning levelClockTurning Connection.Geodesic.covariantTurningExpression
  dsimp only
  rw [polynomialCovariantAcceleration_eq, graphQuadrance_eq, polynomialMetric_formAt, gram_determinant]
  dsimp only [levelAcceleration, levelVelocity, polynomialSlope, polynomialHessian, positionDeterminant, clipValue]
  simp only [-eq_self, -iff_self, zero_sub, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The greater of the two original rational parameter widths. -/
@[expose] public def contactParameterWidth (box : Box) : Rational :=
  max (clipCoordinates box 0).width (clipCoordinates box 1).width

/-- The greater of the two original coordinate endpoint magnitudes. -/
private def parameterRadius (box : Box) : Rational :=
  max (clipCoordinates box 0).magnitude (clipCoordinates box 1).magnitude

/-- Box containment implies the two exact rational coordinate interval refinements. -/
private theorem coordinate_refines {inner outer : Box}
    (inside : ∀ tag, inner.Contains tag → outer.Contains tag) (axis : Fin 2) :
    (clipCoordinates inner axis).Refines (clipCoordinates outer axis) := by
  let start : Canonical := ⟨inner.xLower, inner.yLower⟩
  let finish : Canonical := ⟨inner.xUpper, inner.yUpper⟩
  have first := inside start ⟨le_rfl, inner.x_valid, le_rfl, inner.y_valid⟩
  have last := inside finish ⟨inner.x_valid, le_rfl, inner.y_valid, le_rfl⟩
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) axis
  · exact ⟨first.1, last.2.1⟩
  · exact ⟨first.2.2.1, last.2.2.2⟩

/-- Original coordinate refinements preserve the common original parameter radius. -/
private theorem coordinate_magnitude {inner outer : Box}
    (inside : ∀ tag, inner.Contains tag → outer.Contains tag) (axis : Fin 2) :
    (clipCoordinates inner axis).magnitude ≤ parameterRadius outer := by
  have refined := coordinate_refines inside axis
  have retained : (clipCoordinates inner axis).magnitude ≤ (clipCoordinates outer axis).magnitude :=
    Basic.max_le ((Arithmetic.neg_le_neg_direct refined.1).trans (Basic.le_max_left _ _))
      (refined.2.trans (Basic.le_max_right _ _))
  apply retained.trans
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) axis
  · exact Basic.le_max_left _ _
  · exact Basic.le_max_right _ _

/-- The enrolled interval widths lie below the maximum coordinate width. -/
private theorem coordinate_width (box : Box) (axis : Fin 2) :
    (clipCoordinates box axis).width ≤ contactParameterWidth box := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) axis
  · exact Basic.le_max_left _ _
  · exact Basic.le_max_right _ _

/-- Orienting one original interval retains the same width and magnitude. -/
private def budgetOrient {inputWidth : Rational} (input : Budget inputWidth) (rising : Bool) : Budget inputWidth :=
  ⟨orientedRange rising input.range, input.magnitude, input.slope, by
    cases rising
    · change max (-(-input.range.upper)) (-input.range.lower) ≤ _
      rw [neg_neg, Basic.max_comm]
      exact input.boundsMagnitude
    · exact input.boundsMagnitude, by
    cases rising
    · change -input.range.lower - (-input.range.upper) ≤ _
      exact (show -input.range.lower - (-input.range.upper) = input.range.width by
        dsimp only [Bounds.width]; ring1).trans_le input.boundsWidth
    · exact input.boundsWidth⟩

/-- Read the arithmetic of the actual geodesic range with coefficients from the original leaf.

The norm's local floor uses the same original speed endpoint as the
range reader. Its width coefficient uses the fixed positive pivot floor
of the original leaf. That fixed floor also pays the final clock division.
-/
private def contactTurningBudget (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (grid : Quadrature)
    (box : Box) (insideLeaf : ∀ tag, box.Contains tag → cell.sample.box.Contains tag) :
    Budget (contactParameterWidth box) := by
  let radius := parameterRadius cell.sample.box
  let ofPolynomial (polynomial : Sparse Rational 2) : Budget (contactParameterWidth box) :=
    ⟨polynomial.enclose (clipCoordinates box), polynomial.magnitudeCoefficient radius,
      polynomial.widthCoefficient radius,
      polynomial.enclose_magnitude_le _ (coordinate_magnitude insideLeaf) (coordinate_width box),
      polynomial.enclose_width_le _ (coordinate_magnitude insideLeaf) (coordinate_width box)⟩
  let sx := ofPolynomial (height.derivative 0)
  let sy := ofPolynomial (height.derivative 1)
  let lx := ofPolynomial (level.derivative 0)
  let ly := ofPolynomial (level.derivative 1)
  let one := Budget.literal (inputWidth := contactParameterWidth box) 1
  let zero := Budget.literal (inputWidth := contactParameterWidth box) 0
  let vx := zero.difference ly
  let vy := lx
  let a := ofPolynomial ((level.derivative 0).derivative 0)
  let b := ofPolynomial ((level.derivative 0).derivative 1)
  let c := ofPolynomial ((level.derivative 1).derivative 0)
  let d := ofPolynomial ((level.derivative 1).derivative 1)
  let ax := zero.difference ((c.product vx).sum (d.product vy))
  let ay := (a.product vx).sum (b.product vy)
  let ha := ofPolynomial ((height.derivative 0).derivative 0)
  let hb := ofPolynomial ((height.derivative 0).derivative 1)
  let hc := ofPolynomial ((height.derivative 1).derivative 0)
  let hd := ofPolynomial ((height.derivative 1).derivative 1)
  let lift := ((ha.product vx.square).sum ((hb.sum hc).product (vx.product vy))).sum (hd.product vy.square)
  let dot := (sx.product vx).sum (sy.product vy)
  let det := ((one.sum sx.square).sum sy.square).floor 1 1 le_rfl
  have detFloor : 1 ≤ det.range.lower := Basic.le_max_left _ _
  have unitPositive : (0 : Rational) < 1 := by decide +kernel
  let entry := piece.port false
  let derivative := ofPolynomial (level.coordinateDerivative (axisIndex entry.axis))
  let rawSpeed := budgetOrient derivative entry.rising
  let pivot := (piece.portDerivativeRange false).lower
  let speed := rawSpeed.floor pivot pivot le_rfl
  have pivotPositive : 0 < pivot := piece.port_regular false
  have speedFloor : pivot ≤ speed.range.lower := Basic.le_max_left _ _
  have speedCap : speed.range.lower ≤ speed.magnitude :=
    speed.range.valid.trans ((Basic.le_max_right _ _).trans speed.boundsMagnitude)
  have normSquareCap := Arithmetic.pow_le_pow_direct (pivotPositive.le.trans speedFloor) speedCap 2
  let norm := ((vx.square.sum vy.square).sum dot.square).floor
    (speed.range.lower ^ 2) (speed.magnitude ^ 2) normSquareCap
  have normFloor : pivot ^ 2 ≤ norm.range.lower :=
    (Arithmetic.pow_le_pow_direct pivotPositive.le speedFloor 2).trans (Basic.le_max_left _ _)
  let cx := ax.sum ((sx.divide det 1 unitPositive detFloor).product lift)
  let cy := ay.sum ((sy.divide det 1 unitPositive detFloor).product lift)
  let numerator := (vx.product cy).difference (cx.product vy)
  let covariant := numerator.divide norm (pivot ^ 2) (Arithmetic.pow_pos_direct pivotPositive 2) normFloor
  let density := det.density grid detFloor
  exact ((density.product covariant).divide speed pivot pivotPositive speedFloor).divide
    (Budget.literal grid.fullTurnDenominator) 4 (by decide +kernel) grid.four_le_fullTurnDenominator

/-- The uniform variation coefficient of the actual signed geodesic enclosure on an original contact leaf.

It is computed from the original polynomial derivatives, coordinate
radius and positive original derivative floor. Every subbox of that
same original leaf uses this same coefficient.
-/
public def contactTurningWidthCoefficient (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (grid : Quadrature) : Rational :=
  (contactTurningBudget height piece grid cell.sample.box (fun _ contained => contained)).slope

/-- The actual geodesic interval widths are paid by one original uniform rational coefficient. -/
public theorem contactTurningRange_width_le (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (grid : Quadrature)
    (box : Box) (insideLeaf : ∀ tag, box.Contains tag → cell.sample.box.Contains tag) :
    (contactTurningRange height piece grid box insideLeaf).val.width ≤
      contactTurningWidthCoefficient height piece grid * contactParameterWidth box := by
  let budget := contactTurningBudget height piece grid box insideLeaf
  have exactRange : budget.range = (contactTurningRange height piece grid box insideLeaf).val := rfl
  have uniform : budget.slope = contactTurningWidthCoefficient height piece grid := by
    dsimp only [budget, contactTurningWidthCoefficient, contactTurningBudget, Budget.divide, Budget.density,
      Budget.product, Budget.difference, Budget.sum, Budget.square, Budget.literal, Budget.floor, budgetOrient]
  rw [← exactRange, ← uniform]
  exact budget.boundsWidth

end Purelib.Geometry.Surfaces.Implicit.Graph
