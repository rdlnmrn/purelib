module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Plane.Metric.Bounds
public import Purelib.Geometry.Plane.Metric.Direction
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Tactic.Ring

/-!
# Metric-turn images of original affine segments

The original Gram form and base act on the two original endpoint vectors.
Their actual affine image retains its own curve, supplied derivative and
Prepared caches. Genuine original-parameter coordinate identities construct
clearance and an independent scanner in the original Gram determinant.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Read the original metric turn's two actual coordinates as a Gaussian coordinate point. -/
@[expose] def metricPoint (form : Gram Rational) (base : Point Rational) (position : Canonical) : Canonical :=
  let original := form.turn base ⟨position.re, position.im⟩
  ⟨original.re, original.im⟩

/-- Construct the actual affine image segment from the two original endpoint turns in the same retained Gram form. -/
@[expose] def metricSegment (form : Gram Rational) (base : Point Rational) (start finish : Canonical) : RationalCurve :=
  segment (metricPoint form base start) (metricPoint form base finish)

/-- The image curve reads the original Gram turn of the same physical segment point. -/
theorem metricSegment_point (form : Gram Rational) (base : Point Rational) (start finish : Canonical)
    (time : Rational) :
    (metricSegment form base start finish).point time = metricPoint form base ((segment start finish).point time) := by
  dsimp only [metricSegment]
  rewrite [segment_point, segment_point]
  apply Basic.ext <;> dsimp only [metricPoint, Gram.turn, Gram.pairing, positionDeterminant] <;> ring1

/-- Supplied image and physical derivative banks read the genuine linear action on the same physical tangent. -/
theorem metricSegment_tangent (form : Gram Rational) (base : Point Rational) (start finish : Canonical)
    (original : RationalCurve.Differential (segment start finish))
    (image : RationalCurve.Differential (metricSegment form base start finish)) (time : Rational) :
    image.tangent time = metricPoint form base (original.tangent time) := by
  rewrite [segment_tangent start finish original]
  have actual := segment_tangent (metricPoint form base start) (metricPoint form base finish) (image.cast rfl) time
  have retained := RationalCurve.Differential.cast_tangent image rfl time
  rewrite [retained.symm.trans actual]
  apply Basic.ext <;> dsimp only [metricPoint, Gram.turn, Gram.pairing, positionDeterminant,
    Basic.sub_re, Basic.sub_im] <;> ring1

/-- The two actual endpoint turns retain the original physical determinant times the same base quadrance. -/
theorem metricPoint_determinant (form : Gram Rational) (base : Point Rational) (start finish : Canonical) :
    (metricPoint form base start).re * (metricPoint form base finish).im -
        (metricPoint form base start).im * (metricPoint form base finish).re =
      form.quadrance base * positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩ := by
  change (form.turn base ⟨start.re, start.im⟩).re * (form.turn base ⟨finish.re, finish.im⟩).im -
      (form.turn base ⟨start.re, start.im⟩).im * (form.turn base ⟨finish.re, finish.im⟩).re = _
  rewrite [Fraction.Field.mul_comm (form.turn base ⟨start.re, start.im⟩).im
    (form.turn base ⟨finish.re, finish.im⟩).re]
  exact form.turn_determinant base _ _

variable (form : Gram Rational) (positive : form.Positive) (base : Point Rational)
variable (baseNonzero : base ≠ ⟨0, 0⟩) (start finish : Canonical)
variable (prepared : RationalCurve.Turning.Prepared (metricSegment form base start finish) 0 1)

/-- The exact retained cleared edge reads the same actual metric turn at every original segment parameter. -/
theorem metricSegment_value (time : Rational) :
    Path.value prepared.edge form.determinant time =
      form.turn base ⟨((segment start finish).point time).re, ((segment start finish).point time).im⟩ := by
  have actual := prepared.value_eq form.determinant time
    (segment_defined (metricPoint form base start) (metricPoint form base finish) time)
  change Path.value prepared.edge form.determinant time =
    Pair.scale ((metricSegment form base start finish).denominatorAt time).normSq
      (prepared.position form.determinant time)
    at actual
  have denominator : (metricSegment form base start finish).denominatorAt time = 1 := segment_denominator _ _ _
  rewrite [denominator, show (1 : Canonical).normSq = 1 by decide] at actual
  change Path.value prepared.edge form.determinant time =
    Pair.scale 1 ⟨((metricSegment form base start finish).point time).re,
      ((metricSegment form base start finish).point time).im⟩ at actual
  rewrite [metricSegment_point] at actual
  exact actual.trans (by apply Pair.ext <;> dsimp only [Pair.scale, metricPoint] <;> ring1)

/-- Construct uniform clearance for the same actual metric-image edge from its genuine affine coordinate cofactors. -/
@[expose] def metricClearance
    (oriented : 0 < positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart
      ⟨0, 1, by decide⟩ :=
  let orientation := (metricPoint_determinant form base start finish).trans_gt
    (Fraction.Order.Arithmetic.mul_pos_direct
      (form.quadrance_pos positive base baseNonzero) oriented)
  Purelib.Polynomial.Dense.Gaussian.Path.Segment.affine_clearance prepared.edge
    (metricPoint form base start) (metricPoint form base finish)
    (segment_edge_real _ _ prepared) (segment_edge_imaginary _ _ prepared) orientation.ne' ⟨0, 1, by decide⟩

/-- Independently scan the actual retained image edge in its original Gram determinant parameter.

The scanner consumes genuine constant-cofactor clearance of that same
prepared edge. The physical endpoints, Gram base and all prepared caches
remain inputs; no target turn, cut count or Comparison is supplied.
-/
@[expose] def metricComparison
    (oriented : 0 < positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩) :
    Path.Winding.Comparison prepared.edge form.determinant :=
  let source := segment_edge_start _ _ prepared
  let target := segment_edge_stop _ _ prepared
  Path.Winding.Comparison.ofAffine prepared.edge positive.2
    (metricPoint form base start) (metricPoint form base finish)
    (segment_edge_real _ _ prepared) (segment_edge_imaginary _ _ prepared) source target
    ((metricPoint_determinant form base start finish).trans_gt
      (Fraction.Order.Arithmetic.mul_pos_direct
        (form.quadrance_pos positive base baseNonzero) oriented)).ne'

include baseNonzero

/-- The actual image scan is the positive turn of its retained endpoint rays, with no extra winding. -/
theorem metricComparison_turn
    (comparison : Path.Winding.Comparison prepared.edge form.determinant)
    (oriented : 0 < positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩) :
    comparison.traversal.turn = Lifted.positiveTurn positive.2
      (Direction.multiply positive.2 comparison.traversal.initial.direction.conjugate
        comparison.traversal.terminal.direction) :=
  Path.Winding.Comparison.turn_of_affine prepared.edge (metricPoint form base start) (metricPoint form base finish)
    (segment_edge_real _ _ prepared) (segment_edge_imaginary _ _ prepared)
    (segment_edge_start _ _ prepared) (segment_edge_stop _ _ prepared) comparison
    ((metricPoint_determinant form base start finish).trans_gt
      (Fraction.Order.Arithmetic.mul_pos_direct
        (form.quadrance_pos positive base baseNonzero) oriented))

/-- The original source endpoint normalization is the actual direction from the same retained metric base.

The supplied comparison's original normalization cache is consumed directly.
Its endpoint value is the genuine metric turn of the original physical
endpoint, with its own positive normalization length.
-/
theorem metric_initial_direction
    (comparison : Path.Winding.Comparison prepared.edge form.determinant)
    (nonzero : (⟨start.re, start.im⟩ : Point Rational) ≠ ⟨0, 0⟩) :
    comparison.traversal.initial.direction = form.direction positive base ⟨start.re, start.im⟩ baseNonzero nonzero := by
  let original := form.turn base ⟨start.re, start.im⟩
  have valid := form.turn_ne_zero positive base ⟨start.re, start.im⟩ baseNonzero nonzero
  apply comparison.traversal.initial.direction_eq_of_scale original.l1Norm (original.l1Norm_pos valid)
    (form.direction positive base ⟨start.re, start.im⟩ baseNonzero nonzero)
  have startEq : prepared.edge.start = 0 := segment_edge_start _ _ prepared
  rewrite [comparison.start_eq, startEq, metricSegment_value,
    (segment_endpoints start finish).1]
  exact Direction.ofPair_rescale original valid

/-- The original target endpoint normalization is the actual direction from the same retained metric base. -/
theorem metric_terminal_direction
    (comparison : Path.Winding.Comparison prepared.edge form.determinant)
    (nonzero : (⟨finish.re, finish.im⟩ : Point Rational) ≠ ⟨0, 0⟩) :
    comparison.traversal.terminal.direction =
      form.direction positive base ⟨finish.re, finish.im⟩ baseNonzero nonzero := by
  let original := form.turn base ⟨finish.re, finish.im⟩
  have valid := form.turn_ne_zero positive base ⟨finish.re, finish.im⟩ baseNonzero nonzero
  apply comparison.traversal.terminal.direction_eq_of_scale original.l1Norm (original.l1Norm_pos valid)
    (form.direction positive base ⟨finish.re, finish.im⟩ baseNonzero nonzero)
  have stopEq : prepared.edge.stop = 1 := segment_edge_stop _ _ prepared
  rewrite [comparison.stop_eq, stopEq, metricSegment_value,
    (segment_endpoints start finish).2]
  exact Direction.ofPair_rescale original valid

/-- The independent image scan realizes the genuine positive metric turn of the physical endpoint vectors. -/
theorem metric_turn
    (comparison : Path.Winding.Comparison prepared.edge form.determinant)
    (startNonzero : (⟨start.re, start.im⟩ : Point Rational) ≠ ⟨0, 0⟩)
    (finishNonzero : (⟨finish.re, finish.im⟩ : Point Rational) ≠ ⟨0, 0⟩)
    (oriented : 0 < positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩) :
    comparison.traversal.turn = Lifted.positiveTurn positive.2
      (form.direction positive ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩ startNonzero finishNonzero) := by
  rewrite [metricComparison_turn form positive base baseNonzero start finish prepared comparison oriented,
    metric_initial_direction form positive base baseNonzero start finish prepared comparison startNonzero,
    metric_terminal_direction form positive base baseNonzero start finish prepared comparison finishNonzero]
  have product := form.direction_compose positive base ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩
    baseNonzero startNonzero finishNonzero
  rewrite [← product, ← Direction.multiply_assoc, Direction.conjugate_multiply, Direction.one_multiply]
  rfl

include positive

/-- The actual image curve's supplied derivative reads the original physical turning form in its Gram parameter.

Both physical and image derivative owners remain supplied caches. The
identity follows the genuine segment tangent action and the original Gram
turn quotient, rather than differentiating a pointwise equality.
-/
theorem metric_eta (original : RationalCurve.Differential (segment start finish)) (time : Rational) :
    Differential.eta (prepared.position form.determinant time) (prepared.tangent form.determinant time) =
      form.turningForm ⟨((segment start finish).point time).re, ((segment start finish).point time).im⟩
        ⟨(original.tangent time).re, (original.tangent time).im⟩ := by
  change Differential.eta
    (⟨((metricSegment form base start finish).point time).re,
      ((metricSegment form base start finish).point time).im⟩ : Pair Rational form.determinant)
    ⟨(prepared.differential.tangent time).re, (prepared.differential.tangent time).im⟩ = _
  rewrite [metricSegment_point, metricSegment_tangent form base start finish original prepared.differential]
  exact (form.turningForm_eq_eta positive base _ _ baseNonzero).symm

omit baseNonzero

/-- The actual metric-image polynomial keeps the original Gram diamond's quantitative norm floor.

The normalization evidence concerns the same original physical segment
point. The supplied preparation's exact value relation transports the
original whole-diamond metric bound without a pointwise-to-uniform step.
-/
theorem metric_norm_lower (time : Rational)
    (normalized : Fraction.abs ((segment start finish).point time).re +
      Fraction.abs ((segment start finish).point time).im = 1) :
    form.quadrance base * form.quadranceLowerBound ≤ (Path.value prepared.edge form.determinant time).norm := by
  rewrite [metricSegment_value]
  exact form.turn_norm_lower_of_l1 positive base _ normalized

section SegmentBounds

open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

omit positive in
/-- The original physical segment point is the same endpoint affine combination at every actual parameter. -/
private theorem segment_affine (time : Rational) :
    (⟨((segment start finish).point time).re, ((segment start finish).point time).im⟩ : Point Rational) =
      affineCombination (1 - time) ⟨start.re, start.im⟩ time ⟨finish.re, finish.im⟩ := by
  rewrite [segment_point]
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

omit positive in
/-- Any supplied image preparation reads the original base quadrance times the same physical affine quadrance. -/
theorem metricSegment_norm {lower upper : Rational}
    (image : RationalCurve.Turning.Prepared (metricSegment form base start finish) lower upper) (time : Rational) :
    (image.position form.determinant time).norm =
      form.quadrance base * form.quadrance
        (affineCombination (1 - time) ⟨start.re, start.im⟩ time ⟨finish.re, finish.im⟩) := by
  change (⟨((metricSegment form base start finish).point time).re,
    ((metricSegment form base start finish).point time).im⟩ : Pair Rational form.determinant).norm = _
  rewrite [metricSegment_point]
  change (form.turn base ⟨((segment start finish).point time).re,
    ((segment start finish).point time).im⟩).norm = _
  rewrite [form.turn_norm, segment_affine]
  rfl

/-- Genuine original nonradial segment geometry gives uniform bounds for the same actual metric-image norm.

The floor uses the actual Gram determinant and direction quadrance. The
upper bound uses the two original endpoint quadrances. Both apply to the
same supplied Prepared and original segment parameter; no chosen pivot,
checker success or pointwise-to-uniform inference is an input.
-/
theorem metricSegment_norm_bounds {lower upper : Rational}
    (image : RationalCurve.Turning.Prepared (metricSegment form base start finish) lower upper)
    (area : positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩ ≠ 0)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    form.quadrance base * form.segmentLowerBound ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩ ≤
        (image.position form.determinant time).norm ∧
      (image.position form.determinant time).norm ≤
        form.quadrance base * (form.quadrance ⟨start.re, start.im⟩ + form.quadrance ⟨finish.re, finish.im⟩) := by
  rewrite [metricSegment_norm]
  constructor
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (form.quadrance_affine_lower positive _ _ area time) (form.quadrance_nonneg positive base)
  · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (form.quadrance_affine_upper positive _ _ time inside) (form.quadrance_nonneg positive base)

include baseNonzero

/-- The actual original nonzero base and nonradial endpoints give a strictly positive metric-image norm floor. -/
theorem metricSegment_norm_floor_pos
    (area : positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩ ≠ 0) :
    0 < form.quadrance base * form.segmentLowerBound ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩ :=
  Arithmetic.mul_pos_direct (form.quadrance_pos positive base baseNonzero)
    (form.segmentLowerBound_pos positive _ _ area)

/-- The actual bounded metric-image interval certifies its retained original rational turning expression.

The interval-range witness concerns the genuine original segment parameter.
The same Gram/base/endpoint floor and ceiling bound the supplied Prepared
norm on the whole normalized cell, including descending or zero-width
intervals whenever that original range witness admits them.
-/
theorem metricExpression_bounds {initial terminal : Rational}
    (image : RationalCurve.Turning.Prepared (metricSegment form base start finish) initial terminal)
    (area : positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩ ≠ 0)
    (expression : RationalPolynomial)
    (original : expression = turningExpression (metricPoint form base start) (metricPoint form base finish)
      form.determinant initial terminal)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      0 ≤ initial + (terminal - initial) * time ∧ initial + (terminal - initial) * time ≤ 1) :
    RefinementProgram.RationalBounds expression
      (form.quadrance base * form.segmentLowerBound ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩)
      (form.quadrance base * (form.quadrance ⟨start.re, start.im⟩ + form.quadrance ⟨finish.re, finish.im⟩))
      (((terminal - initial) * ((metricPoint form base start).re * (metricPoint form base finish).im -
        (metricPoint form base start).im * (metricPoint form base finish).re)) ^ 2) :=
  turningExpression_bounds (metricSegment form base start finish) _ _ rfl image form.determinant
    expression original _ _ (metricSegment_norm_floor_pos form positive base baseNonzero start finish area)
    (fun time first last => metricSegment_norm_bounds form positive base start finish image area _
      (inside time first last))

/-- A genuinely admitted original expression source admits the same actual metric-image turning coefficient.

The supplied original program and expression remain unchanged. Its actual
quotient/tangent coefficient identity follows from the uniform geometric
floor of that same prepared image; no source-output or scanner equation is
an input.
-/
theorem metricExpression_admitted {initial terminal : Rational}
    (image : RationalCurve.Turning.Prepared (metricSegment form base start finish) initial terminal)
    (area : positionDeterminant (⟨start.re, start.im⟩ : Point Rational) ⟨finish.re, finish.im⟩ ≠ 0)
    (expression : RationalPolynomial)
    (original : expression = turningExpression (metricPoint form base start) (metricPoint form base finish)
      form.determinant initial terminal)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      0 ≤ initial + (terminal - initial) * time ∧ initial + (terminal - initial) * time ≤ 1)
    (program : RefinementProgram) (admitted : program.Admits (fun time => expression.eval ⟨time, 0⟩)) :
    program.Admits (image.turningCoefficient form.determinant) := by
  apply admitted.congr
  intro time first last
  exact turningExpression_coefficient (metricSegment form base start finish) _ _ rfl image form.determinant
    expression original time
    ((metricSegment_norm_floor_pos form positive base baseNonzero start finish area).trans_le
      (metricSegment_norm_bounds form positive base start finish image area _ (inside time first last)).1).ne'

end SegmentBounds

section QuadraticProducts

omit positive

variable {parameter first last : Rational}

/-- An actual diagonal Gram turn from the conjugate base is multiplication by the original quadratic pair.

The supplied original Gram matrix certificate identifies its diagonal
coefficients without replacing that owner. Both Gaussian coordinate inputs
retain their exact original coordinates and the same quadratic parameter.
-/
theorem metricPoint_product (form : Gram Rational)
    (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Pair Rational parameter) (value : Canonical) :
    metricPoint form ⟨factor.re, -factor.im⟩ value =
      ⟨(factor * (⟨value.re, value.im⟩ : Pair Rational parameter)).re,
        (factor * (⟨value.re, value.im⟩ : Pair Rational parameter)).im⟩ := by
  apply Basic.ext <;> dsimp only [metricPoint, Gram.turn, Gram.pairing, positionDeterminant]
  · rewrite [diagonal]
    change 1 * factor.re * value.re + 0 * factor.re * value.im +
      0 * (-factor.im) * value.re + parameter * (-factor.im) * value.im = _
    rewrite [Pair.mul_re]
    ring1
  · rewrite [Pair.mul_im]
    ring1

/-- The same supplied diagonal Gram form's identity product leaves its original coordinate point unchanged.

The original matrix readback identifies the actual retained metric turn.
Its genuine quadratic-product coordinate identity reduces the unit factor
without selecting a replacement Gram form or point owner.
-/
theorem metricPoint_one (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (value : Canonical) :
    metricPoint form ⟨(Direction.one : Direction parameter).value.re,
      -(Direction.one : Direction parameter).value.im⟩ value = value := by
  have actual := metricPoint_product form diagonal (Direction.one : Direction parameter).value value
  exact actual.trans (by
    apply Basic.ext
    · change 1 * value.re - parameter * 0 * value.im = value.re
      ring1
    · change 1 * value.im + 0 * value.re = value.im
      ring1)

variable (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
  (factor : Pair Rational parameter) (start finish : Canonical)
  (original : RationalCurve.Turning.Prepared (segment start finish) first last)
  (image : RationalCurve.Turning.Prepared (metricSegment form ⟨factor.re, -factor.im⟩ start finish) first last)

include diagonal

/-- Supplied original preparations read the same genuine quadratic product at every actual source point. -/
theorem metric_position_product (time : Rational) :
    image.position parameter time = factor * original.position parameter time := by
  dsimp only [RationalCurve.Turning.Prepared.position]
  rewrite [metricSegment_point, metricPoint_product form diagonal]
  rfl

/-- Both supplied derivative caches retain the genuine quadratic product on the same actual source tangent. -/
theorem metric_tangent_product (time : Rational) :
    image.tangent parameter time = factor * original.tangent parameter time := by
  dsimp only [RationalCurve.Turning.Prepared.tangent]
  rewrite [metricSegment_tangent form ⟨factor.re, -factor.im⟩ start finish original.differential image.differential,
    metricPoint_product form diagonal]
  rfl

/-- The actual original diagonal-metric image has the same turning coefficient on the retained oriented interval.

Genuine original point and derivative readbacks derive the product action.
The same nonzero factor and original source point cancel through their
positive quadratic norms. Descending and zero-width intervals are retained;
no coefficient, source-output or scanner equality is a premise.
-/
theorem metric_product_coefficient (positive : 0 < parameter) (factorNonzero : factor ≠ 0) (time : Rational)
    (nonzero : original.position parameter (first + (last - first) * time) ≠ 0) :
    image.turningCoefficient parameter time = original.turningCoefficient parameter time := by
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [metric_position_product form diagonal factor start finish original image,
    metric_tangent_product form diagonal factor start finish original image,
    Differential.multiply positive factor _ _ factorNonzero nonzero]
  rfl

/-- Genuine source admission also admits the same retained program on its actual quadratic-product image.

The original program, source and image preparations remain unchanged. The
whole-cell original nonzero evidence and true product coefficient law
transport the admission; no program factory or desired output comparison
is supplied or constructed.
-/
theorem metric_product_admitted (positive : 0 < parameter) (factorNonzero : factor ≠ 0)
    (program : RefinementProgram) (admitted : program.Admits (original.turningCoefficient parameter))
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      original.position parameter (first + (last - first) * time) ≠ 0) :
    program.Admits (image.turningCoefficient parameter) :=
  admitted.congr (fun time lower upper =>
    (metric_product_coefficient form diagonal factor start finish original image positive factorNonzero time
      (nonzero time lower upper)).symm)

end QuadraticProducts

end Purelib.RationalFunctions.Curve.Canonical.Line
