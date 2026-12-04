module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Angular
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Angular.Source
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Admission of actual retained physical angular paths

The original reciprocal source program is adopted through its erased
constructor equation. Its true signed affine-width coefficient is the
negative turning form of the same retained physical prefix path and tangent.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

/-- The supplied original Cayley program admits the genuine negative turning differential of its retained physical path.

Actual interval width and frozen-coefficient cache equations are erased.
Whole-cell physical domains refer to the original path and map. The original
connection step and quotient differential derive the signed coefficient
identity; no source-output, period, integral or ODE equality is supplied.
-/
theorem angularSource_admits (reading : Path bank) (index : Index bank)
    (frozen width : Rational) (frozenOriginal : frozen = (reading.entry index).values.frozenCoefficient)
    (widthOriginal : width = (reading.entry index).interval.finish - (reading.entry index).interval.start)
    (retained : RationalPolynomial) (expressionOriginal : retained = Step.Angular.expression frozen width)
    (program : RefinementProgram)
    (programOriginal : program = Step.Angular.ofExpression frozen width retained expressionOriginal)
    (circleDifferential : (Circle.circle 1).Differential) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map ((reading.entry index).interval.start +
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter)) :
    program.Admits (fun parameter =>
      let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
      let time := (reading.entry index).interval.start + span * parameter
      let point := reading.point index time
      let tangent := reading.tangent index time
      (⟨-span * Turn.Differential.eta (⟨point.re, point.im⟩ : Pair Rational 1)
        ⟨tangent.re, tangent.im⟩, 0⟩ : Canonical)) := by
  have admitted := Step.Angular.admits program frozen width retained expressionOriginal programOriginal
  apply admitted.congr
  intro parameter lower upper
  dsimp only
  rewrite [widthOriginal]
  have actual := reading.turning index frozen frozenOriginal circleDifferential
    ((reading.entry index).interval.start +
      ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter)
    start finish chain startDomain (physicalDomain parameter lower upper) domains
  rewrite [actual]
  let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
  have half : (-frozen * ((reading.entry index).interval.start + span * parameter -
      (reading.entry index).interval.start) / 2) ^ 2 = (frozen * span * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change (⟨frozen * span / (1 + (frozen * span * parameter / 2) ^ 2), 0⟩ : Canonical) =
    ⟨-span * (-frozen / ((-frozen * ((reading.entry index).interval.start + span * parameter -
      (reading.entry index).interval.start) / 2) ^ 2 + 1)), 0⟩
  have denominator : (frozen * span * parameter / 2) ^ 2 + 1 =
      1 + (frozen * span * parameter / 2) ^ 2 := by ring1
  rewrite [half, denominator]
  apply Gaussian.Basic.ext
  · simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- The genuine unit-parameter angular source error is paid by the fourth power of the actual uniform mesh width.

Both coefficients use the same original physical time, signed interval
span, point and tangent. Original increasing interval bounds give the span
comparison. The actual covariant residual supplies the generator estimate;
its affine pullback contributes the second squared-width factor.
-/
theorem angular_pullback_error_le (reading : Path bank) (index : Index bank)
    (circleDifferential : (Circle.circle 1).Differential) (time width : Rational)
    (chain : Interval.Chain 0 1 (bank.entries.map Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ bank.entries, entry.interval.finish - entry.interval.start ≤ width)
    (widthLe : width ≤ 1)
    (timeLower : (reading.entry index).interval.start ≤ time)
    (timeUpper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
    let point := reading.point index time
    let tangent := reading.tangent index time
    Gaussian.Norm.Basic.normSq
      ((⟨span * Conformal.Square.curveAngular scale source time, 0⟩ : Canonical) -
        ⟨-span * Turn.Differential.eta (⟨point.re, point.im⟩ : Pair Rational 1) ⟨tangent.re, tangent.im⟩, 0⟩) ≤
      2 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 4 := by
  have member := List.getElem_mem index.isLt
  have retained := within (reading.entry index) member
  have spanNonnegative := Arithmetic.sub_nonneg_direct retained.2.1
  have spanLe := widths (reading.entry index) member
  have squared := Arithmetic.pow_le_pow_direct spanNonnegative spanLe 2
  have actual := reading.angular_error_le index circleDifferential time width chain within widths widthLe
    timeLower timeUpper expression original floor secantBound valueBound bounds connection
  have multiplied := Arithmetic.mul_le_mul_direct squared actual
    (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct width)
  apply (show _ = ((reading.entry index).interval.finish - (reading.entry index).interval.start) ^ 2 *
    (Conformal.Square.curveAngular scale source time +
      Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1)
        ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩) ^ 2 by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      dsimp only [Canonical.normSq]
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
      ring1).trans_le
  exact multiplied.trans_eq (by ring1)

section QuadraticSources

variable {determinant : Rational} {coefficient : Rational → Rational}
  {bankD : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)}

/-- The supplied original positive-D frozen programme admits the same genuine based coordinate angular form.

Both actual retained prefix products and formal quotient derivatives remain
operands. The original endpoint chain and positive scale domains derive
zero exclusion; the original signed-width factory and quadratic turning
law derive admission without a source-output, period or winding premise.
-/
theorem quadratic_angularSource_admits (positive : 0 < determinant) (reading : Path bankD) (index : Index bankD)
    (frozen width : Rational) (frozenOriginal : frozen = (reading.entry index).values.frozenCoefficient)
    (widthOriginal : width = (reading.entry index).interval.finish - (reading.entry index).interval.start)
    (retained : RationalPolynomial)
    (expressionOriginal : retained = Step.Angular.Quadratic.expression determinant frozen width)
    (program : RefinementProgram)
    (programOriginal : program = Step.Angular.Quadratic.ofExpression determinant positive
      frozen width retained expressionOriginal)
    (circleDifferential : (Circle.quadratic determinant).Differential) (start finish : Rational)
    (chain : Interval.Chain start finish (bankD.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bankD.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map ((reading.entry index).interval.start +
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter)) :
    program.Admits (fun parameter =>
      let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
      let time := (reading.entry index).interval.start + span * parameter
      let point := reading.point index time
      let tangent := reading.tangent index time
      (⟨-span * Turn.Differential.eta (⟨point.re, point.im⟩ : Pair Rational determinant)
        ⟨tangent.re, tangent.im⟩, 0⟩ : Canonical)) := by
  have admitted := Step.Angular.Quadratic.admits program determinant positive
    frozen width retained expressionOriginal programOriginal
  apply admitted.congr
  intro parameter lower upper
  dsimp only
  rewrite [widthOriginal]
  have actual := reading.quadratic_turning positive index frozen frozenOriginal circleDifferential
    ((reading.entry index).interval.start +
      ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter)
    start finish chain startDomain (physicalDomain parameter lower upper) domains
  rewrite [actual]
  let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
  have half : (-frozen * ((reading.entry index).interval.start + span * parameter -
      (reading.entry index).interval.start) / 2) ^ 2 = (frozen * span * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change (⟨frozen * span / (1 + determinant * (frozen * span * parameter / 2) ^ 2), 0⟩ : Canonical) =
    ⟨-span * (-frozen / (1 + determinant * (-frozen * ((reading.entry index).interval.start + span * parameter -
      (reading.entry index).interval.start) / 2) ^ 2)), 0⟩
  rewrite [half]
  apply Gaussian.Basic.ext
  · simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

end QuadraticSources

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The zero original position has zero angular coefficient for every actual tangent. -/
private theorem eta_zero {parameter : Rational} (tangent : Pair Rational parameter) :
    Turn.Differential.eta (0 : Pair Rational parameter) tangent = 0 := by
  dsimp only [Turn.Differential.eta]
  have numerator : (0 : Rational) * tangent.im - 0 * tangent.re = 0 := by ring1
  exact (congrArg (fun numerator : Rational => numerator / (0 : Pair Rational parameter).norm)
    numerator).trans (Fraction.Field.zero_div_direct _)

/-- A retained nonzero constant quadratic multiplier preserves every supplied angular coefficient. -/
private theorem eta_product {parameter : Rational} (positive : 0 < parameter)
    (factor position tangent : Pair Rational parameter) (nonzero : factor ≠ 0) :
    Turn.Differential.eta (position * factor) (tangent * factor) = Turn.Differential.eta position tangent := by
  by_cases positionZero : position = 0
  · have zero : position * factor = 0 := (congrArg (fun value => value * factor) positionZero).trans (zero_mul _)
    exact (congrArg (fun value => Turn.Differential.eta value (tangent * factor)) zero).trans
      ((eta_zero _).trans ((congrArg (fun value => Turn.Differential.eta value tangent) positionZero).trans
        (eta_zero _)).symm)
  · exact (congrArg₂ Turn.Differential.eta (mul_comm position factor) (mul_comm tangent factor)).trans
      (Turn.Differential.multiply positive factor position tangent nonzero positionZero)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {form : Gram Rational} {coefficient : Rational → Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Quadratic.multiply form.determinant)}
  {normalizerStart normalizerStop rotationStart rotationStop : Rational}

/-- The genuine physical quotient field has the same angular rate in its original constant Gram coordinates.

The supplied original Horizontal and Differential determine both actual
point and formal tangent. Their retained Gram action factors through one
nonzero constant first-axis turn of the original initial vector. The
actual radial normalizer remains inside the same physical field; no new
field, derivative, programme or desired coefficient equation is supplied.
-/
theorem gramPhysical_turning (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : Turning.Prepared (reading.entry index).values.normalizer.curve normalizerStart normalizerStop)
    (rotation : Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (data : target.curve.Differential) (time : Rational) (domain : Step.Domain scale map time) :
    Turn.Differential.eta
      (form.turn ⟨1, 0⟩ ⟨(target.curve.point time).re, (target.curve.point time).im⟩)
      (form.turn ⟨1, 0⟩ ⟨(data.tangent time).re, (data.tangent time).im⟩) =
        Turn.Differential.eta
          (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational form.determinant)
          ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩ := by
  have point := reading.gramPhysical_point form positive index normalizer rotation vector target time domain
  have tangent := reading.gramPhysical_tangent form positive index normalizer rotation vector target data time domain
  have pointCoordinates := (congrArg (fun value : Canonical => form.turn ⟨1, 0⟩ ⟨value.re, value.im⟩)
    point).trans (Step.Gram.vectorMatrix_coordinates form _ vector)
  have tangentCoordinates := (congrArg (fun value : Canonical => form.turn ⟨1, 0⟩ ⟨value.re, value.im⟩)
    tangent).trans (Step.Gram.vectorMatrix_coordinates form _ vector)
  have factorNonzero := form.turn_ne_zero positive (⟨1, 0⟩ : Point Rational) vector
    (by intro zero; have impossible := congrArg Point.x zero; exact (by decide : ¬ (1 : Rational) = 0) impossible)
    nonzero
  exact (congrArg₂ Turn.Differential.eta pointCoordinates tangentCoordinates).trans
    (eta_product positive.2 _ _ _ factorNonzero)

/-- The SAME positive-parameter source programme admits its actual signed physical Gram-coordinate angular rate.

Original expression and programme factory equations, actual interval
chain and scale domains derive the admission on the genuine supplied
physical field and Differential. Signed and zero widths retain their
original factors. The constant Gram coordinate rate is distinct from
intrinsic turning of a manifold tangent or any curvature interpretation.
-/
theorem quadratic_gramPhysicalSource_admits (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : Turning.Prepared (reading.entry index).values.normalizer.curve normalizerStart normalizerStop)
    (rotation : Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (data : target.curve.Differential)
    (frozen width : Rational) (frozenOriginal : frozen = (reading.entry index).values.frozenCoefficient)
    (widthOriginal : width = (reading.entry index).interval.finish - (reading.entry index).interval.start)
    (retained : RationalPolynomial)
    (expressionOriginal : retained = Step.Angular.Quadratic.expression form.determinant frozen width)
    (program : RefinementProgram)
    (programOriginal : program = Step.Angular.Quadratic.ofExpression form.determinant positive.2
      frozen width retained expressionOriginal)
    (circleDifferential : (Circle.quadratic form.determinant).Differential) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map ((reading.entry index).interval.start +
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter)) :
    program.Admits (fun parameter =>
      let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
      let time := (reading.entry index).interval.start + span * parameter
      (⟨-span * Turn.Differential.eta
        (form.turn ⟨1, 0⟩ ⟨(target.curve.point time).re, (target.curve.point time).im⟩)
        (form.turn ⟨1, 0⟩ ⟨(data.tangent time).re, (data.tangent time).im⟩), 0⟩ : Canonical)) := by
  have admitted := quadratic_angularSource_admits positive.2 reading index frozen width frozenOriginal widthOriginal
    retained expressionOriginal program programOriginal circleDifferential start finish chain startDomain domains
    physicalDomain
  apply admitted.congr
  intro parameter lower upper
  let time := (reading.entry index).interval.start +
    ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter
  exact congrArg (fun rate : Rational =>
    (⟨-((reading.entry index).interval.finish - (reading.entry index).interval.start) * rate, 0⟩ : Canonical))
      (gramPhysical_turning positive reading index normalizer rotation vector nonzero target data time
        (physicalDomain parameter lower upper)).symm

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
