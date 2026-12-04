module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Coverage
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Angular
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Actual angular differential of retained physical prefix paths

The same original prefix, physical step and quotient tangent determine each
interval reading. Constant prefix multiplication and the genuine radial
normalizer cancel from its actual turning differential; the original metric
law supplies all needed physical zero exclusions.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Geometry.Rational.Plane

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

/-- The same original physical point and tangent have the signed Cayley generator from their retained frozen scalar.

Original endpoint chains and positive metric domains establish all physical
zero exclusions. The frozen scalar is supplied once with its original
numerator-cache equation. Prefix and radial cancellation use the same actual
point, tangent and coefficient banks, without recomputing metric partials.
-/
theorem turning (reading : Path bank) (index : Index bank)
    (frozen : Rational) (original : frozen = (reading.entry index).values.frozenCoefficient)
    (circleDifferential : (Circle.circle 1).Differential) (time start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1)
      ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩ =
        -frozen / ((-frozen * (time - (reading.entry index).interval.start) / 2) ^ 2 + 1) := by
  let preceding := reading.physicalPrefix index.val index.isLt.le
  let position := (reading.entry index).values.curve.point time
  let tangent := (reading.entry index).values.differential.tangent time
  have actualNonzero : reading.point index time ≠ 0 := by
    intro zero
    have metric := reading.point_quadrance index start finish time chain startDomain domain domains
    rewrite [zero, Canonical.normSq_zero, Fraction.Field.mul_zero_direct] at metric
    exact Fraction.Field.mul_ne_zero_direct startDomain.2.2.ne' startDomain.2.2.ne'
      ((show _ * _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 by ring1).trans metric.symm)
  have precedingNonzero : (⟨preceding.re, preceding.im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    have gaussian : preceding = 0 := Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero)
    apply actualNonzero
    change preceding * position = 0
    rewrite [gaussian, Gaussian.Basic.zero_mul]
    rfl
  have positionNonzero : (⟨position.re, position.im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    have gaussian : position = 0 := Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero)
    apply actualNonzero
    change preceding * position = 0
    rewrite [gaussian, Gaussian.Basic.mul_zero]
    rfl
  have lift (value : Canonical) :
      (⟨preceding.re, preceding.im⟩ : Pair Rational 1) * ⟨value.re, value.im⟩ =
        (⟨(preceding * value).re, (preceding * value).im⟩ : Pair Rational 1) := by
    apply Pair.ext
    · simp only [Pair.mul_re, Gaussian.Basic.mul_re]
      ring1
    · rfl
  have invariant := Turn.Differential.multiply (parameter := 1) (by decide)
    (⟨preceding.re, preceding.im⟩ : Pair Rational 1) ⟨position.re, position.im⟩ ⟨tangent.re, tangent.im⟩
    precedingNonzero positionNonzero
  rewrite [lift position, lift tangent] at invariant
  have actual := (reading.entry index).values.turning circleDifferential path source time domain.1 domain.2.1
    domain.2.2.ne' (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2.ne'
  have coefficient : frozen = Conformal.Square.curveAngular scale source (reading.entry index).interval.start :=
    original.trans (reading.entry index).values.frozenCoefficient_eq
  exact invariant.trans (actual.trans (congrArg (fun held : Rational =>
    -held / ((-held * (time - (reading.entry index).interval.start) / 2) ^ 2 + 1)) coefficient.symm))

/-- The same actual physical angular discrepancy is exactly the genuine covariant residual in original metric units.

The physical point, quotient tangent, original connection and retained
prefix product all remain unchanged. Their actual norm and generator laws
cancel the initial step normalizer and restore the original starting metric.
This identity relates the source coefficient error to a measured connection
residual; it does not assign a transport or integral meaning.
-/
theorem angular_defect_quadrance (reading : Path bank) (index : Index bank)
    (frozen : Rational) (original : frozen = (reading.entry index).values.frozenCoefficient)
    (circleDifferential : (Circle.circle 1).Differential) (time start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    data.form.quadrance (reading.defect index time connection) =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
        (Conformal.Square.curveAngular scale source time +
          Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1)
            ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩) ^ 2 := by
  rewrite [reading.turning index frozen original circleDifferential time start finish chain startDomain domain domains,
    reading.defect_quadrance index time connection domain,
    (reading.entry index).values.defect_quadrance circleDifferential path source time connection
      domain.1 domain.2.1 domain.2.2.ne']
  have normalization := reading.physicalPrefix_quadrance index start finish chain startDomain domains
  have coefficient : frozen = Conformal.Square.curveAngular scale source (reading.entry index).interval.start :=
    original.trans (reading.entry index).values.frozenCoefficient_eq
  rewrite [← coefficient]
  have sign : -frozen / ((-frozen * (time - (reading.entry index).interval.start) / 2) ^ 2 + 1) =
      -(frozen / ((-frozen * (time - (reading.entry index).interval.start) / 2) ^ 2 + 1)) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [sign]
  calc
    _ = ((scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 *
      (reading.physicalPrefix index.val index.isLt.le).normSq) *
        (Conformal.Square.curveAngular scale source time -
          frozen / ((-frozen * (time - (reading.entry index).interval.start) / 2) ^ 2 + 1)) ^ 2 := by ring1
    _ = _ := by rewrite [normalization]; ring1

/-- The actual angular connection discrepancy has a uniform squared-width bound from the retained quotient certificates.

The same original metric defect supplies the bound. Its exact angular
identity and positive original starting scale cancel only the common metric
factor, retaining the original path, prefixes, connection and interval data.
-/
theorem angular_error_le (reading : Path bank) (index : Index bank)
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
    (Conformal.Square.curveAngular scale source time +
      Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1)
        ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩) ^ 2 ≤
      2 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 2 := by
  have endpoints : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish := by
    intro entry member
    have actual := within entry member
    exact ⟨bounds.2.2.2.1 _ actual.1 (actual.2.1.trans actual.2.2),
      bounds.2.2.2.1 _ (actual.1.trans actual.2.1) actual.2.2⟩
  have current := within (reading.entry index) (List.getElem_mem index.isLt)
  have domain := bounds.2.2.2.1 time (current.1.trans timeLower) (timeUpper.trans current.2.2)
  have startDomain := bounds.2.2.2.1 0 (by decide) (by decide)
  have measured := reading.defect_le index circleDifferential time width chain within widths widthLe timeLower timeUpper
    expression original floor secantBound valueBound bounds connection
  rewrite [reading.angular_defect_quadrance index (reading.entry index).values.frozenCoefficient rfl
    circleDifferential time 0 1 chain startDomain domain endpoints] at measured
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2) ?_
    (Arithmetic.pow_pos_direct startDomain.2.2 2)
  exact (show _ = _ by ring1).trans_le (measured.trans_eq (by ring1))

section QuadraticSources

variable {determinant : Rational} {coefficient : Rational → Rational}
  {bankD : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)}

/-- Original prefix normalization and unit D-norm derive the nonzero same retained prefix. -/
private theorem quadratic_prefix_nonzero (positive : 0 < determinant) (reading : Path bankD) (index : Index bankD)
    (start finish : Rational) (chain : Interval.Chain start finish (bankD.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bankD.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(reading.physicalPrefix index.val index.isLt.le).re,
      (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) ≠ 0 := by
  have actual := reading.quadratic_physicalPrefix_normalization positive index start finish chain startDomain domains
  have norm := congrArg Pair.norm actual
  rewrite [Pair.norm_scale, reading.quadratic_rotationPrefix_norm positive,
    Fraction.Field.mul_one_direct] at norm
  have ratio := Fraction.Order.Field.div_pos_direct startDomain.2.2
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2
  intro zero
  rewrite [zero] at norm
  simp only [Pair.norm, Pair.zero_re, Pair.zero_im, Fraction.Field.mul_zero_direct,
    Fraction.Field.zero_add] at norm
  have impossible := (Arithmetic.mul_pos_direct ratio ratio).trans_eq norm.symm
  exact impossible.2 impossible.1

/-- The same original step curve stays nonzero from its true scale ratio and supplied quadratic rotation.

Only a proof-indexed endpoint view selects the supplied step's value at the
actual time. Its original Values pointer is unchanged; neither a curve,
Differential, source nor scanner is constructed by this readback.
-/
private theorem quadratic_position_nonzero (positive : 0 < determinant) (reading : Path bankD)
    (index : Index bankD) (time : Rational) (domain : Step.Domain scale map time)
    (initialDomain : Step.Domain scale map (reading.entry index).interval.start) :
    (⟨((reading.entry index).values.curve.point time).re,
      ((reading.entry index).values.curve.point time).im⟩ : Pair Rational determinant) ≠ 0 := by
  let selected : Entry scale path source coefficient (Step.Gram.rotation determinant) :=
    Entry.ofValues scale path source ⟨(reading.entry index).interval.start, time⟩ (reading.entry index).values
  have original := selected.quadratic_physical_eq positive domain
  change (reading.entry index).values.curve.point time =
    (⟨scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) /
      scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
        (reading.entry index).values.rotation.point time at original
  let ratio := scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  have point : (⟨((reading.entry index).values.curve.point time).re,
      ((reading.entry index).values.curve.point time).im⟩ : Pair Rational determinant) =
      Pair.scale ratio ⟨((reading.entry index).values.rotation.point time).re,
        ((reading.entry index).values.rotation.point time).im⟩ := by
    rewrite [original]
    apply Pair.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.scale] <;> ring1
  have rotationNorm := selected.quadratic_rotation_norm positive
  change (⟨((reading.entry index).values.rotation.point time).re,
    ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational determinant).norm = 1 at rotationNorm
  have norm := congrArg Pair.norm point
  rewrite [Pair.norm_scale, rotationNorm, Fraction.Field.mul_one_direct] at norm
  have ratioPositive : 0 < ratio := Fraction.Order.Field.div_pos_direct initialDomain.2.2 domain.2.2
  intro zero
  rewrite [zero] at norm
  simp only [Pair.norm, Pair.zero_re, Pair.zero_im, Fraction.Field.mul_zero_direct,
    Fraction.Field.zero_add] at norm
  have impossible := (Arithmetic.mul_pos_direct ratioPositive ratioPositive).trans_eq norm.symm
  exact impossible.2 impossible.1

/-- Genuine same-parameter prefix multiplication preserves the actual retained frozen source generator.

The original endpoint chain and positive scale domains derive both zero
exclusions. Pair-D multiplication, the actual normalizer and both original
formal quotient Differential banks derive the coefficient. No source,
winding, endpoint-angle, period or physical output balance is assumed.
-/
theorem quadratic_turning (positive : 0 < determinant) (reading : Path bankD) (index : Index bankD)
    (frozen : Rational) (original : frozen = (reading.entry index).values.frozenCoefficient)
    (circleDifferential : (Circle.quadratic determinant).Differential) (time start finish : Rational)
    (chain : Interval.Chain start finish (bankD.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bankD.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational determinant)
      ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩ =
        -frozen / (1 + determinant * (-frozen * (time - (reading.entry index).interval.start) / 2) ^ 2) := by
  let preceding := reading.physicalPrefix index.val index.isLt.le
  let position := (reading.entry index).values.curve.point time
  let tangent := (reading.entry index).values.differential.tangent time
  have precedingNonzero := quadratic_prefix_nonzero positive reading index start finish chain startDomain domains
  have positionNonzero := quadratic_position_nonzero positive reading index time domain
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1
  have invariant := Turn.Differential.multiply positive
    (⟨preceding.re, preceding.im⟩ : Pair Rational determinant) ⟨position.re, position.im⟩ ⟨tangent.re, tangent.im⟩
    precedingNonzero positionNonzero
  rewrite [← Quadratic.multiply_pair determinant preceding position,
    ← Quadratic.multiply_pair determinant preceding tangent] at invariant
  have actual := Step.Gram.normalized_turning positive circleDifferential path source
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
    (reading.entry index).values.normalizer (reading.entry index).values.normalizerDifferential
    (reading.entry index).values.rotation_eq (reading.entry index).values.rotationDifferential
    (reading.entry index).values.curve_eq (reading.entry index).values.differential time domain.1 domain.2.1
    domain.2.2.ne' (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2.ne'
  have held : frozen = coefficient (reading.entry index).interval.start :=
    original.trans (reading.entry index).values.quadratic_frozenCoefficient_eq
  exact invariant.trans (actual.trans (congrArg (fun value : Rational =>
    -value / (1 + determinant * (-value * (time - (reading.entry index).interval.start) / 2) ^ 2)) held.symm))

end QuadraticSources

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
