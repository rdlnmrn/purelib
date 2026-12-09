module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Inputs
public import Purelib.Geometry.Plane.Metric.Connection.Transport
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Angular.Source
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Metric.Connection.Frame

import Purelib.Integration.Program.Gaussian.Admission.Sum
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Transport frame source estimates

Compare the original frame source programs and their observed samples.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Integration.Partition
open Purelib.Geometry.Rational.Plane
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius

section FrameSources

variable {Item : Type} (metric : Item → Field) (point : Item → Rational → Point Rational)
  (admitted : ∀ item time, (metric item).Admitted (point item time))
  (data : ∀ item time, Field.Differential (metric item) (point item time) (admitted item time))
  (connection : ∀ item time, Connection (data item time)) (parameter : Item → Rational)
  (change : ∀ item time, Pair.ParameterMap Rational (data item time).form.determinant (parameter item))
  (frames : ∀ item time, Gram.Frame (data item time).form (change item time) (⟨1, 0⟩ : Point Rational))
  (interval : Item → Interval) (path : Item → RationalCurve) (pathData : ∀ item, (path item).Differential)
  (field : Item → RationalCurve) (fieldData : ∀ item, (field item).Differential)

/-- Read the signed original connection coefficient at the actual retained source occurrence time. -/
@[expose] def frameConnectionCoefficient (item : Item) (unit : Rational) : Canonical :=
  let time := Affine.sourceParameter (interval item) unit
  let velocity := (pathData item).tangent time
  ⟨((interval item).finish - (interval item).start) *
    ((frames item time).map.matrix.d / (data item time).form.matrix.a *
      ((connection item time).along ⟨velocity.re, velocity.im⟩).c), 0⟩

/-- Read the actual negative framed-field angular coefficient using both original formal Differential caches.

The metric first jets vary the same original frame along the source
velocity. The independent physical field Differential supplies its own
first jet; signed and zero interval widths remain literal factors.
-/
@[expose] def frameTurningCoefficient (item : Item) (unit : Rational) : Canonical :=
  let time := Affine.sourceParameter (interval item) unit
  let velocity := (pathData item).tangent time
  let value := (field item).point time
  let derivative := (fieldData item).tangent time
  let position := Point.Vector.transform (frames item time).map.matrix ⟨value.re, value.im⟩
  let variation := Point.Vector.transform
    (Connection.Frame.variation (connection item time) (frames item time) ⟨velocity.re, velocity.im⟩)
    ⟨value.re, value.im⟩
  let tangent := Point.Vector.transform (frames item time).map.matrix ⟨derivative.re, derivative.im⟩
  ⟨-((interval item).finish - (interval item).start) *
    Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational (parameter item))
      ⟨variation.x + tangent.x, variation.y + tangent.y⟩, 0⟩

/-- Actual metric residuals pay the original finite source word in its supplied geometric observations.

Each occurrence retains its own original curves, Differential caches,
metric first jets, frame, parameter and positive field floor. The same
signed interval multiplies both genuine admitted coefficients. The full
covariant residual derives their Gaussian coefficient budget before the
existing finite-source sample theorem is applied; no coefficient bound,
source equality or final comparison is supplied as a premise.
-/
theorem frame_source_sample_le (items : List Item)
    (source target : Item → RefinementProgram)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits
      (frameConnectionCoefficient metric point admitted data connection parameter change frames interval path pathData
        item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits
      (frameTurningCoefficient metric point admitted data connection parameter change frames interval path pathData
        field fieldData item))
    (floor allowance : Item → Rational)
    (parameterPositive : ∀ item ∈ items, 0 < parameter item)
    (floorPositive : ∀ item ∈ items, 0 < floor item)
    (_sourcePoint : ∀ item ∈ items, ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 →
      let time := Affine.sourceParameter (interval item) unit
      point item time = (⟨((path item).point time).re, ((path item).point time).im⟩ : Point Rational))
    (_sourceDomain : ∀ item ∈ items, ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 →
      (path item).denominatorAt (Affine.sourceParameter (interval item) unit) ≠ 0)
    (fieldFloor : ∀ item ∈ items, ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 →
      let time := Affine.sourceParameter (interval item) unit
      floor item ≤ (data item time).form.quadrance
        ⟨((field item).point time).re, ((field item).point time).im⟩)
    (residualPaid : ∀ item ∈ items, ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 →
      let time := Affine.sourceParameter (interval item) unit
      let velocity := (pathData item).tangent time
      let value := (field item).point time
      let derivative := (fieldData item).tangent time
      ((interval item).finish - (interval item).start) ^ 2 * (data item time).form.quadrance
        ((connection item time).covariantDerivative ⟨velocity.re, velocity.im⟩
          ⟨value.re, value.im⟩ ⟨derivative.re, derivative.im⟩) ≤ allowance item)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (targetOriginal : targetGeometric = RefinementProgram.geometricSum (items.map target)) (stage : Nat) :
    Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map fun item =>
        4 * ((source item).errorScale + 2 * (target item).errorScale))) stage +
          8 * (items.length : Rational) * Squares.coordinateSum (items.map fun item =>
            allowance item / (parameter item * floor item)) := by
  have coefficients : ∀ item ∈ items, ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 →
      Norm.Basic.normSq
        (frameConnectionCoefficient metric point admitted data connection parameter change frames interval path pathData
            item unit - frameTurningCoefficient metric point admitted data connection parameter change frames interval
              path pathData field fieldData item unit) ≤ allowance item / (parameter item * floor item) := by
    intro item member unit lower upper
    let time := Affine.sourceParameter (interval item) unit
    let value : Point Rational := ⟨((field item).point time).re, ((field item).point time).im⟩
    have nonzero : value ≠ ⟨0, 0⟩ := by
      intro zero
      have actual := (floorPositive item member).trans_le (fieldFloor item member unit lower upper)
      change 0 < (data item time).form.quadrance value at actual
      rewrite [zero] at actual
      have scalar : (data item time).form.quadrance ⟨0, 0⟩ = 0 := by
        dsimp only [Gram.quadrance, Gram.pairing]
        ring1
      exact actual.ne' scalar
    exact Connection.Frame.turning_source_normSq_le (connection item time) (change item time) (frames item time)
      ⟨((pathData item).tangent time).re, ((pathData item).tangent time).im⟩ value
      ⟨((fieldData item).tangent time).re, ((fieldData item).tangent time).im⟩ nonzero
      ((interval item).finish - (interval item).start) (floor item) (allowance item)
      (parameterPositive item member) (floorPositive item member) (fieldFloor item member unit lower upper)
      (residualPaid item member unit lower upper)
  exact RefinementProgram.Admits.geometric_sample_le items source target
    (frameConnectionCoefficient metric point admitted data connection parameter change frames interval path pathData)
    (frameTurningCoefficient metric point admitted data connection parameter change frames interval path pathData
      field fieldData) sourceAdmitted targetAdmitted (fun item => allowance item / (parameter item * floor item))
      coefficients sourceGeometric targetGeometric sourceOriginal targetOriginal stage

end FrameSources
end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

end
