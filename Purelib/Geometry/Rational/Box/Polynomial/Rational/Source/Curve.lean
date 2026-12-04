module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Interval.ConvexCombination

/-!
# Physical meaning and reversal of original box-side sources

The four existing signed box coefficients read the same original affine
endpoint curves and supplied derivative caches. Actual reversed endpoints
therefore derive cancellation of independently admitted source outputs.
-/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational.Box.Gaussian

/-- Select the original bottom, right, top or left coefficient in its signed boundary order. -/
def sideCoefficient (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) : Canonical :=
  if side.val = 0 then bottomCoefficient box (forms.get 0) time
  else if side.val = 1 then rightCoefficient box (forms.get 1) time
  else if side.val = 2 then topCoefficient box (forms.get 0) time
  else leftCoefficient box (forms.get 1) time

/-- The four original source admissions certify every bounded signed side occurrence. -/
theorem sideCoefficient_admits (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1))) (side : Fin 4) :
    (programs.get side).Admits (sideCoefficient box forms side) := by
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · exact bottom
  · exact right
  · exact top
  · exact left

/-- The signed original side coefficient is the same form evaluated on its actual endpoint segment.

The original curve and supplied differential remain retained inputs. The
curve equation identifies its two original corners; the point and tangent
laws of the original segment derive the physical coefficient reading.
-/
theorem sideCoefficient_eq (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (curve : RationalCurve) (differential : curve.Differential)
    (original : curve = Line.segment (Corners.sideStart box side) (Corners.sideFinish box side))
    (time : Rational) :
    sideCoefficient box forms side time = RationalForm.coefficient forms curve differential time := by
  cases original
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · have point : (Line.segment (Corners.sideStart box 0) (Corners.sideFinish box 0)).point time =
        ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩ := by
      rewrite [Line.segment_point]
      apply Basic.ext
      · rfl
      · change box.yLower + time * (box.yLower - box.yLower) = box.yLower
        ring1
    have tangent : differential.tangent time = ⟨box.xUpper - box.xLower, 0⟩ := by
      rewrite [Line.segment_tangent]
      apply Basic.ext
      · rfl
      · change box.yLower - box.yLower = 0
        ring1
    exact (RationalForm.coefficient_axis forms _ differential time _ 0 _ point tangent).symm
  · have point : (Line.segment (Corners.sideStart box 1) (Corners.sideFinish box 1)).point time =
        ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩ := by
      rewrite [Line.segment_point]
      apply Basic.ext
      · change box.xUpper + time * (box.xUpper - box.xUpper) = box.xUpper
        ring1
      · rfl
    have tangent : differential.tangent time = ⟨0, box.yUpper - box.yLower⟩ := by
      rewrite [Line.segment_tangent]
      apply Basic.ext
      · change box.xUpper - box.xUpper = 0
        ring1
      · rfl
    exact (RationalForm.coefficient_axis forms _ differential time _ 1 _ point tangent).symm
  · have point : (Line.segment (Corners.sideStart box 2) (Corners.sideFinish box 2)).point time =
        ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩ := by
      rewrite [Line.segment_point]
      apply Basic.ext
      · rfl
      · change box.yUpper + time * (box.yUpper - box.yUpper) = box.yUpper
        ring1
    have tangent : differential.tangent time = ⟨box.xLower - box.xUpper, 0⟩ := by
      rewrite [Line.segment_tangent]
      apply Basic.ext
      · rfl
      · change box.yUpper - box.yUpper = 0
        ring1
    exact (RationalForm.coefficient_axis forms _ differential time _ 0 _ point tangent).symm
  · have point : (Line.segment (Corners.sideStart box 3) (Corners.sideFinish box 3)).point time =
        ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩ := by
      rewrite [Line.segment_point]
      apply Basic.ext
      · change box.xLower + time * (box.xLower - box.xLower) = box.xLower
        ring1
      · rfl
    have tangent : differential.tangent time = ⟨0, box.yLower - box.yUpper⟩ := by
      rewrite [Line.segment_tangent]
      apply Basic.ext
      · change box.xLower - box.xLower = 0
        ring1
      · rfl
    exact (RationalForm.coefficient_axis forms _ differential time _ 1 _ point tangent).symm

/-- Genuine reversed corner endpoints reverse the same original physical side coefficient.

Both original curves and derivative caches are supplied independently. Their
segment equations and actual endpoint meetings derive point reversal and
velocity negation; no coefficient or source comparison is assumed.
-/
theorem sideCoefficient_reverse (forms : VectorData (RationalFunction 2) 2)
    (firstBox secondBox : Box) (firstSide secondSide : Fin 4)
    (firstCurve secondCurve : RationalCurve)
    (firstDifferential : firstCurve.Differential) (secondDifferential : secondCurve.Differential)
    (firstOriginal : firstCurve = Line.segment (Corners.sideStart firstBox firstSide)
      (Corners.sideFinish firstBox firstSide))
    (secondOriginal : secondCurve = Line.segment (Corners.sideStart secondBox secondSide)
      (Corners.sideFinish secondBox secondSide))
    (start : Corners.sideStart secondBox secondSide = Corners.sideFinish firstBox firstSide)
    (finish : Corners.sideFinish secondBox secondSide = Corners.sideStart firstBox firstSide)
    (time : Rational) :
    sideCoefficient secondBox forms secondSide time = -sideCoefficient firstBox forms firstSide (1 - time) := by
  rewrite [sideCoefficient_eq secondBox forms secondSide secondCurve secondDifferential secondOriginal,
    sideCoefficient_eq firstBox forms firstSide firstCurve firstDifferential firstOriginal]
  apply RationalForm.coefficient_reverse
  · rewrite [firstOriginal, secondOriginal, start, finish]
    exact Line.segment_reverse _ _ time
  · cases firstOriginal
    cases secondOriginal
    rewrite [Line.segment_tangent, Line.segment_tangent, start, finish]
    apply Basic.ext <;>
      simp only [Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Actual opposite physical sides cancel the supplied independently admitted output observations.

The original programs, heads, curve and derivative banks remain inputs.
Finite polynomial FTC derives the comparison from the same form and real
reversed endpoints, without rebuilding either original output.
-/
def opposite_side_output_zero (forms : VectorData (RationalFunction 2) 2)
    (firstBox secondBox : Box) (firstSide secondSide : Fin 4)
    (firstCurve secondCurve : RationalCurve)
    (firstDifferential : firstCurve.Differential) (secondDifferential : secondCurve.Differential)
    (firstOriginal : firstCurve = Line.segment (Corners.sideStart firstBox firstSide)
      (Corners.sideFinish firstBox firstSide))
    (secondOriginal : secondCurve = Line.segment (Corners.sideStart secondBox secondSide)
      (Corners.sideFinish secondBox secondSide))
    (start : Corners.sideStart secondBox secondSide = Corners.sideFinish firstBox firstSide)
    (finish : Corners.sideFinish secondBox secondSide = Corners.sideStart firstBox firstSide)
    (firstProgram secondProgram : RefinementProgram)
    (firstAdmitted : firstProgram.Admits (sideCoefficient firstBox forms firstSide))
    (secondAdmitted : secondProgram.Admits (sideCoefficient secondBox forms secondSide))
    (firstOutput secondOutput : CoherentNamed)
    (firstOutputOriginal : firstOutput = firstProgram.output)
    (secondOutputOriginal : secondOutput = secondProgram.output) :
    Equivalence.NamedEquivalent (CoherentNamed.add firstOutput secondOutput).name
      (CoherentNamed.Coherence.exact 0).name :=
  firstAdmitted.reverse_output_zero_ofOutputs secondAdmitted
    (fun time _lower _upper => sideCoefficient_reverse forms firstBox secondBox firstSide secondSide
      firstCurve secondCurve firstDifferential secondDifferential firstOriginal secondOriginal start finish time)
    firstOutput secondOutput firstOutputOriginal secondOutputOriginal

/-- The original private selector body gives its complete four-branch readback. -/
private theorem sideCoefficient_original_proof (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) :
    sideCoefficient box forms side time =
      if side.val = 0 then bottomCoefficient box (forms.get 0) time
      else if side.val = 1 then rightCoefficient box (forms.get 1) time
      else if side.val = 2 then topCoefficient box (forms.get 0) time
      else leftCoefficient box (forms.get 1) time := rfl

/-- The original side selector retains its four signed coefficient branches. -/
theorem sideCoefficient_original (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) :
    sideCoefficient box forms side time =
      if side.val = 0 then bottomCoefficient box (forms.get 0) time
      else if side.val = 1 then rightCoefficient box (forms.get 1) time
      else if side.val = 2 then topCoefficient box (forms.get 0) time
      else leftCoefficient box (forms.get 1) time :=
  sideCoefficient_original_proof box forms side time

/-- Each signed box coefficient is the original form on its actual affine side position and displacement.

The same corner owners determine both the point and velocity. Zero-width
sides and every signed orientation remain literal; no curve, derivative,
source programme or observation is constructed by this geometric reading.
-/
theorem sideCoefficient_value (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) :
    sideCoefficient box forms side time =
      (let start := Corners.sideStart box side
       let direction := Corners.sideFinish box side - start
       let point := Affine.line start direction time
       (⟨RationalForm.value forms ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩, 0⟩ : Canonical)) := by
  rewrite [sideCoefficient_original]
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · have point : Affine.line (Corners.sideStart box 0)
        (Corners.sideFinish box 0 - Corners.sideStart box 0) time =
        ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩ := by
      apply Basic.ext
      · change box.xLower + (time * (box.xUpper - box.xLower) - 0 * _) = _
        ring1
      · change box.yLower + (time * (box.yLower - box.yLower) + 0 * _) = _
        ring1
    have direction : Corners.sideFinish box 0 - Corners.sideStart box 0 =
        (⟨box.xUpper - box.xLower, 0⟩ : Canonical) := by
      apply Basic.ext
      · rfl
      · change box.yLower - box.yLower = 0
        ring1
    dsimp only
    rewrite [point, direction]
    apply Basic.ext
    · change (box.xUpper - box.xLower) *
        (forms.get 0).eval (Point.environment ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩) =
        (box.xUpper - box.xLower) *
          (forms.get 0).eval (Point.environment ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩) + 0 *
          (forms.get 1).eval (Point.environment ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩)
      ring1
    · rfl
  · have point : Affine.line (Corners.sideStart box 1)
        (Corners.sideFinish box 1 - Corners.sideStart box 1) time =
        ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩ := by
      apply Basic.ext
      · change box.xUpper + (time * (box.xUpper - box.xUpper) - 0 * _) = _
        ring1
      · change box.yLower + (time * (box.yUpper - box.yLower) + 0 * _) = _
        ring1
    have direction : Corners.sideFinish box 1 - Corners.sideStart box 1 =
        (⟨0, box.yUpper - box.yLower⟩ : Canonical) := by
      apply Basic.ext
      · change box.xUpper - box.xUpper = 0
        ring1
      · rfl
    dsimp only
    rewrite [point, direction]
    apply Basic.ext
    · change (box.yUpper - box.yLower) *
        (forms.get 1).eval (Point.environment ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩) =
        0 *
          (forms.get 0).eval (Point.environment
            ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩) + (box.yUpper - box.yLower) *
          (forms.get 1).eval (Point.environment ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩)
      ring1
    · rfl
  · have point : Affine.line (Corners.sideStart box 2)
        (Corners.sideFinish box 2 - Corners.sideStart box 2) time =
        ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩ := by
      apply Basic.ext
      · change box.xUpper + (time * (box.xLower - box.xUpper) - 0 * _) = _
        ring1
      · change box.yUpper + (time * (box.yUpper - box.yUpper) + 0 * _) = _
        ring1
    have direction : Corners.sideFinish box 2 - Corners.sideStart box 2 =
        (⟨box.xLower - box.xUpper, 0⟩ : Canonical) := by
      apply Basic.ext
      · rfl
      · change box.yUpper - box.yUpper = 0
        ring1
    dsimp only
    rewrite [point, direction]
    apply Basic.ext
    · change (box.xLower - box.xUpper) *
        (forms.get 0).eval (Point.environment ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩) =
        (box.xLower - box.xUpper) *
          (forms.get 0).eval (Point.environment ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩) + 0 *
          (forms.get 1).eval (Point.environment ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩)
      ring1
    · rfl
  · have point : Affine.line (Corners.sideStart box 3)
        (Corners.sideFinish box 3 - Corners.sideStart box 3) time =
        ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩ := by
      apply Basic.ext
      · change box.xLower + (time * (box.xLower - box.xLower) - 0 * _) = _
        ring1
      · change box.yUpper + (time * (box.yLower - box.yUpper) + 0 * _) = _
        ring1
    have direction : Corners.sideFinish box 3 - Corners.sideStart box 3 =
        (⟨0, box.yLower - box.yUpper⟩ : Canonical) := by
      apply Basic.ext
      · change box.xLower - box.xLower = 0
        ring1
      · rfl
    dsimp only
    rewrite [point, direction]
    apply Basic.ext
    · change (box.yLower - box.yUpper) *
        (forms.get 1).eval (Point.environment ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩) =
        0 *
          (forms.get 0).eval (Point.environment
            ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩) + (box.yLower - box.yUpper) *
          (forms.get 1).eval (Point.environment ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩)
      ring1
    · rfl

/-- The same retained physical curve coefficient is the signed source of its actual mapped box side.

Both original form banks and the chart's retained Jacobian are supplied.
True image-point and Jacobian-velocity readings identify the actual curve,
while the original corner equations retain the side parameter and signed
displacement. No inverse chart, nonzero Jacobian or source equality is assumed.
-/
theorem sideCoefficient_pullback (box : Box) (side : Fin 4) {map : RationalMap}
    (expressions : RationalMap.Expressions map)
    (forms composed pulled : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm map forms composed)
    (pulledOriginal : pulled = RationalMap.pullbackForm expressions composed)
    (curve : RationalCurve) (differential : curve.Differential) (time : Rational)
    (point velocity : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (sourcePoint : (⟨point.x, point.y⟩ : Canonical) = Affine.line (Corners.sideStart box side)
      (Corners.sideFinish box side - Corners.sideStart box side) time)
    (sourceVelocity : (⟨velocity.x, velocity.y⟩ : Canonical) =
      Corners.sideFinish box side - Corners.sideStart box side)
    (position : curve.point time = (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical))
    (tangent : differential.tangent time =
      (⟨(Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).x,
        (Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).y⟩ : Canonical)) :
    RationalForm.coefficient forms curve differential time = sideCoefficient box pulled side time := by
  let actualPoint := Affine.line (Corners.sideStart box side)
    (Corners.sideFinish box side - Corners.sideStart box side) time
  let actualVelocity := Corners.sideFinish box side - Corners.sideStart box side
  have pointOriginal : point = ⟨actualPoint.re, actualPoint.im⟩ :=
    Point.ext (congrArg Canonical.re sourcePoint) (congrArg Canonical.im sourcePoint)
  have velocityOriginal : velocity = ⟨actualVelocity.re, actualVelocity.im⟩ :=
    Point.ext (congrArg Canonical.re sourceVelocity) (congrArg Canonical.im sourceVelocity)
  have physical := RationalMap.pullbackForm_curveCoefficient expressions composedOriginal differential time
    point velocity mapDefined formDefined position tangent
  rewrite [pulledOriginal, sideCoefficient_value]
  change _ = (⟨RationalForm.value (RationalMap.pullbackForm expressions composed)
    ⟨actualPoint.re, actualPoint.im⟩ ⟨actualVelocity.re, actualVelocity.im⟩, 0⟩ : Canonical)
  rewrite [← pointOriginal, ← velocityOriginal]
  exact physical

/-- A genuinely collapsed mapped velocity gives the original signed side coefficient zero.

The original map may be noninvertible on the side. Its actual Jacobian
action, original domains and true corner parameter/displacement equations
derive zero without identifying different curves or source observations.
-/
theorem sideCoefficient_zero_of_pullback (box : Box) (side : Fin 4) {map : RationalMap}
    (expressions : RationalMap.Expressions map)
    (forms composed pulled : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm map forms composed)
    (pulledOriginal : pulled = RationalMap.pullbackForm expressions composed)
    (time : Rational) (point velocity : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (sourcePoint : (⟨point.x, point.y⟩ : Canonical) = Affine.line (Corners.sideStart box side)
      (Corners.sideFinish box side - Corners.sideStart box side) time)
    (sourceVelocity : (⟨velocity.x, velocity.y⟩ : Canonical) =
      Corners.sideFinish box side - Corners.sideStart box side)
    (collapsed : Point.Vector.transform
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity = ⟨0, 0⟩) :
    sideCoefficient box pulled side time = 0 := by
  let actualPoint := Affine.line (Corners.sideStart box side)
    (Corners.sideFinish box side - Corners.sideStart box side) time
  let actualVelocity := Corners.sideFinish box side - Corners.sideStart box side
  have pointOriginal : point = ⟨actualPoint.re, actualPoint.im⟩ :=
    Point.ext (congrArg Canonical.re sourcePoint) (congrArg Canonical.im sourcePoint)
  have velocityOriginal : velocity = ⟨actualVelocity.re, actualVelocity.im⟩ :=
    Point.ext (congrArg Canonical.re sourceVelocity) (congrArg Canonical.im sourceVelocity)
  rewrite [pulledOriginal, sideCoefficient_value]
  change (⟨RationalForm.value (RationalMap.pullbackForm expressions composed)
    ⟨actualPoint.re, actualPoint.im⟩ ⟨actualVelocity.re, actualVelocity.im⟩, 0⟩ : Canonical) = 0
  rewrite [← pointOriginal, ← velocityOriginal,
    RationalMap.pullbackForm_value expressions composedOriginal point velocity mapDefined formDefined, collapsed]
  apply Basic.ext
  · change 0 * _ + 0 * _ = 0
    ring1
  · rfl

namespace PolynomialBoundary.Family

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- A signed side displacement transports the actual scalar form error by its square. -/
private theorem span_difference_sq_le (first last span error spanBound : Rational)
    (paid : (first - last) ^ 2 ≤ error) (spanPaid : span ^ 2 ≤ spanBound) :
    Norm.Basic.normSq ((⟨span * first, 0⟩ : Canonical) - ⟨span * last, 0⟩) ≤ spanBound * error := by
  have original : Norm.Basic.normSq
      ((⟨span * first, 0⟩ : Canonical) - ⟨span * last, 0⟩) = span ^ 2 * (first - last) ^ 2 := by
    change (span * first - span * last) ^ 2 + (0 - 0) ^ 2 = _
    ring1
  exact original.trans_le (Arithmetic.mul_le_mul_direct spanPaid paid
    (Arithmetic.sq_nonneg_direct _) ((Arithmetic.sq_nonneg_direct _).trans spanPaid))

/-- Whole-box form errors pay every actual forward, descending or stationary side coefficient.

The original coordinate inequalities derive coverage of the entire unit
parameter interval. The two supplied length bounds apply to their true
signed displacements; neither orientation nor a zero side is discarded.
-/
theorem sideCoefficient_difference_sq_le (box : Box)
    (first last : VectorData (RationalFunction 2) 2) (error spanBound : Rational)
    (uniform : ∀ direction : Fin 2, ∀ point : Canonical, box.Contains point →
      ((first.get direction).eval (fun index => if index.val = 0 then point.re else point.im) -
        (last.get direction).eval (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ error)
    (horizontal : (box.xUpper - box.xLower) ^ 2 ≤ spanBound)
    (vertical : (box.yUpper - box.yLower) ^ 2 ≤ spanBound)
    (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq (sideCoefficient box first side time - sideCoefficient box last side time) ≤
      spanBound * error := by
  have horizontalPoint := Box.coordinate_between ⟨Basic.le_refl box.xLower, box.x_valid⟩
    ⟨box.x_valid, Basic.le_refl box.xUpper⟩ ⟨lower, upper⟩
  have verticalPoint := Box.coordinate_between ⟨Basic.le_refl box.yLower, box.y_valid⟩
    ⟨box.y_valid, Basic.le_refl box.yUpper⟩ ⟨lower, upper⟩
  have horizontalReverse := Box.coordinate_between ⟨box.x_valid, Basic.le_refl box.xUpper⟩
    ⟨Basic.le_refl box.xLower, box.x_valid⟩ ⟨lower, upper⟩
  have verticalReverse := Box.coordinate_between ⟨box.y_valid, Basic.le_refl box.yUpper⟩
    ⟨Basic.le_refl box.yLower, box.y_valid⟩ ⟨lower, upper⟩
  have positions : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases positions side with rfl | rfl | rfl | rfl
  · exact span_difference_sq_le _ _ (box.xUpper - box.xLower) error spanBound
      (uniform 0 ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩
        ⟨horizontalPoint.1, horizontalPoint.2, Basic.le_refl _, box.y_valid⟩) horizontal
  · exact span_difference_sq_le _ _ (box.yUpper - box.yLower) error spanBound
      (uniform 1 ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩
        ⟨box.x_valid, Basic.le_refl _, verticalPoint.1, verticalPoint.2⟩) vertical
  · exact span_difference_sq_le _ _ (box.xLower - box.xUpper) error spanBound
      (uniform 0 ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩
        ⟨horizontalReverse.1, horizontalReverse.2, box.y_valid, Basic.le_refl _⟩)
      ((show (box.xLower - box.xUpper) ^ 2 = (box.xUpper - box.xLower) ^ 2 by ring1).trans_le horizontal)
  · exact span_difference_sq_le _ _ (box.yLower - box.yUpper) error spanBound
      (uniform 1 ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩
        ⟨Basic.le_refl _, box.x_valid, verticalReverse.1, verticalReverse.2⟩)
      ((show (box.yLower - box.yUpper) ^ 2 = (box.yUpper - box.yLower) ^ 2 by ring1).trans_le vertical)

variable (box : Box) (firstForms lastForms : VectorData (RationalFunction 2) 2)
    (firstPrograms lastPrograms : VectorData RefinementProgram 4)
    (firstCoefficients lastCoefficients : Fin 4 → Rational → Canonical)
    (firstCoefficientsOriginal : ∀ side time, 0 ≤ time → time ≤ 1 →
      firstCoefficients side time = sideCoefficient box firstForms side time)
    (lastCoefficientsOriginal : ∀ side time, 0 ≤ time → time ≤ 1 →
      lastCoefficients side time = sideCoefficient box lastForms side time)
    (firstAdmitted : ∀ side, (firstPrograms.get side).Admits (firstCoefficients side))
    (lastAdmitted : ∀ side, (lastPrograms.get side).Admits (lastCoefficients side))
    (firstHeads lastHeads : VectorData CoherentNamed 4)
    (firstHeadsOriginal : ∀ side, firstHeads.get side = (firstPrograms.get side).output)
    (lastHeadsOriginal : ∀ side, lastHeads.get side = (lastPrograms.get side).output)
    (firstGeometries lastGeometries : VectorData GeometricApproximation 4)
    (firstGeometriesOriginal : ∀ side, firstGeometries.get side = (firstPrograms.get side).geometric)
    (lastGeometriesOriginal : ∀ side, lastGeometries.get side = (lastPrograms.get side).geometric)
    (firstViews lastViews : VectorData GeometricApproximation 4)
    (firstViewsOriginal : ∀ side, firstViews.get side = GeometricApproximation.ofNamed (firstHeads.get side).name)
    (lastViewsOriginal : ∀ side, lastViews.get side = GeometricApproximation.ofNamed (lastHeads.get side).name)
    (word : List (Fin 4)) (firstOutput lastOutput : CoherentNamed)
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstOutputOriginal : firstOutput = Sum.sumList (word.map firstHeads.get))
    (lastOutputOriginal : lastOutput = Sum.sumList (word.map lastHeads.get))
    (firstGeometricOriginal : firstGeometric = Sum.geometricList (word.map firstViews.get))
    (lastGeometricOriginal : lastGeometric = Sum.geometricList (word.map lastViews.get))
    (error spanBound : Rational)
    (uniform : ∀ direction : Fin 2, ∀ point : Canonical, box.Contains point →
      ((firstForms.get direction).eval (fun index => if index.val = 0 then point.re else point.im) -
        (lastForms.get direction).eval (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ error)
    (horizontal : (box.xUpper - box.xLower) ^ 2 ≤ spanBound)
    (vertical : (box.yUpper - box.yLower) ^ 2 ≤ spanBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : spanBound * error ≤ Sum.occurrenceTarget epsilon word / 512)
    (leftStart rightStart : Nat)

/-- Derive a finite requested comparison of saved signed source words from genuine whole-box form bounds.

Actual side geometry transports the coefficient residual with the squared
physical displacement. The original admissions and supplied programme
geometries independently pay their sampling stages, while the retained
canonical views and ordered whole folds pay finite Cauchy aggregation.
Both output owners and requested starts remain unchanged. No per-head
comparison, output equality or completed physical-root identity is input.
-/
def compare_forms_ofObservations :
    Equivalence.Comparison (Name.Sampling.approximation firstOutput.name)
      (Name.Sampling.approximation lastOutput.name) leftStart rightStart epsilon := by
  have localPositive := Sum.occurrenceTarget_positive epsilon positive word
  let compared (side : Fin 4) : Equivalence.Comparison
      (Name.Sampling.approximation (firstHeads.get side).name)
      (Name.Sampling.approximation (lastHeads.get side).name) 0 0 (Sum.occurrenceTarget epsilon word) :=
    RefinementProgram.Admits.output_comparison_ofObservations
      (firstAdmitted side) (lastAdmitted side) (firstHeads.get side) (lastHeads.get side)
      (firstHeadsOriginal side) (lastHeadsOriginal side)
      (firstGeometries.get side) (lastGeometries.get side)
      (firstGeometriesOriginal side) (lastGeometriesOriginal side)
      (spanBound * error) (Sum.occurrenceTarget epsilon word) localPositive paid
      (fun time lower upper => by
        rewrite [firstCoefficientsOriginal side time lower upper, lastCoefficientsOriginal side time lower upper]
        exact sideCoefficient_difference_sq_le box firstForms lastForms error spanBound
          uniform horizontal vertical side time lower upper) 0 0
  exact Sum.comparison_geometric_ofObservations firstHeads.get lastHeads.get firstViews.get lastViews.get
    firstViewsOriginal lastViewsOriginal word firstOutput lastOutput firstGeometric lastGeometric
    firstOutputOriginal firstGeometricOriginal lastGeometricOriginal lastOutputOriginal
    epsilon positive compared leftStart rightStart

/-- The comparison retains the complete original supplied-observation branch on every input. -/
theorem compare_forms_ofObservations_original :
    compare_forms_ofObservations box firstForms lastForms firstPrograms lastPrograms
      firstCoefficients lastCoefficients firstCoefficientsOriginal lastCoefficientsOriginal
      firstAdmitted lastAdmitted
      firstHeads lastHeads firstHeadsOriginal lastHeadsOriginal firstGeometries lastGeometries
      firstGeometriesOriginal lastGeometriesOriginal firstViews lastViews firstViewsOriginal lastViewsOriginal
      word firstOutput lastOutput firstGeometric lastGeometric firstOutputOriginal lastOutputOriginal
      firstGeometricOriginal lastGeometricOriginal error spanBound uniform horizontal vertical
      epsilon positive paid leftStart rightStart =
    (let localPositive := Sum.occurrenceTarget_positive epsilon positive word
     let compared (side : Fin 4) := RefinementProgram.Admits.output_comparison_ofObservations
       (firstAdmitted side) (lastAdmitted side) (firstHeads.get side) (lastHeads.get side)
       (firstHeadsOriginal side) (lastHeadsOriginal side)
       (firstGeometries.get side) (lastGeometries.get side)
       (firstGeometriesOriginal side) (lastGeometriesOriginal side)
       (spanBound * error) (Sum.occurrenceTarget epsilon word) localPositive paid
       (fun time lower upper => by
        rewrite [firstCoefficientsOriginal side time lower upper, lastCoefficientsOriginal side time lower upper]
        exact sideCoefficient_difference_sq_le box firstForms lastForms error spanBound
          uniform horizontal vertical side time lower upper) 0 0
     Sum.comparison_geometric_ofObservations firstHeads.get lastHeads.get firstViews.get lastViews.get
       firstViewsOriginal lastViewsOriginal word firstOutput lastOutput firstGeometric lastGeometric
       firstOutputOriginal firstGeometricOriginal lastGeometricOriginal lastOutputOriginal
       epsilon positive compared leftStart rightStart) := by
  rfl

end PolynomialBoundary.Family

namespace PolynomialBoundary

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- The actual scalar endpoints of a signed boundary side, including descending and stationary sides. -/
@[expose] def sideInterval (box : Box) (side : Fin 4) : Interval :=
  if side.val = 0 then ⟨box.xLower, box.xUpper⟩
  else if side.val = 1 then ⟨box.yLower, box.yUpper⟩
  else if side.val = 2 then ⟨box.xUpper, box.xLower⟩
  else ⟨box.yUpper, box.yLower⟩

/-- Restrict the original selected form coefficient to the actual supporting line of a box side.

This operation describes the original restriction factory. Source constructors
below take its retained result and an erased construction equation, so no
restriction is recomputed while adopting its source caches.
-/
@[expose] def sideRestriction (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) : RationalPolynomial :=
  if side.val = 0 then (forms.get 0).horizontal box.yLower
  else if side.val = 1 then (forms.get 1).vertical box.xUpper
  else if side.val = 2 then (forms.get 0).horizontal box.yUpper
  else (forms.get 1).vertical box.xLower

/-- Squared denominator floors bound the actual normalized signed affine pullback.

The original numerator, denominator, normalization, parameter and pulled
expression are retained inputs. The true signed span enters the numerator
payment squared; neither an orientation nor a nonzero span is required.
-/
theorem sideSource_bounds (restriction normalized parameter pulled : RationalPolynomial)
    (interval : Interval) (lower upper numeratorBound : Rational)
    (normalizedOriginal : normalized = restriction.squareDenominator)
    (parameterOriginal : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulledOriginal : pulled = normalized.pullback parameter)
    (positive : 0 < lower) (numeratorNonnegative : 0 ≤ numeratorBound)
    (bounds : ∀ time, 0 ≤ time → time ≤ 1 →
      lower ≤ (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.denominator) ^ 2 ∧
      (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.denominator) ^ 2 ≤ upper ∧
      (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.numerator) ^ 2 ≤ numeratorBound) :
    RefinementProgram.RationalBounds pulled lower upper
      ((interval.finish - interval.start) ^ 2 * (numeratorBound * upper)) := by
  have upperNonnegative : 0 ≤ upper :=
    (Arithmetic.sq_nonneg_direct _).trans (bounds 0 (by decide) (by decide)).2.1
  refine ⟨positive, Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.mul_nonneg_direct numeratorNonnegative upperNonnegative), ?_⟩
  intro time first last
  have actual := bounds time first last
  rewrite [pulledOriginal, parameterOriginal,
    RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval,
    normalizedOriginal, (RationalPolynomial.squareDenominator_tables restriction).1,
    (RationalPolynomial.squareDenominator_tables restriction).2,
    Evaluation.scalarEval_mul, Evaluation.scalarEval_mul]
  have denominator :
      Evaluation.scalarEval (interval.start + (interval.finish - interval.start) * time) restriction.denominator *
        Evaluation.scalarEval (interval.start + (interval.finish - interval.start) * time) restriction.denominator =
      (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.denominator) ^ 2 := by
    dsimp only [Affine.sourceParameter]
    ring1
  rewrite [denominator]
  refine ⟨actual.1, actual.2.1, ?_⟩
  calc
    _ = (interval.finish - interval.start) ^ 2 *
        ((Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.numerator) ^ 2 *
          (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.denominator) ^ 2) := by
      dsimp only [Affine.sourceParameter]
      ring1
    _ ≤ (interval.finish - interval.start) ^ 2 *
        (numeratorBound * (Evaluation.scalarEval (Affine.sourceParameter interval time) restriction.denominator) ^ 2) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct actual.2.2 (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _)
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct actual.2.1 numeratorNonnegative)
      (Arithmetic.sq_nonneg_direct _)

/-- The original restricted quotient reads the actual signed box-side coefficient on its exact domain. -/
theorem sideRestriction_value (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (restriction : RationalPolynomial)
    (original : restriction = sideRestriction box forms side) (time : Rational)
    (defined : restriction.Defined ⟨Affine.sourceParameter (sideInterval box side) time, 0⟩) :
    (⟨(sideInterval box side).finish - (sideInterval box side).start, 0⟩ : Canonical) *
      restriction.eval ⟨Affine.sourceParameter (sideInterval box side) time, 0⟩ =
        sideCoefficient box forms side time := by
  cases original
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · change ((forms.get 0).horizontal box.yLower).Defined
      ⟨box.xLower + (box.xUpper - box.xLower) * time, 0⟩ at defined
    change (⟨box.xUpper - box.xLower, 0⟩ : Canonical) *
      ((forms.get 0).horizontal box.yLower).eval
        ⟨box.xLower + (box.xUpper - box.xLower) * time, 0⟩ =
      bottomCoefficient box (forms.get 0) time
    have actual := (forms.get 0).horizontal_eval box.yLower
      (box.xLower + (box.xUpper - box.xLower) * time)
      (((forms.get 0).horizontal_defined _ _).mp defined)
    rewrite [actual]
    change (⟨box.xUpper - box.xLower, 0⟩ : Canonical) * ⟨_, 0⟩ = bottomCoefficient box (forms.get 0) time
    have coordinate : box.xLower + (box.xUpper - box.xLower) * time =
        box.xLower + time * (box.xUpper - box.xLower) := by ring1
    rewrite [coordinate]
    apply Data.Gaussian.Basic.ext <;> dsimp only [bottomCoefficient]
    · change _ * _ - 0 * 0 = _
      ring1
    · change _ * 0 + 0 * _ = 0
      ring1
  · change ((forms.get 1).vertical box.xUpper).Defined
      ⟨box.yLower + (box.yUpper - box.yLower) * time, 0⟩ at defined
    change (⟨box.yUpper - box.yLower, 0⟩ : Canonical) *
      ((forms.get 1).vertical box.xUpper).eval
        ⟨box.yLower + (box.yUpper - box.yLower) * time, 0⟩ =
      rightCoefficient box (forms.get 1) time
    have actual := (forms.get 1).vertical_eval box.xUpper
      (box.yLower + (box.yUpper - box.yLower) * time)
      (((forms.get 1).vertical_defined _ _).mp defined)
    rewrite [actual]
    change (⟨box.yUpper - box.yLower, 0⟩ : Canonical) * ⟨_, 0⟩ = rightCoefficient box (forms.get 1) time
    have coordinate : box.yLower + (box.yUpper - box.yLower) * time =
        box.yLower + time * (box.yUpper - box.yLower) := by ring1
    rewrite [coordinate]
    apply Data.Gaussian.Basic.ext <;> dsimp only [rightCoefficient]
    · change _ * _ - 0 * 0 = _
      ring1
    · change _ * 0 + 0 * _ = 0
      ring1
  · change ((forms.get 0).horizontal box.yUpper).Defined
      ⟨box.xUpper + (box.xLower - box.xUpper) * time, 0⟩ at defined
    change (⟨box.xLower - box.xUpper, 0⟩ : Canonical) *
      ((forms.get 0).horizontal box.yUpper).eval
        ⟨box.xUpper + (box.xLower - box.xUpper) * time, 0⟩ =
      topCoefficient box (forms.get 0) time
    have actual := (forms.get 0).horizontal_eval box.yUpper
      (box.xUpper + (box.xLower - box.xUpper) * time)
      (((forms.get 0).horizontal_defined _ _).mp defined)
    rewrite [actual]
    change (⟨box.xLower - box.xUpper, 0⟩ : Canonical) * ⟨_, 0⟩ = topCoefficient box (forms.get 0) time
    have coordinate : box.xUpper + (box.xLower - box.xUpper) * time =
        box.xUpper + time * (box.xLower - box.xUpper) := by ring1
    rewrite [coordinate]
    apply Data.Gaussian.Basic.ext <;> dsimp only [topCoefficient]
    · change _ * _ - 0 * 0 = _
      ring1
    · change _ * 0 + 0 * _ = 0
      ring1
  · change ((forms.get 1).vertical box.xLower).Defined
      ⟨box.yUpper + (box.yLower - box.yUpper) * time, 0⟩ at defined
    change (⟨box.yLower - box.yUpper, 0⟩ : Canonical) *
      ((forms.get 1).vertical box.xLower).eval
        ⟨box.yUpper + (box.yLower - box.yUpper) * time, 0⟩ =
      leftCoefficient box (forms.get 1) time
    have actual := (forms.get 1).vertical_eval box.xLower
      (box.yUpper + (box.yLower - box.yUpper) * time)
      (((forms.get 1).vertical_defined _ _).mp defined)
    rewrite [actual]
    change (⟨box.yLower - box.yUpper, 0⟩ : Canonical) * ⟨_, 0⟩ = leftCoefficient box (forms.get 1) time
    have coordinate : box.yUpper + (box.yLower - box.yUpper) * time =
        box.yUpper + time * (box.yLower - box.yUpper) := by ring1
    rewrite [coordinate]
    apply Data.Gaussian.Basic.ext <;> dsimp only [leftCoefficient]
    · change _ * _ - 0 * 0 = _
      ring1
    · change _ * 0 + 0 * _ = 0
      ring1

section SideSource

variable (box : Box) (forms : VectorData (RationalFunction 2) 2) (side : Fin 4)
  (restriction normalized parameter pulled : RationalPolynomial)
  (restrictionOriginal : restriction = sideRestriction box forms side)
  (normalizedOriginal : normalized = restriction.squareDenominator)
  (parameterOriginal : parameter = RationalPolynomial.affine (sideInterval box side).start
    ((sideInterval box side).finish - (sideInterval box side).start))
  (pulledOriginal : pulled = normalized.pullback parameter)
  (lower upper numeratorBound : Rational) (positive : 0 < lower) (numeratorNonnegative : 0 ≤ numeratorBound)
  (bounds : ∀ time, 0 ≤ time → time ≤ 1 →
    lower ≤ (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time) restriction.denominator) ^ 2 ∧
    (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time) restriction.denominator) ^ 2 ≤ upper ∧
    (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time) restriction.numerator) ^ 2 ≤
      numeratorBound)
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
  (scaledNumerator residual : Basic.CoefficientPolynomial)
  (scaledOriginal : scaledNumerator = Basic.scale reciprocal pulled.numerator)
  (residualOriginal : residual = Reciprocal.residual pulled.denominator reciprocal)
  (block : Nat) (blockOriginal : block = Contraction.block lower upper)

/-- Construct one original signed-side source from its retained restriction and reciprocal caches.

The actual normalization, affine parameter, pulled expression, scaled numerator,
residual and contraction block are supplied once. Quantitative squared bounds
derive the original source programme's certificates; no output or observation
is requested, and neither a Stokes balance nor a coverage premise is consumed.
-/
def sideSource : AffineSource normalized (sideInterval box side) lower upper
    (((sideInterval box side).finish - (sideInterval box side).start) ^ 2 * (numeratorBound * upper)) :=
  AffineSource.ofCaches normalized (sideInterval box side) lower upper _ parameter parameterOriginal
    pulled pulledOriginal
    (sideSource_bounds restriction normalized parameter pulled (sideInterval box side) lower upper numeratorBound
      normalizedOriginal parameterOriginal pulledOriginal positive numeratorNonnegative bounds)
    reciprocal reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal

/-- The source retains its supplied parameter and pulled expression and the original cache-adopting programme. -/
theorem sideSource_original :
    let source := sideSource box side restriction normalized parameter pulled
      normalizedOriginal parameterOriginal pulledOriginal
      lower upper numeratorBound positive numeratorNonnegative bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
    source.parameter = parameter ∧ source.expression = pulled ∧
      source.program = RefinementProgram.ofRationalCaches pulled lower upper
        (((sideInterval box side).finish - (sideInterval box side).start) ^ 2 * (numeratorBound * upper))
        reciprocal
        (sideSource_bounds restriction normalized parameter pulled (sideInterval box side) lower upper numeratorBound
          normalizedOriginal parameterOriginal pulledOriginal positive numeratorNonnegative bounds)
        reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal := by
  exact AffineSource.ofCaches_original normalized (sideInterval box side) lower upper _
    parameter parameterOriginal pulled pulledOriginal
    (sideSource_bounds restriction normalized parameter pulled (sideInterval box side) lower upper numeratorBound
      normalizedOriginal parameterOriginal pulledOriginal positive numeratorNonnegative bounds)
    reciprocal reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal

include restrictionOriginal

/-- Actual squared floors and the retained restriction derive admission to the original signed box coefficient. -/
theorem sideSource_admits :
    (sideSource box side restriction normalized parameter pulled
      normalizedOriginal parameterOriginal pulledOriginal
      lower upper numeratorBound positive numeratorNonnegative bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal).program.Admits
      (sideCoefficient box forms side) := by
  have domain (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
      restriction.Defined ⟨Affine.sourceParameter (sideInterval box side) time, 0⟩ := by
    apply restriction.defined_scalar
    intro zero
    have actual := (bounds time first last).1
    rewrite [zero] at actual
    change lower ≤ 0 at actual
    exact positive.2 actual
  have admitted := (sideSource box side restriction normalized parameter pulled
      normalizedOriginal parameterOriginal pulledOriginal
      lower upper numeratorBound positive numeratorNonnegative bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal).admits (fun time first last => by
      rewrite [normalizedOriginal]
      exact (restriction.squareDenominator_defined_iff _).mpr (domain time first last))
  apply admitted.congr
  intro time first last
  rewrite [normalizedOriginal, restriction.squareDenominator_eval _ (domain time first last)]
  exact sideRestriction_value box forms side restriction restrictionOriginal time (domain time first last)

end SideSource

section SideSources

open Purelib.Data.Vector (DependentVector)

variable (box : Box) (restriction normalized parameter pulled : Fin 4 → RationalPolynomial)
  (normalizedOriginal : ∀ side, normalized side = (restriction side).squareDenominator)
  (parameterOriginal : ∀ side, parameter side = RationalPolynomial.affine (sideInterval box side).start
    ((sideInterval box side).finish - (sideInterval box side).start))
  (pulledOriginal : ∀ side, pulled side = (normalized side).pullback (parameter side))
  (lower upper numeratorBound : Fin 4 → Rational)
  (positive : ∀ side, 0 < lower side) (numeratorNonnegative : ∀ side, 0 ≤ numeratorBound side)
  (bounds : ∀ side time, 0 ≤ time → time ≤ 1 →
    lower side ≤ (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time)
      (restriction side).denominator) ^ 2 ∧
    (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time)
      (restriction side).denominator) ^ 2 ≤ upper side ∧
    (Evaluation.scalarEval (Affine.sourceParameter (sideInterval box side) time)
      (restriction side).numerator) ^ 2 ≤ numeratorBound side)
  (reciprocal : Fin 4 → Rational) (reciprocalOriginal : ∀ side, reciprocal side = (upper side)⁻¹)
  (scaledNumerator residual : Fin 4 → Basic.CoefficientPolynomial)
  (scaledOriginal : ∀ side, scaledNumerator side = Basic.scale (reciprocal side) (pulled side).numerator)
  (residualOriginal : ∀ side, residual side = Reciprocal.residual (pulled side).denominator (reciprocal side))
  (block : Fin 4 → Nat)
  (blockOriginal : ∀ side, block side = Contraction.block (lower side) (upper side))

/-- Store the four original signed-side sources once from their supplied finite coefficient and reciprocal caches.

Each entry is the original affine source tuple. Reciprocal and block inputs
may share retained values across sides, while the actual signed endpoints,
normalization and pulled numerator payments remain indexed by each side.
-/
def sideSources : DependentVector (fun side => AffineSource (normalized side) (sideInterval box side)
    (lower side) (upper side)
      (((sideInterval box side).finish - (sideInterval box side).start) ^ 2 *
        (numeratorBound side * upper side))) :=
  DependentVector.ofFn fun side => sideSource box side (restriction side) (normalized side)
      (parameter side) (pulled side)
      (normalizedOriginal side) (parameterOriginal side) (pulledOriginal side)
      (lower side) (upper side) (numeratorBound side) (positive side) (numeratorNonnegative side)
      (bounds side) (reciprocal side) (reciprocalOriginal side) (scaledNumerator side) (residual side)
      (scaledOriginal side) (residualOriginal side) (block side) (blockOriginal side)

/-- Each stored side is the complete original cache-adopting source at its original side index. -/
theorem sideSources_get (side : Fin 4) :
    (sideSources box restriction normalized parameter pulled normalizedOriginal parameterOriginal pulledOriginal
      lower upper numeratorBound positive numeratorNonnegative bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal).get side =
      sideSource box side (restriction side) (normalized side) (parameter side) (pulled side)
      (normalizedOriginal side) (parameterOriginal side) (pulledOriginal side)
      (lower side) (upper side) (numeratorBound side) (positive side) (numeratorNonnegative side)
      (bounds side) (reciprocal side) (reciprocalOriginal side) (scaledNumerator side) (residual side)
      (scaledOriginal side) (residualOriginal side) (block side) (blockOriginal side) :=
  DependentVector.ofFn_get _ side

/-- The four stored sources admit the actual signed coefficients of the same supplied form restriction bank. -/
theorem sideSources_admits (forms : VectorData (RationalFunction 2) 2)
    (restrictionOriginal : ∀ side, restriction side = sideRestriction box forms side) (side : Fin 4) :
    ((sideSources box restriction normalized parameter pulled normalizedOriginal parameterOriginal pulledOriginal
      lower upper numeratorBound positive numeratorNonnegative bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal).get side).program.Admits
      (sideCoefficient box forms side) := by
  rewrite [sideSources_get]
  exact sideSource_admits (box := box) (forms := forms) (side := side)
    (restriction := restriction side) (normalized := normalized side) (parameter := parameter side)
    (pulled := pulled side) (restrictionOriginal := restrictionOriginal side)
    (normalizedOriginal := normalizedOriginal side) (parameterOriginal := parameterOriginal side)
    (pulledOriginal := pulledOriginal side) (lower := lower side) (upper := upper side)
    (numeratorBound := numeratorBound side) (positive := positive side)
    (numeratorNonnegative := numeratorNonnegative side) (bounds := bounds side)
    (reciprocal := reciprocal side) (reciprocalOriginal := reciprocalOriginal side)
    (scaledNumerator := scaledNumerator side) (residual := residual side)
    (scaledOriginal := scaledOriginal side) (residualOriginal := residualOriginal side)
    (block := block side) (blockOriginal := blockOriginal side)

end SideSources

end PolynomialBoundary

end Purelib.Geometry.Rational.Box
