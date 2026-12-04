module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Differential
import Purelib.Geometry.Plane.RationalForm
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Quarter
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual two-chart sphere connection sources

The original circle differential and restoring map supply the physical
point and velocity. Both supplied scaled connection banks and the original
overlap Jacobian/frame banks read those same data. Whole-cell admission of
the retained Horner programs derives their operational seam relation.
No period, winding or integral balance is supplied as a premise.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Rational.Plane
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Algebra.Quadratic (Pair)

/-- Read the actual original circle point under the same fractional restoring parameter. -/
@[expose] def point (base : Canonical) (anchor relative : Rational) : Point Rational :=
  let original := (Circle.circle base).point ((anchor + relative) / (1 - anchor * relative))
  ⟨original.re, original.im⟩

/-- Read the same supplied quotient tangent with both original restoring and interval Jacobian factors. -/
@[expose] def velocity {base : Canonical} (differential : RationalCurve.Differential (Circle.circle base))
    (anchor stop parameter : Rational) : Point Rational :=
  let original := differential.tangent ((anchor + parameter * stop) / (1 - anchor * (parameter * stop)))
  Point.Vector.scale
    (stop * ((Circle.Parameter.restore anchor).derivativeEval (Cast.Path.ofCoordinate (parameter * stop))).re)
    ⟨original.re, original.im⟩

/-- The same actual restored circle point has unit radius whenever its original retained base does. -/
theorem point_unit {base : Canonical} (unit : Canonical.normSq base = 1) (anchor relative : Rational) :
    radiusSquared.eval (Point.environment (point base anchor relative)) = 1 := by
  rewrite [radiusSquared_eval]
  exact (Circle.normSq_circle_point base _).trans unit

/-- The original physical angular coefficient includes both genuine parameter Jacobians. -/
theorem angular_value {base : Canonical} (unit : Canonical.normSq base = 1)
    (differential : RationalCurve.Differential (Circle.circle base)) (anchor stop parameter : Rational) :
    (point base anchor (parameter * stop)).x * (velocity differential anchor stop parameter).y -
      (point base anchor (parameter * stop)).y * (velocity differential anchor stop parameter).x =
        stop * Circle.Logarithm.restoredTurning base differential anchor (parameter * stop) := by
  have norm :
      (⟨(point base anchor (parameter * stop)).x,
        (point base anchor (parameter * stop)).y⟩ : Pair Rational 1).norm = 1 := by
    change (point base anchor (parameter * stop)).x * (point base anchor (parameter * stop)).x +
      1 * (point base anchor (parameter * stop)).y * (point base anchor (parameter * stop)).y = 1
    rewrite [Fraction.Field.one_mul]
    exact (radiusSquared_eval _).symm.trans (point_unit unit anchor (parameter * stop))
  dsimp only [Circle.Logarithm.restoredTurning, Turn.Differential.eta]
  change _ = stop * ((_ - _) / (⟨(point base anchor (parameter * stop)).x,
    (point base anchor (parameter * stop)).y⟩ : Pair Rational 1).norm * _)
  rewrite [norm, Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
  dsimp only [point, velocity, Point.Vector.scale]
  ring1

/-- Adopt the actual original singleton source cells at their physical imaginary angular coefficient. -/
theorem angular_admission {base : Canonical} (unit : Canonical.normSq base = 1)
    (differential : RationalCurve.Differential (Circle.circle base)) {program : RefinementProgram}
    {anchor stop : Rational}
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    program.Admits (fun parameter => (⟨0,
      (point base anchor (parameter * stop)).x * (velocity differential anchor stop parameter).y -
        (point base anchor (parameter * stop)).y * (velocity differential anchor stop parameter).x⟩ : Canonical)) :=
  RefinementProgram.Admits.ofCells _ _ singletons (by
    intro stage parameter lower upper
    rewrite [angular_value unit differential anchor stop parameter]
    exact (admitted stage parameter lower upper).2)

section

variable {base : Canonical} {anchor stop : Rational}
variable (differential : RationalCurve.Differential (Circle.circle base))
variable {partials : Field.Expressions metric} {connectionExpressions : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connectionExpressions}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable (admission : ∀ parameter, metric.Admitted (point base anchor (parameter * stop)))
variable (data : ∀ parameter, Field.Differential metric (point base anchor (parameter * stop)) (admission parameter))
variable (retained : ∀ parameter, (data parameter).expressions = partials)
variable (connections : ∀ parameter, Connection (data parameter))
variable (derivatives : ∀ parameter, Connection.Differential connectionExpressions (data parameter)
  (retained parameter) (connections parameter))

include derivatives

/-- The same original imaginary-unit-scaled source admits the actual source-chart connection form.

The original supplied metric and differentiated connection caches prove
the physical coefficient readback at every actual restored point. The
program's actual scaled cells, observations and allowances remain intact.
-/
theorem connection_admission (unit : Canonical.normSq base = 1) {program : RefinementProgram}
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    (program.scale (⟨0, 1⟩ : Canonical)).Admits (fun parameter => (⟨RationalForm.value scaled.forms
      (point base anchor (parameter * stop)) (velocity differential anchor stop parameter), 0⟩ : Canonical)) := by
  have original := (angular_admission unit differential singletons admitted).scale (⟨0, 1⟩ : Canonical)
  apply original.congr
  intro parameter _ _
  rewrite [scaled_value_on_circle (differential := derivatives parameter) scaled
    (point_unit unit anchor (parameter * stop))]
  apply Data.Gaussian.Basic.ext <;>
    simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im] <;> ring1

end

section

variable {original : Point Rational} {mapAdmission : expressions.Admitted original}
variable (mapData : RationalMap.Differential expressions original mapAdmission)
variable {partials : Field.Expressions metric} {connectionExpressions : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connectionExpressions}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable {targetAdmission : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmission}
variable {retained : data.expressions = partials} {connection : Connection data}

/-- The actual opposite-chart connection pulls back to the positive angular coefficient on the original equator.

The supplied original image, genuine Jacobian and differentiated target
connection remain inputs. Their actual readbacks derive the sign; the
overlap has its independently proved positive Jacobian orientation.
-/
theorem pullback_value (derivatives : Connection.Differential connectionExpressions data retained connection)
    (unit : radiusSquared.eval (Point.environment original) = 1) (tangent : Point Rational) :
    RationalForm.value scaled.forms mapData.image (Point.Vector.transform mapData.jacobian tangent) =
      original.x * tangent.y - original.y * tangent.x := by
  have overlap : Overlap original := by
    change 0 < radiusSquared.eval (Point.environment original)
    rewrite [unit]
    decide
  have radius := (radiusSquared_eval original).symm.trans unit
  rewrite [scaled_value_on_circle scaled derivatives (image_unit mapData unit), image_on_circle mapData unit,
    jacobian_cached mapData overlap, radius]
  dsimp only [Point.Vector.transform]
  simp only [show (1 : Rational) * 1 = 1 from by decide,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
  calc
    _ = (original.x * tangent.y - original.y * tangent.x) *
      (original.x * original.x + original.y * original.y) := by ring1
    _ = _ := by rewrite [radius]; ring1

/-- The same actual two-chart connection coefficients differ by the original frame-correction contraction.

Both supplied connection banks are read at their original source and image
points. The original positive transition Jacobian and genuine frame partials
derive the coefficient relation on the actual unit-circle overlap.
-/
theorem seam_value {sourcePartials : Field.Expressions metric}
    {sourceExpressions : Connection.Expressions metric sourcePartials}
    {sourceCurvature : Curvature.Expressions sourceExpressions}
    {sourceAdmission : metric.Admitted original}
    {sourceData : Field.Differential metric original sourceAdmission}
    {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
    (sourceScaled : Connection.Scaled sourceCurvature densityFactor.factorization)
    (sourceDerivative : Connection.Differential sourceExpressions sourceData sourceRetained sourceConnection)
    (derivatives : Connection.Differential connectionExpressions data retained connection)
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment original) = 1) (tangent : Point Rational) :
    RationalForm.value sourceScaled.forms original tangent =
      RationalForm.value scaled.forms mapData.image (Point.Vector.transform mapData.jacobian tangent) +
        RationalForm.value change.forms original tangent := by
  rewrite [scaled_value_on_circle sourceScaled sourceDerivative unit,
    pullback_value mapData scaled derivatives unit]
  dsimp only [RationalForm.value]
  rewrite [frame_forms_along_circle mapData frame connection change unit]
  ring1

end

section

variable {base : Canonical} {anchor stop : Rational}
variable (differential : RationalCurve.Differential (Circle.circle base))
variable (mapAdmission : ∀ parameter, expressions.Admitted (point base anchor (parameter * stop)))
variable (mapData : ∀ parameter,
  RationalMap.Differential expressions (point base anchor (parameter * stop)) (mapAdmission parameter))
variable {partials : Field.Expressions metric} {connectionExpressions : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connectionExpressions}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable (admission : ∀ parameter, metric.Admitted (mapData parameter).image)
variable (data : ∀ parameter, Field.Differential metric (mapData parameter).image (admission parameter))
variable (retained : ∀ parameter, (data parameter).expressions = partials)
variable (connections : ∀ parameter, Connection (data parameter))
variable (derivatives : ∀ parameter, Connection.Differential connectionExpressions (data parameter)
  (retained parameter) (connections parameter))

include derivatives

/-- The same minus-imaginary-scaled source admits the actual opposite-chart connection pullback.

The target reading uses the supplied original map image and retained
Jacobian acting on the actual restored quotient tangent. Whole-cell
source admission and the genuine connection readback pay its own cells.
-/
theorem pullback_admission (unit : Canonical.normSq base = 1) {program : RefinementProgram}
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter => (⟨RationalForm.value scaled.forms
      (mapData parameter).image
      (Point.Vector.transform (mapData parameter).jacobian (velocity differential anchor stop parameter)),
      0⟩ : Canonical)) := by
  have original := (angular_admission unit differential singletons admitted).scale (⟨0, -1⟩ : Canonical)
  apply original.congr
  intro parameter _ _
  rewrite [pullback_value (mapData parameter) scaled (derivatives parameter)
    (point_unit unit anchor (parameter * stop))]
  apply Data.Gaussian.Basic.ext <;>
    simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im] <;> ring1

omit derivatives

variable (frames : ∀ parameter,
  Gram.Frame (data parameter).form (densityFactor.parameterMap (data parameter)) (⟨1, 0⟩ : Point Rational))

include connections frames

/-- The same twice-imaginary-scaled source admits the actual retained overlap frame-correction form.

The original target metric/frame, connection and map caches derive its
negative doubled angular coefficient from genuine coordinate partials.
The original source cells retain the actual squared-factor payment.
-/
theorem correction_admission (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : Canonical.normSq base = 1) {program : RefinementProgram}
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    (program.scale (⟨0, 2⟩ : Canonical)).Admits (fun parameter => (⟨RationalForm.value change.forms
      (point base anchor (parameter * stop)) (velocity differential anchor stop parameter), 0⟩ : Canonical)) := by
  have original := (angular_admission unit differential singletons admitted).scale (⟨0, 2⟩ : Canonical)
  apply original.congr
  intro parameter _ _
  dsimp only [RationalForm.value]
  rewrite [frame_forms_along_circle (mapData parameter) (frames parameter) (connections parameter) change
    (point_unit unit anchor (parameter * stop))]
  apply Data.Gaussian.Basic.ext <;>
    simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im] <;> ring1

variable {sourcePartials : Field.Expressions metric}
variable {sourceExpressions : Connection.Expressions metric sourcePartials}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}
variable (sourceScaled : Connection.Scaled sourceCurvature densityFactor.factorization)
variable (sourceAdmission : ∀ parameter, metric.Admitted (point base anchor (parameter * stop)))
variable (sourceData : ∀ parameter,
  Field.Differential metric (point base anchor (parameter * stop)) (sourceAdmission parameter))
variable (sourceRetained : ∀ parameter, (sourceData parameter).expressions = sourcePartials)
variable (sourceConnections : ∀ parameter, Connection (sourceData parameter))
variable (sourceDerivatives : ∀ parameter, Connection.Differential sourceExpressions (sourceData parameter)
  (sourceRetained parameter) (sourceConnections parameter))

include derivatives sourceDerivatives

/-- Genuine two-chart connection and frame admissions derive the actual three supplied source outputs' seam relation.

The same original positive stereographic transition, target/source scaled
banks and frame-coordinate partials establish the physical coefficient
identity. The supplied programs adopt their actual original scalar-source
models through erased construction equalities. Whole-cell polynomial
primitive comparison gives their operational equality, with no period,
winding, endpoint increment or desired output relation assumed.
-/
def seam_output_equivalent (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : Canonical.normSq base = 1) (program source target correction : RefinementProgram)
    (source_eq : source = program.scale (⟨0, 1⟩ : Canonical))
    (target_eq : target = program.scale (⟨0, -1⟩ : Canonical))
    (correction_eq : correction = program.scale (⟨0, 2⟩ : Canonical))
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    Equivalence.NamedEquivalent source.output.name (CoherentNamed.add target.output correction.output).name := by
  have sourcePhysical := connection_admission differential sourceScaled sourceAdmission sourceData sourceRetained
    sourceConnections sourceDerivatives unit singletons admitted
  have targetPhysical := pullback_admission differential mapAdmission mapData scaled admission data retained
    connections derivatives unit singletons admitted
  have correctionPhysical := correction_admission differential mapAdmission mapData scaled admission data
    connections frames change unit singletons admitted
  rewrite [← source_eq] at sourcePhysical
  rewrite [← target_eq] at targetPhysical
  rewrite [← correction_eq] at correctionPhysical
  apply sourcePhysical.add_output_equivalent targetPhysical correctionPhysical
  intro parameter _ _
  apply Data.Gaussian.Basic.ext
  · exact seam_value (mapData parameter) scaled sourceScaled (sourceDerivatives parameter) (derivatives parameter)
      (frames parameter) change (point_unit unit anchor (parameter * stop)) _
  · change (0 : Rational) = 0 + 0
    decide

/-- The original signed source seam pair realizes the actual original frame-correction output.

The supplied opposite target occurrence adopts actual minus-one integrand
scaling through an erased construction equality. Genuine connection and
frame admissions derive the signed pair relation on their same original
restoring interval. Geometric path reversal and arbitrary source partitions
remain separate contracts.
-/
def sewn_output_equivalent (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : Canonical.normSq base = 1) (program source target correction opposite : RefinementProgram)
    (source_eq : source = program.scale (⟨0, 1⟩ : Canonical))
    (target_eq : target = program.scale (⟨0, -1⟩ : Canonical))
    (correction_eq : correction = program.scale (⟨0, 2⟩ : Canonical))
    (opposite_eq : opposite = target.scale (-1))
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    Equivalence.NamedEquivalent (CoherentNamed.add source.output opposite.output).name correction.output.name := by
  have sourcePhysical := connection_admission differential sourceScaled sourceAdmission sourceData sourceRetained
    sourceConnections sourceDerivatives unit singletons admitted
  have targetPhysical := pullback_admission differential mapAdmission mapData scaled admission data retained
    connections derivatives unit singletons admitted
  have correctionPhysical := correction_admission differential mapAdmission mapData scaled admission data
    connections frames change unit singletons admitted
  rewrite [← source_eq] at sourcePhysical
  rewrite [← target_eq] at targetPhysical
  rewrite [← correction_eq] at correctionPhysical
  apply sourcePhysical.sewn_output_equivalent targetPhysical correctionPhysical ?_ opposite opposite_eq
  intro parameter _ _
  apply Data.Gaussian.Basic.ext
  · exact seam_value (mapData parameter) scaled sourceScaled (sourceDerivatives parameter) (derivatives parameter)
      (frames parameter) change (point_unit unit anchor (parameter * stop)) _
  · change (0 : Rational) = 0 + 0
    decide

end

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
