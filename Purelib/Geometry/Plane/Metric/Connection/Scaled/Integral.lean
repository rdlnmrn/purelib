module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
import Purelib.RationalFunctions.Multivariate.Identity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Signed curvature interpretation of original rational Green sources

Exact coefficient identities retain an independently supplied rational form
bank while deriving its genuine coordinate partials from the original scaled
connection. Whole-box reciprocal models, the same cached Green program and
actual map derivatives then interpret its density as minus Gaussian curvature
times the original area factor and signed Jacobian. Local Stokes uses those
same source and output caches; no integral balance is assumed.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {parameter : Rational} {density : RationalFunction 2}
    {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- Exact form identities derive the actual retained curl's negative-curvature reading.

The identities compare finite numerator/denominator cross-product tables.
Their original derivative theorem identifies the supplied partial bank;
constructed metric compatibility and sectional curvature supply the signed
exterior law at the same genuinely defined density. No curl or curvature equality is supplied as a premise.
-/
theorem exterior_of_identity (scaled : Scaled curvature factor)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ component, (forms.get component).Identity (scaled.forms.get component))
    (partials : FirstDerivatives)
    (partials_original : ∀ direction component, (partials.get direction).get component =
      (forms.get component).derivative direction)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub ((partials.get 0).get 1) ((partials.get 1).get 0))
    (point : Point Rational) (admitted : metric.Admitted point)
    (densityDefined : density.Defined (Point.environment point))
    (defined : ∀ component, (forms.get component).Defined (Point.environment point))
    (values : Curvature.Values connection point admitted) :
    curl.eval (Point.environment point) = -scaled.curvatureCoefficient.eval (Point.environment point) := by
  have first := (identities 1).derivative_eval 0 (Point.environment point)
    (defined 1) (scaled.forms_defined point admitted densityDefined 1)
  have second := (identities 0).derivative_eval 1 (Point.environment point)
    (defined 0) (scaled.forms_defined point admitted densityDefined 0)
  rewrite [curl_original, RationalFunction.eval_sub _ _ _ (by
    rewrite [partials_original 0 1]
    exact RationalFunction.defined_derivative 0 _ _ (defined 1)) (by
    rewrite [partials_original 1 0]
    exact RationalFunction.defined_derivative 1 _ _ (defined 0)),
    partials_original 0 1, partials_original 1 0, first, second]
  rewrite [← scaled.derivatives_eq 0 1, ← scaled.derivatives_eq 1 0]
  exact scaled.exterior_identity densityDefined values.curvature

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {forms composed pulled sourcePartials : VectorData (RationalFunction 2) 2}
    {boundsData : VectorData (VectorData Rational 5) 2}
    {parameters numerators : VectorData (Sparse Rational 2) 2}
    {parameters_original : ∀ component, parameters.get component =
      RationalFunction.Reciprocal.parameter (pulled.get component) ((boundsData.get component).get 1)}
    {numerators_original : ∀ component, numerators.get component =
      RationalFunction.Reciprocal.scaledNumerator (pulled.get component) ((boundsData.get component).get 1)}
    {map : RationalMap}

variable (scaled : Scaled curvature factor) (expressions : RationalMap.Expressions map)
    (identities : ∀ component, (forms.get component).Identity (scaled.forms.get component))
    (composed_original : ComposedForm map forms composed)
    (pulled_original : pulled = RationalMap.pullbackForm expressions composed)
    (mapDefined : ∀ point : Canonical, box.Contains point → map.Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ point : Canonical, box.Contains point → ∀ component,
      (forms.get component).Defined (Point.environment (map.eval ⟨point.re, point.im⟩)))
    (targetPartials : FirstDerivatives)
    (target_original : ∀ direction component, (targetPartials.get direction).get component =
      (forms.get component).derivative direction)
    (sourceCurl targetCurl : RationalFunction 2)
    (source_original : Family.CurlPartials pulled sourcePartials)
    (sourceCurl_original : sourceCurl = RationalFunction.sub (sourcePartials.get 1) (sourcePartials.get 0))
    (targetCurl_original : targetCurl = RationalFunction.sub
      ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0))
    (family : Family (box := box) horizontal vertical)
    (bounds : Family.ReciprocalBounds box pulled boundsData)
    (models : Family.ReciprocalModels pulled boundsData parameters numerators
      parameters_original numerators_original horizontal vertical)
    (program : CachedProgram)
    (program_original : program = Family.program family (Family.reciprocalProgramScale box boundsData)
      (Family.reciprocalProgramScale_nonnegative bounds)
      (Family.reciprocal_coherent family bounds models source_original sourceCurl sourceCurl_original))
    (metricAdmitted : ∀ point : Canonical, box.Contains point →
      metric.Admitted (map.eval ⟨point.re, point.im⟩))
    (densityDefined : ∀ (point : Canonical), box.Contains point →
      density.Defined (Point.environment (map.eval ⟨point.re, point.im⟩)))
    (values : ∀ (point : Canonical) (inside : box.Contains point),
      Curvature.Values connection (map.eval ⟨point.re, point.im⟩) (metricAdmitted point inside))

include identities composed_original pulled_original mapDefined formDefined
  targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
  metricAdmitted densityDefined values in
/-- A concrete source-curl sample certificate acquires its genuine signed mapped-curvature interpretation.

Actual coefficient identities, retained map derivatives and metric/curvature
jets derive the physical integrand. The original family, programme, moments
and pointwise residual are preserved. No physical integral, boundary balance
or particular reciprocal programme construction is an input.
-/
theorem mapped_integrates_ofCurl {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program) :
    Family.Integrates family
      (fun point => -scaled.curvatureCoefficient.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program := by
  have first := source_original.1
  have second := source_original.2
  rewrite [pulled_original] at first second
  have mapped := Family.Integrates.pullbackForm expressions composed_original mapDefined formDefined
    targetPartials target_original sourcePartials first second sourceCurl targetCurl
    sourceCurl_original targetCurl_original sourceMeaning
  refine ⟨mapped.nonnegative, mapped.scale_le, mapped.sample, ?_⟩
  intro stage point inside
  have paid := mapped.residual stage point inside
  have identity := scaled.exterior_of_identity forms identities targetPartials target_original
    targetCurl targetCurl_original (map.eval ⟨point.re, point.im⟩) (metricAdmitted point inside)
    (densityDefined point inside) (formDefined point inside) (values point inside)
  rewrite [identity] at paid
  exact paid

include identities composed_original pulled_original mapDefined formDefined
  targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
  bounds models program_original metricAdmitted densityDefined values

/-- Derive signed mapped-curvature integration from genuine reciprocal models and the supplied original program.

The original map, derivative banks, form coefficients and polynomial family
are unchanged. The actual target density is defined at each retained image
point. Exact form identities give genuine target partials; the
original pullback theorem supplies its signed Jacobian. Actual whole-box
residuals and the same program's positive request payment are conclusions,
not desired integration, coherence or Stokes hypotheses. No inverse map or
physical-region coverage is inferred from the forward parametrization.
-/
theorem mapped_integrates : Family.Integrates family
    (fun point => -scaled.curvatureCoefficient.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (fun component => if component.val = 0 then point.re else point.im))
    (Family.reciprocalCurlScale boundsData) program := by
  have original := Family.Integrates.ofProgram family
    (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
    (Family.reciprocalCurlScale boundsData) (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale box boundsData) (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds models source_original sourceCurl sourceCurl_original)
    (Family.reciprocalCurlScale_le_programScale bounds) program program_original
    (Family.reciprocal_curl_error_le bounds models source_original sourceCurl sourceCurl_original)
  exact mapped_integrates_ofCurl scaled expressions identities composed_original pulled_original mapDefined formDefined
    targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
    family program metricAdmitted densityDefined values original

/-- Construct actual local Stokes output agreement with its derived signed-curvature interpretation.

The same four independently admitted oriented coefficient programs and
supplied area/boundary outputs are retained by the original source adopter.
Curvature integration is derived from coefficient identities, reciprocal
bounds and the exact original program constructor. No boundary output,
holonomy, period or Euler equality is supplied as a premise.
-/
def mapped_source_comparison (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs)) :
    Family.SourceComparison program programs :=
  Family.reciprocal_source_comparison family bounds models
    (mapped_integrates scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family bounds models program program_original metricAdmitted densityDefined values)
    programs bottom right top left area sides area_original sides_original

/-- The derived curvature reading preserves the original local comparison under any other genuine integrand certificate.

The same family, coefficient models, independent side admissions and actual
output observations determine the computational comparison. The curvature
interpretation is newly proved without replacing that retained cache.
-/
theorem mapped_source_comparison_eq (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    {integrand : Canonical → Rational} {scale : Rational} (meaning : Family.Integrates family integrand scale program) :
    mapped_source_comparison scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family bounds models program program_original metricAdmitted densityDefined values programs bottom right top left
      area sides area_original sides_original =
    Family.reciprocal_source_comparison family bounds models meaning programs bottom right top left
      area sides area_original sides_original := by
  unfold mapped_source_comparison
  exact Family.reciprocal_source_comparison_eq family bounds models _ meaning programs bottom right top left
    area sides area_original sides_original

/-- Derive mapped-curvature Stokes while adopting all supplied original head, output and geometric observations.

The genuine coefficient identities, map derivatives, metric and curvature
caches derive the signed density meaning internally. Independent original
side admissions retain their physical curve provenance. Both whole folds
and every supplied head remain the actual observations of the comparison.
-/
def mapped_source_comparison_ofObservations (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    Family.SourceComparison program programs :=
  Family.reciprocal_source_comparison_ofObservations family bounds models
    (mapped_integrates scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family bounds models program program_original metricAdmitted densityDefined values)
    programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original

/-- The observed mapped-curvature construction returns both supplied whole output caches unchanged. -/
theorem mapped_source_comparison_ofObservations_outputs (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    (mapped_source_comparison_ofObservations scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family bounds models program program_original
      metricAdmitted densityDefined values
      programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original).area = area ∧
    (mapped_source_comparison_ofObservations scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family bounds models program program_original
      metricAdmitted densityDefined values
      programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original).sides = sides :=
  Family.reciprocal_source_comparison_ofObservations_outputs family bounds models
    (mapped_integrates scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family bounds models program program_original metricAdmitted densityDefined values)
    programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original

/-- The observed mapped construction preserves the complete original factory value for the same curvature meaning.

Only the proof of the genuine mapped integrand varies. Original programmes,
heads, whole outputs, geometric views and every computational controller
argument remain identical, including their original construction equations.
-/
theorem mapped_source_comparison_ofObservations_original (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs))
    (meaning : Family.Integrates family
      (fun point => -scaled.curvatureCoefficient.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (fun component => if component.val = 0 then point.re else point.im))
      (Family.reciprocalCurlScale boundsData) program) :
    mapped_source_comparison_ofObservations scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family bounds models program program_original
      metricAdmitted densityDefined values
      programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original =
    Family.reciprocal_source_comparison_ofObservations family bounds models meaning
      programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original := by
  rfl

section PhysicalCurves

open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

omit program_original

variable (curves : Fin 4 → RationalCurve) (differentials : ∀ side, (curves side).Differential)
  (points : Fin 4 → Rational → Point Rational) (velocities : Fin 4 → Point Rational)
  (pointOriginal : ∀ side time, 0 ≤ time → time ≤ 1 →
    (⟨(points side time).x, (points side time).y⟩ : Canonical) =
      Affine.line (Corners.sideStart box side) (Corners.sideFinish box side - Corners.sideStart box side) time)
  (velocityOriginal : ∀ side, (⟨(velocities side).x, (velocities side).y⟩ : Canonical) =
    Corners.sideFinish box side - Corners.sideStart box side)
  (inside : ∀ side time, 0 ≤ time → time ≤ 1 →
    box.Contains ⟨(points side time).x, (points side time).y⟩)
  (positions : ∀ side time, 0 ≤ time → time ≤ 1 →
    (curves side).point time =
      (⟨(map.eval (points side time)).x, (map.eval (points side time)).y⟩ : Canonical))
  (tangents : ∀ side time, 0 ≤ time → time ≤ 1 →
    (differentials side).tangent time =
      let actual := Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (points side time)) expressions.jacobian) (velocities side)
      (⟨actual.x, actual.y⟩ : Canonical))
  (programs : VectorData RefinementProgram 4)
  (admitted : ∀ side, (programs.get side).Admits
    (RationalForm.coefficient forms (curves side) (differentials side)))

section
omit identities targetPartials target_original sourceCurl targetCurl source_original
  sourceCurl_original targetCurl_original bounds models metricAdmitted densityDefined values
include composed_original pulled_original mapDefined formDefined
  pointOriginal velocityOriginal inside positions tangents admitted

/-- Actual mapped side geometry transports each retained physical source admission to the original signed box side. -/
private theorem mapped_side_admitted (side : Fin 4) :
    (programs.get side).Admits (Box.sideCoefficient box pulled side) := by
  apply (admitted side).congr
  intro time lower upper
  exact Box.sideCoefficient_pullback box side expressions forms composed pulled composed_original pulled_original
    (curves side) (differentials side) time (points side time) (velocities side)
    (mapDefined _ (inside side time lower upper)) (formDefined _ (inside side time lower upper))
    (pointOriginal side time lower upper) (velocityOriginal side)
    (positions side time lower upper) (tangents side time lower upper)

end

include pointOriginal velocityOriginal inside positions tangents admitted

/-- Derive physical mapped-curvature Stokes from the same admitted original image curves and observed source caches.

The concrete source-curl certificate retains the programme's actual samples
and whole-box residual. Original map/form/metric jets derive its signed
curvature interpretation. True whole-side image positions and Jacobian
velocities derive all four signed box admissions from the supplied physical
curve programmes. Heads, whole outputs and geometric observations are
adopted unchanged; no Stokes or physical integral equality is assumed.
-/
def mapped_source_comparison_ofCurves {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program)
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    Family.SourceComparison program programs := by
  have sideAdmission := mapped_side_admitted expressions composed_original pulled_original mapDefined formDefined
    curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
  have bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)) :=
    (sideAdmission 0).congr fun time _ _ => Box.sideCoefficient_original box pulled 0 time
  have right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)) :=
    (sideAdmission 1).congr fun time _ _ => Box.sideCoefficient_original box pulled 1 time
  have top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)) :=
    (sideAdmission 2).congr fun time _ _ => Box.sideCoefficient_original box pulled 2 time
  have left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)) :=
    (sideAdmission 3).congr fun time _ _ => Box.sideCoefficient_original box pulled 3 time
  exact Family.reciprocal_source_comparison_ofObservations family bounds models
    (mapped_integrates_ofCurl scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family program metricAdmitted densityDefined values sourceMeaning)
    programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original

/-- Physical-curve adoption preserves the complete original observed comparison value.

Any genuine signed box admissions give the identical retained factory value.
No head, geometric fold or comparison controller is reconstructed by this
ownership statement.
-/
theorem mapped_source_comparison_ofCurves_original {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    mapped_source_comparison_ofCurves scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family bounds models program metricAdmitted densityDefined values
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
      sourceMeaning heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original =
    Family.reciprocal_source_comparison_ofObservations family bounds models
      (mapped_integrates_ofCurl scaled expressions identities composed_original pulled_original mapDefined formDefined
        targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
        family program metricAdmitted densityDefined values sourceMeaning)
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original := by
  rfl

section PolynomialModels

omit bounds models

variable (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((pulled.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((pulled.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)

/-- Genuine polynomial coefficient models and original image-curve admissions derive the mapped source comparison.

Whole-side position and Jacobian-tangent equations transport the same
physical programmes to their signed box coefficients. Actual chart/form
jets interpret the concrete curl certificate as mapped negative curvature.
The original family and two coefficient-error payments replace reciprocal
construction assumptions; all observed heads and whole folds are retained.
-/
def mapped_source_comparison_ofModelCurves {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program)
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    Family.SourceComparison program programs := by
  have sideAdmission := mapped_side_admitted expressions composed_original pulled_original mapDefined formDefined
    curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
  have bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)) :=
    (sideAdmission 0).congr fun time _ _ => Box.sideCoefficient_original box pulled 0 time
  have right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)) :=
    (sideAdmission 1).congr fun time _ _ => Box.sideCoefficient_original box pulled 1 time
  have top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)) :=
    (sideAdmission 2).congr fun time _ _ => Box.sideCoefficient_original box pulled 2 time
  have left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)) :=
    (sideAdmission 3).congr fun time _ _ => Box.sideCoefficient_original box pulled 3 time
  exact Family.source_comparison_ofObservations family pulled horizontalScale verticalScale
    horizontalNonnegative verticalNonnegative horizontalError verticalError
    (mapped_integrates_ofCurl scaled expressions identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      family program metricAdmitted densityDefined values sourceMeaning)
    programs bottom right top left heads head_original area sides area_original sides_original
    areaGeometric sideGeometric areaGeometric_original sideGeometric_original

/-- The mapped polynomial-model adopter preserves the complete original generic supplied-observation factory value. -/
theorem mapped_source_comparison_ofModelCurves_original {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (pulled.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (pulled.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (pulled.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (pulled.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    mapped_source_comparison_ofModelCurves scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family program metricAdmitted densityDefined values
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
      horizontalScale verticalScale horizontalNonnegative verticalNonnegative horizontalError verticalError
      sourceMeaning heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original =
    Family.source_comparison_ofObservations family pulled horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative horizontalError verticalError
      (mapped_integrates_ofCurl scaled expressions identities composed_original pulled_original mapDefined formDefined
        targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
        family program metricAdmitted densityDefined values sourceMeaning)
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original := by
  rfl

end PolynomialModels

/-- The original reciprocal physical-curve adopter is the same complete polynomial-model factory at its derived scales.

Only the pointwise error witnesses are supplied by the reciprocal cache
laws. The original executable factory and all observed controllers retain
their complete values; no programme, head or geometric fold is replayed.
-/
theorem mapped_source_comparison_ofCurves_model {scale : Rational}
    (sourceMeaning : Family.Integrates family
      (fun point => sourceCurl.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program)
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs)) :
    mapped_source_comparison_ofCurves scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family bounds models program metricAdmitted densityDefined values
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
      sourceMeaning heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original =
    mapped_source_comparison_ofModelCurves scaled expressions identities composed_original pulled_original
      mapDefined formDefined targetPartials target_original sourceCurl targetCurl source_original
      sourceCurl_original targetCurl_original family program metricAdmitted densityDefined values
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents programs admitted
      (RationalFunction.Reciprocal.valueScale (boundsData.get 0))
      (RationalFunction.Reciprocal.valueScale (boundsData.get 1))
      (RationalFunction.Reciprocal.valueScale_nonnegative bounds.1)
      (RationalFunction.Reciprocal.valueScale_nonnegative bounds.2)
      (RationalFunction.Reciprocal.box_value_error_le bounds.1 models.1)
      (RationalFunction.Reciprocal.box_value_error_le bounds.2 models.2)
      sourceMeaning heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original := by
  dsimp only [mapped_source_comparison_ofCurves, mapped_source_comparison_ofModelCurves]
  apply Family.reciprocal_source_comparison_ofObservations_model

end PhysicalCurves

end Purelib.Geometry.Plane.Metric.Connection.Scaled
