module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Tactic.QuotientFreeOmega

/-!
# Whole-cell source meaning of original chart-frame corrections

A chart change extending over the original box has its genuine frame
coordinate, derivative and positive-norm banks everywhere on that box.
Their actual exterior identity is zero. Independent reciprocal models and
original paid source programs turn this pointwise fact into whole-box
integration and boundary-source cancellation, without an assigned period,
angular output, Stokes balance or inverse-map conclusion.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {parameter : Rational} {density : RationalFunction 2}
    {factor : Field.DeterminantFactor metric parameter density}
    {scaled : Scaled curvature factor.factorization} {map : RationalMap} {expressions : RationalMap.Expressions map}
    {pullback : Field.Pullback metric expressions}

section

variable {localFactorization : Field.DeterminantFactor.Factorization metric parameter density}
    {localScaled : Scaled curvature localFactorization}

/-- Genuine coordinate domains and a nonzero norm derive zero curl for the same independent form and partial banks.

Finite coefficient identities and the actual quotient/mixed-partial laws
identify the curl. No global positive density, source or output relation
is needed; local image frames can construct the same domain witnesses.
-/
theorem exterior_of_identity_of_coordinates (change : FrameChange localScaled pullback)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (partials : VectorData (RationalFunction 2) 2) (partials_original : Family.CurlPartials forms partials)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub (partials.get 1) (partials.get 0))
    (point : Point Rational) (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0)
    (defined : ∀ component, (forms.get component).Defined (Point.environment point)) :
    curl.eval (Point.environment point) = 0 := by
  have first := (identities 1).derivative_eval 0 (Point.environment point)
    (defined 1) (change.forms_defined_of_coordinates coordinates normNonzero 1)
  have second := (identities 0).derivative_eval 1 (Point.environment point)
    (defined 0) (change.forms_defined_of_coordinates coordinates normNonzero 0)
  rewrite [curl_original, RationalFunction.eval_sub _ _ _ (by
    rewrite [partials_original.2]
    exact RationalFunction.defined_derivative 0 _ _ (defined 1)) (by
    rewrite [partials_original.1]
    exact RationalFunction.defined_derivative 1 _ _ (defined 0)),
    partials_original.2, partials_original.1, first, second,
    ← change.derivatives_eq 0 1, ← change.derivatives_eq 1 0]
  have original := change.exterior_zero_of_coordinates coordinates normNonzero
  rewrite [change.exterior_eq, RationalFunction.eval_sub _ _ _
    (change.derivatives_defined_of_coordinates coordinates normNonzero 0 1)
    (change.derivatives_defined_of_coordinates coordinates normNonzero 1 0)] at original
  exact original

end

/-- Finite coefficient identities derive the actual zero curl of the original chart-frame correction.

The supplied independent form and cross-partial banks keep their exact
original caches. Genuine derivative identities compare them with the same
frame-coordinate form, whose retained mixed partials and positive norm
prove zero exterior derivative. No curl or boundary relation is assumed.
-/
theorem exterior_of_identity (change : FrameChange scaled pullback)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (partials : VectorData (RationalFunction 2) 2) (partials_original : Family.CurlPartials forms partials)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub (partials.get 1) (partials.get 0))
    (point : Point Rational) {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
    (defined : ∀ component, (forms.get component).Defined (Point.environment point)) :
    curl.eval (Point.environment point) = 0 :=
  change.exterior_of_identity_of_coordinates forms identities partials partials_original curl curl_original point
    (change.coordinates_defined (factor := factor) mapData targetAdmitted)
    (change.norm_positive mapData frame).ne' defined

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {forms partials : VectorData (RationalFunction 2) 2}
    {boundsData : VectorData (VectorData Rational 5) 2}
    {parameters numerators : VectorData (Sparse Rational 2) 2}
    {parameters_original : ∀ component, parameters.get component =
      RationalFunction.Reciprocal.parameter (forms.get component) ((boundsData.get component).get 1)}
    {numerators_original : ∀ component, numerators.get component =
      RationalFunction.Reciprocal.scaledNumerator (forms.get component) ((boundsData.get component).get 1)}

variable (change : FrameChange scaled pullback)
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (partials_original : Family.CurlPartials forms partials)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub (partials.get 1) (partials.get 0))
    (family : Family (box := box) horizontal vertical)
    (bounds : Family.ReciprocalBounds box forms boundsData)
    (models : Family.ReciprocalModels forms boundsData parameters numerators
      parameters_original numerators_original horizontal vertical)
    (program : CachedProgram)
    (program_original : program = Family.program family (Family.reciprocalProgramScale box boundsData)
      (Family.reciprocalProgramScale_nonnegative bounds)
      (Family.reciprocal_coherent family bounds models partials_original curl curl_original))
    (mapAdmitted : ∀ (point : Canonical), box.Contains point → expressions.Admitted ⟨point.re, point.im⟩)
    (mapData : ∀ (point : Canonical) (inside : box.Contains point),
      RationalMap.Differential expressions ⟨point.re, point.im⟩ (mapAdmitted point inside))
    (targetAdmitted : ∀ (point : Canonical) (inside : box.Contains point),
      metric.Admitted (mapData point inside).image)
    (targetData : ∀ (point : Canonical) (inside : box.Contains point),
      Field.Differential metric (mapData point inside).image (targetAdmitted point inside))
    (frames : ∀ (point : Canonical) (inside : box.Contains point),
      Gram.Frame (targetData point inside).form (factor.parameterMap (targetData point inside))
        (⟨1, 0⟩ : Point Rational))

section

variable {localFactorization : Field.DeterminantFactor.Factorization metric parameter density}
    {localScaled : Scaled curvature localFactorization}

/-- Derive same-program zero-integrand meaning from actual whole-box coordinate domains and norm exclusion.

The independent reciprocal form/model/program banks remain unchanged.
Original quotient calculus derives their zero curl at each supplied point;
its residual and positive request payment transfer to that same program.
A genuine local image frame supplies these domain and norm witnesses
without any globally positive density extension or inverse conclusion.
-/
theorem integrates_of_coordinates (change : FrameChange localScaled pullback)
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (partials_original : Family.CurlPartials forms partials)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub (partials.get 1) (partials.get 0))
    (family : Family (box := box) horizontal vertical)
    (bounds : Family.ReciprocalBounds box forms boundsData)
    (models : Family.ReciprocalModels forms boundsData parameters numerators
      parameters_original numerators_original horizontal vertical)
    (program : CachedProgram)
    (program_original : program = Family.program family (Family.reciprocalProgramScale box boundsData)
      (Family.reciprocalProgramScale_nonnegative bounds)
      (Family.reciprocal_coherent family bounds models partials_original curl curl_original))
    (coordinatesDefined : ∀ (point : Canonical), box.Contains point →
      change.coordinates.Defined ⟨point.re, point.im⟩)
    (normNonzero : ∀ (point : Canonical), box.Contains point →
      change.norm.eval (Point.environment ⟨point.re, point.im⟩) ≠ 0) :
    Family.Integrates family (fun _ => 0) (Family.reciprocalCurlScale boundsData) program := by
  have original := Family.Integrates.ofProgram family
    (fun point => curl.eval (fun component => if component.val = 0 then point.re else point.im))
    (Family.reciprocalCurlScale boundsData) (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale box boundsData) (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds models partials_original curl curl_original)
    (Family.reciprocalCurlScale_le_programScale bounds) program program_original
    (Family.reciprocal_curl_error_le bounds models partials_original curl curl_original)
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro depth point inside
  have paid := original.residual depth point inside
  have zero := change.exterior_of_identity_of_coordinates forms identities partials partials_original curl curl_original
    ⟨point.re, point.im⟩ (coordinatesDefined point inside) (normNonzero point inside) (by
      intro component
      by_cases first : component.val = 0
      · have same : component = 0 := Fin.ext first
        cases same
        exact RationalFunction.defined_of_square_lower (forms.get 0) (Point.environment ⟨point.re, point.im⟩)
          ((boundsData.get 0).get 0) bounds.1.1 (bounds.1.2.2.2.2.2 point inside).1
      · have same : component = 1 := Fin.ext (by
          have bounded := component.isLt
          omega0)
        cases same
        exact RationalFunction.defined_of_square_lower (forms.get 1) (Point.environment ⟨point.re, point.im⟩)
          ((boundsData.get 1).get 0) bounds.2.1 (bounds.2.2.2.2.2.2 point inside).1)
  change curl.eval (fun component => if component.val = 0 then point.re else point.im) = 0 at zero
  rewrite [zero] at paid
  exact paid

end

include change identities partials_original curl curl_original bounds models program_original mapData frames

/-- Genuine full-box chart-frame data derive zero-integrand meaning for the same retained reciprocal program.

Every original box point has its actual map, target metric and frame
admission. The retained correction's zero exterior derivative transports
the independent polynomial curl residuals, so the same original program
pays each positive request. No inverse, image coverage or boundary output
identity is concluded from these local full-box hypotheses.
-/
theorem integrates : Family.Integrates family (fun _ => 0) (Family.reciprocalCurlScale boundsData) program :=
  change.integrates_of_coordinates identities partials_original curl curl_original family bounds models program
    program_original
    (fun point inside =>
      change.coordinates_defined (factor := factor) (mapData point inside) (targetAdmitted point inside))
    (fun point inside => (change.norm_positive (mapData point inside) (frames point inside)).ne')

section

variable {localFactorization : Field.DeterminantFactor.Factorization metric parameter density}
    {localScaled : Scaled curvature localFactorization}

omit change identities partials_original curl curl_original bounds models program_original mapData frames in
/-- Derive closed correction-source zero on the actual coordinate and norm domains of the same retained family.

The supplied local controller has exact factory provenance from genuine
reciprocal models and independently admitted original side programmes.
The same frame coordinates and nonzero quadratic norm give zero exterior
meaning even when the Jacobian or source metric degenerates on a radial
boundary. The saved area-zero controller retains its genuine coordinate-domain
factory equation. Original heads, outputs and geometric folds are adopted;
no boundary zero, frame charge, scanner integer or global balance is input.
-/
def source_zero (change : FrameChange localScaled pullback)
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (partials_original : Family.CurlPartials forms partials)
    (curl : RationalFunction 2)
    (curl_original : curl = RationalFunction.sub (partials.get 1) (partials.get 0))
    (family : Family (box := box) horizontal vertical)
    (bounds : Family.ReciprocalBounds box forms boundsData)
    (models : Family.ReciprocalModels forms boundsData parameters numerators
      parameters_original numerators_original horizontal vertical)
    (program : CachedProgram)
    (program_original : program = Family.program family (Family.reciprocalProgramScale box boundsData)
      (Family.reciprocalProgramScale_nonnegative bounds)
      (Family.reciprocal_coherent family bounds models partials_original curl curl_original))
    (coordinatesDefined : ∀ (point : Canonical), box.Contains point →
      change.coordinates.Defined ⟨point.re, point.im⟩)
    (normNonzero : ∀ (point : Canonical), box.Contains point →
      change.norm.eval (Point.environment ⟨point.re, point.im⟩) ≠ 0)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : Geometric.GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs))
    (areaZero : Equivalence.NamedEquivalent area.name (CoherentNamed.Coherence.exact 0).name)
    (_areaZeroOriginal : areaZero =
      (change.integrates_of_coordinates identities partials_original curl curl_original family bounds models
        program program_original coordinatesDefined normNonzero).zero_output_equivalent_ofObservations
          area areaGeometric area_original areaGeometric_original)
    (retained : Family.SourceComparison program programs)
    (_constructed : retained = Family.reciprocal_source_comparison_ofObservations family bounds models
      (change.integrates_of_coordinates identities partials_original curl curl_original family bounds models
        program program_original coordinatesDefined normNonzero)
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original) :
    Equivalence.NamedEquivalent sides.name (CoherentNamed.Coherence.exact 0).name := by
  have fields : retained.area = area ∧ retained.sides = sides := by
    rewrite [_constructed]
    exact Family.reciprocal_source_comparison_ofObservations_outputs family bounds models _
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original
  let areaReading : Equivalence.NamedEquivalent retained.area.name area.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => Equivalence.NamedEquivalent retained.area.name reading.name)
      (Equivalence.NamedEquivalent.refl retained.area.name) fields.1
  let sideReading : Equivalence.NamedEquivalent sides.name retained.sides.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => Equivalence.NamedEquivalent sides.name reading.name)
      (Equivalence.NamedEquivalent.refl sides.name) fields.2.symm
  exact sideReading.trans (retained.comparison.symm.trans (areaReading.trans areaZero))

end

/-- Genuine strong-domain data and the original cache equation preserve the complete original controller value. -/
private theorem source_zero_previous (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (Box.bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (Box.rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (Box.topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (Box.leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_original : area = program.output)
    (sides_original : sides = RefinementProgram.outputSum (Family.sidePrograms programs))
    (areaGeometric sideGeometric : Geometric.GeometricApproximation)
    (areaGeometric_original : areaGeometric = program.geometric)
    (sideGeometric_original : sideGeometric = RefinementProgram.geometricSum (Family.sidePrograms programs))
    (areaZero : Equivalence.NamedEquivalent area.name (CoherentNamed.Coherence.exact 0).name)
    (areaZeroOriginal : areaZero =
      (change.integrates identities partials_original curl curl_original family bounds models program program_original
        mapAdmitted mapData targetAdmitted targetData frames).zero_output_equivalent_ofObservations
          area areaGeometric area_original areaGeometric_original)
    (retained : Family.SourceComparison program programs)
    (_constructed : retained = Family.reciprocal_source_comparison_ofObservations family bounds models
      (change.integrates identities partials_original curl curl_original family bounds models program program_original
        mapAdmitted mapData targetAdmitted targetData frames)
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original) :
    source_zero change identities partials_original curl curl_original family bounds models program program_original
      (fun point inside => change.coordinates_defined (factor := factor)
        (mapData point inside) (targetAdmitted point inside))
      (fun point inside => (change.norm_positive (mapData point inside) (frames point inside)).ne')
      programs bottom right top left heads head_original area sides area_original sides_original
      areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      areaZero areaZeroOriginal retained _constructed = (by
      have fields : retained.area = area ∧ retained.sides = sides := by
        rewrite [_constructed]
        exact Family.reciprocal_source_comparison_ofObservations_outputs family bounds models _
          programs bottom right top left heads head_original area sides area_original sides_original
          areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      let areaZero := (change.integrates identities partials_original curl curl_original family bounds models
        program program_original mapAdmitted mapData targetAdmitted
          targetData frames).zero_output_equivalent_ofObservations
          area areaGeometric area_original areaGeometric_original
      let areaReading : Equivalence.NamedEquivalent retained.area.name area.name :=
        Eq.ndrec (motive := fun reading : CoherentNamed => Equivalence.NamedEquivalent retained.area.name reading.name)
          (Equivalence.NamedEquivalent.refl retained.area.name) fields.1
      let sideReading : Equivalence.NamedEquivalent sides.name retained.sides.name :=
        Eq.ndrec (motive := fun reading : CoherentNamed => Equivalence.NamedEquivalent sides.name reading.name)
          (Equivalence.NamedEquivalent.refl sides.name) fields.2.symm
      exact sideReading.trans (retained.comparison.symm.trans (areaReading.trans areaZero))) := by
  cases areaZeroOriginal
  rfl

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- A genuine frame correction has zero-integrand meaning on every retained rational region pullback.

The original family integrates the actual curl of its pulled-back form.
The signed pullback identity and the original frame-coordinate calculus
derive zero on the same region samples. Coordinate domains and nonzero
norm are required on the image; the region Jacobian may vanish, including
on collapsed boundary sides. All samples, residuals and request scales
remain those of the supplied original programme.
-/
theorem integrates_pullback_of_coordinates
    {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {parameter : Rational} {density : RationalFunction 2}
    {factorization : Field.DeterminantFactor.Factorization metric parameter density}
    {scaled : Scaled curvature factorization} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {pullback : Field.Pullback metric expressions}
    (change : FrameChange scaled pullback)
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) {scale : Rational} {program : CachedProgram}
    {region : RationalMap} (regionExpressions : RationalMap.Expressions region)
    {forms composed : VectorData (RationalFunction 2) 2}
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (composition : RationalMap.ComposedForm region forms composed)
    (regionDefined : ∀ point : Canonical, box.Contains point → region.Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ point : Canonical, box.Contains point → ∀ component,
      (forms.get component).Defined (Point.environment (region.eval ⟨point.re, point.im⟩)))
    (targetPartials : RationalMap.FirstDerivatives)
    (targetOriginal : ∀ direction component, (targetPartials.get direction).get component =
      (forms.get component).derivative direction)
    (sourcePartials : VectorData (RationalFunction 2) 2)
    (sourceFirst : sourcePartials.get 0 =
      ((RationalMap.pullbackForm regionExpressions composed).get 0).derivative 1)
    (sourceSecond : sourcePartials.get 1 =
      ((RationalMap.pullbackForm regionExpressions composed).get 1).derivative 0)
    (sourceCurl targetCurl : RationalFunction 2)
    (sourceCurlOriginal : sourceCurl = RationalFunction.sub (sourcePartials.get 1) (sourcePartials.get 0))
    (targetCurlOriginal : targetCurl = RationalFunction.sub
      ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0))
    (coordinates : ∀ point : Canonical, box.Contains point →
      change.coordinates.Defined (region.eval ⟨point.re, point.im⟩))
    (normNonzero : ∀ point : Canonical, box.Contains point →
      change.norm.eval (Point.environment (region.eval ⟨point.re, point.im⟩)) ≠ 0)
    (integrates : Family.Integrates family (fun point => sourceCurl.eval
      (fun component => if component.val = 0 then point.re else point.im)) scale program) :
    Family.Integrates family (fun _ => 0) scale program := by
  have pulled := integrates.pullbackForm regionExpressions composition regionDefined formDefined
    targetPartials targetOriginal sourcePartials sourceFirst sourceSecond sourceCurl targetCurl
    sourceCurlOriginal targetCurlOriginal
  refine ⟨pulled.nonnegative, pulled.scale_le, pulled.sample, ?_⟩
  intro depth point inside
  have zero := change.exterior_of_identity_of_coordinates forms identities
    (VectorData.cons ((targetPartials.get 1).get 0)
      (VectorData.cons ((targetPartials.get 0).get 1) VectorData.nil))
    (by
      constructor
      · change (targetPartials.get 1).get 0 = (forms.get 0).derivative 1
        exact targetOriginal 1 0
      · change (targetPartials.get 0).get 1 = (forms.get 1).derivative 0
        exact targetOriginal 0 1)
    targetCurl (by
      change targetCurl = RationalFunction.sub ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0)
      exact targetCurlOriginal)
    (region.eval ⟨point.re, point.im⟩) (coordinates point inside) (normNonzero point inside)
    (formDefined point inside)
  have paid := pulled.residual depth point inside
  rewrite [zero, Fraction.Field.zero_mul_direct] at paid
  exact paid

/-- A genuine chart pullback compares two independently retained area programmes with the same oriented physical
  boundary.

Actual boundary point and velocity readbacks identify the reference form.
The original local frame law derives its signed correction on each side.
That correction extends over the retained region, so quotient calculus and
the signed pullback identity derive zero curl for its original programme.
The complete side observations and the original Green comparison then
give the common-boundary bank. No boundary balance, zero-output certificate,
period or equality of area integrals is supplied.
-/
@[noinline] def source_of_pullback
    {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
    {targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity}
    (targetScaled : Scaled curvature targetFactorization)
    {map : RationalMap} {expressions : RationalMap.Expressions map} (pullback : Field.Pullback metric expressions)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceConnection : Connection.Expressions pullback.source sourcePartials}
    {sourceCurvature : Curvature.Expressions sourceConnection}
    {sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity}
    (sourceScaled : Scaled sourceCurvature sourceFactorization) (change : FrameChange targetScaled pullback)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (sourceCurves imageCurves : VectorData RationalCurve 4)
    (sourceDifferentials : DependentVector (fun side => (sourceCurves.get side).Differential))
    (imageDifferentials : DependentVector (fun side => (imageCurves.get side).Differential))
    (mapAdmitted : ∀ side time, 0 ≤ time → time ≤ 1 → expressions.Admitted (⟨((sourceCurves.get side).point time).re,
      ((sourceCurves.get side).point time).im⟩ : Point Rational))
    (mapData : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential expressions (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get side).point
        time).im⟩ : Point Rational) (mapAdmitted side time lower upper))
    (imagePoint : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      (⟨((imageCurves.get side).point time).re, ((imageCurves.get side).point time).im⟩ : Point Rational) =
        (mapData side time lower upper).image)
    (imageVelocity : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      (⟨((imageDifferentials.get side).tangent time).re, ((imageDifferentials.get side).tangent time).im⟩ :
        Point Rational) =
        Point.Vector.transform (mapData side time lower upper).jacobian
          (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ :
            Point Rational))
    (targetAdmitted : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      metric.Admitted (mapData side time lower upper).image)
    (targetData : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential metric (mapData side time lower upper).image (targetAdmitted side time lower upper))
    (targetRetained : ∀ side time lower upper, (targetData side time lower upper).expressions = metricPartials)
    (targetConnections : ∀ side time lower upper, Connection (targetData side time lower upper))
    (targetDifferentials : ∀ side time lower upper,
      Differential connection (targetData side time lower upper) (targetRetained side time lower upper)
        (targetConnections side time lower upper))
    (sourceAdmitted : ∀ side time (_lower : 0 ≤ time) (_upper : time ≤ 1),
      pullback.source.Admitted (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get side).point time).im⟩ :
        Point Rational))
    (sourceData : ∀ side time (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential pullback.source (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get side).point
        time).im⟩ : Point Rational) (sourceAdmitted side time lower upper))
    (sourceRetained : ∀ side time lower upper, (sourceData side time lower upper).expressions = sourcePartials)
    (sourceConnections : ∀ side time lower upper, Connection (sourceData side time lower upper))
    (sourceConnectionDifferentials : ∀ side time lower upper,
      Differential sourceConnection (sourceData side time lower upper) (sourceRetained side time lower upper)
        (sourceConnections side time lower upper))
    (parameterMaps : ∀ side time lower upper,
      Pair.ParameterMap Rational (targetData side time lower upper).form.determinant parameter)
    (mapFactors : ∀ side time lower upper, (parameterMaps side time lower upper).factor =
      targetDensity.eval (Point.environment (mapData side time lower upper).image))
    (frames : ∀ side time lower upper,
      Gram.Frame (targetData side time lower upper).form (parameterMaps side time lower upper) (⟨1, 0⟩ : Point
        Rational))
    (targetDefined : ∀ side time lower upper,
      targetDensity.Defined (Point.environment (mapData side time lower upper).image))
    (sourceDefined : ∀ side time (_lower : 0 ≤ time) (_upper : time ≤ 1),
      sourceDensity.Defined (Point.environment (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get
        side).point time).im⟩ : Point Rational)))
    (targetPositive : ∀ side time lower upper,
      0 < targetDensity.eval (Point.environment (mapData side time lower upper).image))
    (sourcePositive : ∀ side time (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < sourceDensity.eval (Point.environment (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get
        side).point time).im⟩ : Point Rational)))
    (orientationPositive : ∀ side time lower upper, 0 < orientation * (mapData side time lower upper).factor)
    {nativeArea : CachedProgram} {nativePrograms imagePrograms correctionPrograms : VectorData
      RefinementProgram 4}
    (native : Family.SourceComparison nativeArea nativePrograms)
    (imageOutput : CoherentNamed)
    (imageOriginal : imageOutput = RefinementProgram.outputSum (Family.sidePrograms imagePrograms))
    (nativeAdmission : ∀ side, (nativePrograms.get side).Admits (fun time =>
      ⟨RationalForm.value sourceScaled.forms (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get side).point
        time).im⟩ : Point Rational)
        (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ : Point
          Rational), 0⟩))
    (imageAdmission : ∀ side, (imagePrograms.get side).Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms (⟨((imageCurves.get side).point time).re,
        ((imageCurves.get side).point time).im⟩ : Point Rational)
        (⟨((imageDifferentials.get side).tangent time).re, ((imageDifferentials.get side).tangent time).im⟩ :
          Point Rational), 0⟩))
    (correctionAdmission : ∀ side, (correctionPrograms.get side).Admits (fun time =>
      ⟨(-orientation) * RationalForm.value change.forms (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get
        side).point time).im⟩ : Point Rational)
        (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ : Point
          Rational), 0⟩))
    (nativeObservations : ∀ side, (nativePrograms.get side).Observation)
    (imageObservations : ∀ side, (imagePrograms.get side).Observation)
    (correctionObservations : ∀ side, (correctionPrograms.get side).Observation)
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) {scale : Rational} {program : CachedProgram}
    {region : RationalMap} (regionExpressions : RationalMap.Expressions region)
    {forms composed : VectorData (RationalFunction 2) 2}
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (composition : RationalMap.ComposedForm region forms composed)
    (regionDefined : ∀ point : Canonical, box.Contains point → region.Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ point : Canonical, box.Contains point → ∀ component,
      (forms.get component).Defined (Point.environment (region.eval ⟨point.re, point.im⟩)))
    (formPartials : RationalMap.FirstDerivatives)
    (formOriginal : ∀ direction component, (formPartials.get direction).get component =
      (forms.get component).derivative direction)
    (pulledPartials : VectorData (RationalFunction 2) 2)
    (pulledFirst : pulledPartials.get 0 =
      ((RationalMap.pullbackForm regionExpressions composed).get 0).derivative 1)
    (pulledSecond : pulledPartials.get 1 =
      ((RationalMap.pullbackForm regionExpressions composed).get 1).derivative 0)
    (sourceCurl targetCurl : RationalFunction 2)
    (sourceCurlOriginal : sourceCurl = RationalFunction.sub (pulledPartials.get 1) (pulledPartials.get 0))
    (targetCurlOriginal : targetCurl = RationalFunction.sub ((formPartials.get 0).get 1) ((formPartials.get 1).get 0))
    (coordinates : ∀ point : Canonical, box.Contains point → change.coordinates.Defined (region.eval ⟨point.re,
      point.im⟩))
    (normNonzero : ∀ point : Canonical, box.Contains point →
      change.norm.eval (Point.environment (region.eval ⟨point.re, point.im⟩)) ≠ 0)
    (integrates : Family.Integrates family (fun point => sourceCurl.eval
      (fun component => if component.val = 0 then point.re else point.im)) scale program)
    (orientedProgram : CachedProgram)
    (orientedOriginal : orientedProgram = program.scale (⟨-orientation, 0⟩ : Canonical))
    (correction : Family.SourceComparison orientedProgram correctionPrograms)
    (correctionView : Geometric.GeometricApproximation)
    (correctionViewOriginal : correctionView = orientedProgram.geometric) :
    Family.SourceComparison nativeArea imagePrograms := by
  have correctionSquare : (-orientation) * (-orientation) = 1 := by
    have same : (-orientation) * (-orientation) = orientation * orientation := by ring1
    exact same.trans orientationSquare
  have correctionNonzero : -orientation ≠ 0 := by
    intro zero
    rewrite [zero, Fraction.Field.zero_mul_direct] at correctionSquare
    exact Fraction.Field.zero_ne_one correctionSquare
  have rawZero := change.integrates_pullback_of_coordinates family regionExpressions identities composition
    regionDefined formDefined formPartials formOriginal pulledPartials pulledFirst pulledSecond sourceCurl targetCurl
    sourceCurlOriginal targetCurlOriginal coordinates normNonzero integrates
  have signedZero := rawZero.scale (-orientation) correctionNonzero
  have zeroMeaning : Family.Integrates (family.scale (-orientation) correctionNonzero) (fun _ => 0)
      ((-orientation) * (-orientation) * scale) orientedProgram := by
    rewrite [orientedOriginal]
    refine ⟨signedZero.nonnegative, signedZero.scale_le, signedZero.sample, ?_⟩
    intro depth point inside
    have paid := signedZero.residual depth point inside
    change ((-orientation) * 0 - _) ^ 2 ≤ _ at paid
    rewrite [Fraction.Field.mul_zero_direct] at paid
    exact paid
  let areaZero := zeroMeaning.zero_output_equivalent_ofObservations correction.area correctionView
    correction.area_eq correctionViewOriginal
  let second := fun side time => (⟨RationalForm.value sourceScaled.forms (⟨((sourceCurves.get side).point time).re,
    ((sourceCurves.get side).point time).im⟩ : Point Rational)
    (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ : Point
      Rational), 0⟩ : Canonical)
  let first := fun side time => (⟨orientation * RationalForm.value targetScaled.forms
    (⟨((imageCurves.get side).point time).re, ((imageCurves.get side).point time).im⟩ : Point Rational)
      (⟨((imageDifferentials.get side).tangent time).re, ((imageDifferentials.get side).tangent time).im⟩ :
      Point Rational), 0⟩ : Canonical)
  let third := fun side time => (⟨(-orientation) * RationalForm.value change.forms (⟨((sourceCurves.get side).point
    time).re, ((sourceCurves.get side).point time).im⟩ : Point Rational)
    (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ : Point
      Rational), 0⟩ : Canonical)
  have coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time := by
    intro side time lower upper
    have actual := forms_pullback_value_of_maps (mapData := mapData side time lower upper) (pullback := pullback)
      (targetDifferential := targetDifferentials side time lower upper)
      (sourceDifferential := sourceConnectionDifferentials side time lower upper)
      (parameterMaps side time lower upper) (mapFactors side time lower upper) (frames side time lower upper)
      targetScaled sourceScaled change (targetDefined side time lower upper) (sourceDefined side time lower upper)
      (targetPositive side time lower upper) (sourcePositive side time lower upper)
      orientation orientationSquare (orientationPositive side time lower upper)
      (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ : Point
        Rational)
    dsimp only [first, second, third]
    apply Purelib.Data.Gaussian.Basic.ext
    · change orientation * RationalForm.value targetScaled.forms _ _ = _ + _
      rewrite [imagePoint side time lower upper, imageVelocity side time lower upper, actual]
      ring1
    · change (0 : Rational) = 0 + 0
      decide
  exact Family.SourceComparison.closedAdditionOfObservedIntegrates native first second third
    imageAdmission nativeAdmission correctionAdmission coefficients
    imageObservations nativeObservations correctionObservations imageOutput native.sides correction.sides
    imageOriginal native.sides_eq correction.sides_eq (family.scale (-orientation) correctionNonzero)
    ((-orientation) * (-orientation) * scale) orientedProgram zeroMeaning correction.area correction.area_eq
    correctionView correctionViewOriginal areaZero rfl correction

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
