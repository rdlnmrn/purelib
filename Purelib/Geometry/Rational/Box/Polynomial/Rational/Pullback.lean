module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Polynomial.Integral

/-!
# Original rational-box integration through rational maps

The actual rational map's composed one-form coefficients retain the supplied
first and second derivative banks. Their original local box program integrates
the target curl times the signed Jacobian by the genuine exterior identity.
Its four independent source programs remain the original physical boundary
occurrences consumed by the local Stokes comparison.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
variable {family : Family (box := box) horizontal vertical} {scale : Rational} {program : CachedProgram}
variable {map : RationalMap} {forms composed : VectorData (RationalFunction 2) 2}

/-- Adopt the same original local program as integration of the genuine target curl times signed map Jacobian.

No integration balance is an input. The actual rational-map chain/product
identity identifies the supplied source curl pointwise on the entire original
box. The original family, all samples and its actual residual payment are
retained unchanged under that derived geometric reading.
-/
theorem pullbackForm (expressions : Expressions map) (original : ComposedForm map forms composed)
    (mapDefined : ∀ point : Canonical, box.Contains point → map.Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ point : Canonical, box.Contains point → ∀ component,
      (forms.get component).Defined (Point.environment (map.eval ⟨point.re, point.im⟩)))
    (targetPartials : FirstDerivatives)
    (targetOriginal : ∀ direction component, (targetPartials.get direction).get component =
      (forms.get component).derivative direction)
    (sourcePartials : VectorData (RationalFunction 2) 2)
    (sourceFirst : sourcePartials.get 0 = ((RationalMap.pullbackForm expressions composed).get 0).derivative 1)
    (sourceSecond : sourcePartials.get 1 = ((RationalMap.pullbackForm expressions composed).get 1).derivative 0)
    (sourceCurl targetCurl : RationalFunction 2)
    (sourceCurl_eq : sourceCurl = RationalFunction.sub (sourcePartials.get 1) (sourcePartials.get 0))
    (targetCurl_eq : targetCurl = RationalFunction.sub
      ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0))
    (integrates : Integrates family (fun point => sourceCurl.eval
      (fun component => if component.val = 0 then point.re else point.im)) scale program) :
    Integrates family (fun point => targetCurl.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (fun component => if component.val = 0 then point.re else point.im))
      scale program := by
  refine ⟨integrates.nonnegative, integrates.scale_le, integrates.sample, ?_⟩
  intro depth point inside
  have identity := RationalMap.pullbackForm_curl_eval expressions original ⟨point.re, point.im⟩
    (mapDefined point inside) (formDefined point inside) targetPartials targetOriginal
    sourcePartials sourceFirst sourceSecond sourceCurl targetCurl sourceCurl_eq targetCurl_eq
  have paid := integrates.residual depth point inside
  change (sourceCurl.eval (Point.environment ⟨point.re, point.im⟩) - _) ^ 2 ≤ _ at paid
  rewrite [identity] at paid
  exact paid

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates
