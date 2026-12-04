module

import Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Seam
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Integration.Program.Gaussian.Admission

namespace TestPurelib.Geometry.Sphere.MetricIdentity

open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Atlas
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Occurrences (Occurrence)

/-- The pullback density certificate consumes the same original first physical overlap. -/
private theorem factor :
    Field.DeterminantFactor.Factorization Transition.pullback.source 1 Transition.sourceDensity :=
  Transition.source_factorization (Seam.originalPoint (0 : Occurrence) 0) (Seam.overlap (0 : Occurrence) 0)

/-- Cache the missing partial banks of the actual original pullback metric once. -/
private def partials := Field.Expressions.ofMetric Transition.pullback.source

/-- Cache the missing original connection expressions from those exact retained partials. -/
private def connections := Connection.Expressions.ofPartials partials

/-- Cache the missing original curvature expressions of that same original connection. -/
private def curvature := Curvature.Expressions.ofConnection connections

/-- Cache the original scaled connection from the actual pullback density and curvature. -/
private def scaled := Connection.Scaled.ofCurvature curvature factor

/-- The same retained map cache admits the actual pullback source at each original occurrence. -/
private theorem admission (index : Occurrence) (parameter : Rational) :
    Transition.pullback.source.Admitted (Seam.originalPoint index parameter) :=
  Transition.pullback.source_admitted (Seam.mapData index parameter)
    (metric_admitted (Seam.mapData index parameter).image)

/-- Each new point differential reads those same missing symbolic pullback partial caches. -/
private def data (index : Occurrence) (parameter : Rational) :=
  Field.Differential.ofPoint partials (Seam.originalPoint index parameter) (admission index parameter)

/-- The new differential retains the same supplied original partial owner. -/
private theorem retained (index : Occurrence) (parameter : Rational) :
    (data index parameter).expressions = partials := rfl

/-- The point connection consumes its actual retained original metric differential. -/
private def connection (index : Occurrence) (parameter : Rational) :=
  Connection.ofDifferential (data index parameter)

/-- The differentiated connection uses the same original symbolic and numeric caches. -/
private def derivative (index : Occurrence) (parameter : Rational) :=
  Connection.Differential.ofConnection connections (data index parameter) (retained index parameter)
    (connection index parameter)

/-- Independent original metric caches yield the same physical connection coefficient on the true seam.

The finite coefficient identities derive the first-jet correspondence.
The actual retained map and positive source density determine the common
scale; no programme, output or integrated source equality is supplied.
-/
private theorem coefficient (index : Occurrence) (parameter : Rational) (velocity : Point Rational) :
    RationalForm.value scaled.forms (Seam.originalPoint index parameter) velocity =
      RationalForm.value Atlas.scaled.forms (Seam.originalPoint index parameter) velocity := by
  apply Connection.Scaled.value_eq_of_identities (derivative index parameter)
    (Seam.sourceDerivative index parameter) scaled Atlas.scaled
    Transition.source_xx_identity Transition.source_xy_identity Transition.source_yy_identity
    (Transition.sourceDensity_defined _ (Seam.overlap index parameter))
    (density_defined _) _ (density_positive _) velocity
  rewrite [Transition.sourceDensity_value (Seam.mapData index parameter) (Seam.overlap index parameter)]
  exact density_positive _

/-- The original source programme admits the actual pullback connection without rebuilding its cells or head.

Both nominal metric owners and the original restored physical point and
velocity remain distinct. Only the new coefficient interpretation changes;
the same saved original programme and its allowances are retained.
-/
private theorem source_admitted (index : Occurrence) :
    (Seam.source index).Admits (fun parameter => (⟨RationalForm.value scaled.forms
      (Seam.originalPoint index parameter)
      (Source.velocity (Seam.differential index) (Occurrences.window index).1
        (Occurrences.window index).2 parameter), 0⟩ : Canonical)) := by
  rewrite [Seam.source_eq]
  have original := Source.connection_admission (Seam.differential index) Atlas.scaled
    (fun parameter => metric_admitted (Seam.originalPoint index parameter))
    (Seam.sourceData index) (Seam.sourceData_retained index) (Seam.sourceConnection index)
    (Seam.sourceDerivative index) (Seam.base_unit index) (Seam.singleton index) (Seam.admitted index)
  apply original.congr
  intro parameter _ _
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (coefficient index parameter _).symm

end TestPurelib.Geometry.Sphere.MetricIdentity
