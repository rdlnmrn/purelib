module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Permutation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original indexed curvature sources and finite physical sewing

The exact subtype keeps the supplied original local source-comparison bank.
Its additional invariant is the genuine pulled-curvature integration meaning
of those same area programs at their explicit per-cell residual scales.
Constructors derive that meaning from the
original coefficient identities, mapped derivative banks and paid coefficient
models. Ordered physical incidence and the existing source/frame controllers
then sew the actual retained observations without assuming their balance.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.List
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

variable {count : Nat}
variable {metrics : Fin count → Field} {metricPartials : ∀ index, Field.Expressions (metrics index)}
    {connections : ∀ index, Connection.Expressions (metrics index) (metricPartials index)}
    {curvatures : ∀ index, Curvature.Expressions (connections index)}
    {frameParameters : Fin count → Rational} {densities : Fin count → RationalFunction 2}
    {factors : ∀ index, Field.DeterminantFactor.Factorization (metrics index) (frameParameters index) (densities index)}
variable (scaled : ∀ index, Scaled (curvatures index) (factors index))
variable (boxes : Fin count → Box) (horizontal vertical : Fin count → Nat → Sparse Rational 2)
    (maps : Fin count → RationalMap) (expressions : ∀ index, RationalMap.Expressions (maps index))
    (families : ∀ index, Family (box := boxes index) (horizontal index) (vertical index))
    (boundsData : Fin count → VectorData (VectorData Rational 5) 2)
    (curlScales : Fin count → Rational)
    (areas : VectorData CachedProgram count) (programs : VectorData (VectorData RefinementProgram 4) count)

namespace Sources

/-- Every mapped cell retains the genuine curvature residual scale and payment of its same original area program. -/
@[expose] def Meaning : Prop := ∀ index, Family.Integrates (families index)
  (fun point => -(scaled index).curvatureCoefficient.eval
      (Point.environment ((maps index).eval ⟨point.re, point.im⟩)) *
    (expressions index).determinant.eval (fun component => if component.val = 0 then point.re else point.im))
  (curlScales index) (areas.get index)

end Sources

/-- A certified view retaining the original local source bank and genuine mapped-curvature meanings.

Only the same original bank is runtime data. All metric, chart, polynomial,
program, derivative and residual-scale owners remain dependent indices; no
source, map or atlas object is copied. This view does not assert global
physical coverage,
frame-period interpretation or an Euler identity.
-/
@[expose] def Sources :=
  { _original : Family.SourceComparison.Bank areas programs //
    Sources.Meaning scaled boxes horizontal vertical maps expressions families curlScales areas }

namespace Sources

variable {scaled boxes horizontal vertical maps expressions families boundsData curlScales areas programs}

/-- Read the same original comparison-bank pointer from its curvature-certified view. -/
@[expose] def bank
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs) :
    Family.SourceComparison.Bank areas programs := sources.val

/-- Each retained area program has its derived actual signed-curvature integrand and whole-box error payment. -/
theorem integrates
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (index : Fin count) : Family.Integrates (families index)
    (fun point => -(scaled index).curvatureCoefficient.eval
        (Point.environment ((maps index).eval ⟨point.re, point.im⟩)) *
      (expressions index).determinant.eval (fun component => if component.val = 0 then point.re else point.im))
    (curlScales index) (areas.get index) := sources.property index

section MetricIdentities

variable {nominalMetrics : Fin count → Field}
    {nominalPartials : ∀ index, Field.Expressions (nominalMetrics index)}
    {nominalConnections : ∀ index, Connection.Expressions (nominalMetrics index) (nominalPartials index)}
    {nominalCurvatures : ∀ index, Curvature.Expressions (nominalConnections index)}
    {nominalDensities : Fin count → RationalFunction 2}
    {nominalFactors : ∀ index, Field.DeterminantFactor.Factorization
      (nominalMetrics index) (frameParameters index) (nominalDensities index)}
    (nominalScaled : ∀ index, Scaled (nominalCurvatures index) (nominalFactors index))
    (xx : ∀ index, (metrics index).xx.Identity (nominalMetrics index).xx)
    (xy : ∀ index, (metrics index).xy.Identity (nominalMetrics index).xy)
    (yy : ∀ index, (metrics index).yy.Identity (nominalMetrics index).yy)
    (metricAdmitted : ∀ index (point : Canonical), (boxes index).Contains point →
      (metrics index).Admitted ((maps index).eval ⟨point.re, point.im⟩))
    (nominalAdmitted : ∀ index (point : Canonical), (boxes index).Contains point →
      (nominalMetrics index).Admitted ((maps index).eval ⟨point.re, point.im⟩))
    (values : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (connections index) ((maps index).eval ⟨point.re, point.im⟩)
        (metricAdmitted index point inside))
    (nominalValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (nominalConnections index) ((maps index).eval ⟨point.re, point.im⟩)
        (nominalAdmitted index point inside))
    (densityDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (densities index).Defined (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))
    (nominalDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (nominalDensities index).Defined (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))
    (densityPositive : ∀ index (point : Canonical), (boxes index).Contains point →
      0 < (densities index).eval (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))
    (nominalPositive : ∀ index (point : Canonical), (boxes index).Contains point →
      0 < (nominalDensities index).eval (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))

/-- Retain an original source bank under an independently supplied metric with identical rational coefficients.

Both original curvature chains are evaluated at the same mapped points.
The three coefficient identities and two positive determinant densities
identify their curvature coefficients, transporting the same program's
sample and residual payment. Maps, signed Jacobians, families, programs,
heads and comparison controllers remain unchanged; no nonzero map
Jacobian or integral identity is required.
-/
def of_metric_identities
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs) :
    Sources nominalScaled boxes horizontal vertical maps expressions families curlScales areas programs :=
  ⟨sources.bank, by
    intro index
    have original := sources.integrates index
    refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
    intro stage point inside
    have coefficient := curvature_eq_of_identities (scaled index) (nominalScaled index)
      (values index point inside).curvature (nominalValues index point inside).curvature
      (xx index) (xy index) (yy index) (densityDefined index point inside)
      (nominalDefined index point inside) (densityPositive index point inside)
      (nominalPositive index point inside)
    rewrite [← coefficient]
    exact original.residual stage point inside⟩

/-- Metric-identity transport returns the exact original source-comparison bank. -/
theorem of_metric_identities_bank
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs) :
    (of_metric_identities nominalScaled xx xy yy metricAdmitted nominalAdmitted values nominalValues
      densityDefined nominalDefined densityPositive nominalPositive sources).bank = sources.bank := by
  unfold of_metric_identities
  rfl

end MetricIdentities

section ChartComposition

variable {physicalMetrics : Fin count → Field}
    {physicalPartials : ∀ index, Field.Expressions (physicalMetrics index)}
    {physicalConnections : ∀ index, Connection.Expressions (physicalMetrics index) (physicalPartials index)}
    {physicalCurvatures : ∀ index, Curvature.Expressions (physicalConnections index)}
    {chartParameters : Fin count → Rational} {physicalDensities : Fin count → RationalFunction 2}
    {physicalFactors : ∀ index, Field.DeterminantFactor.Factorization
      (physicalMetrics index) (chartParameters index) (physicalDensities index)}
    (physicalScaled : ∀ index, Scaled (physicalCurvatures index) (physicalFactors index))
    {charts : Fin count → RationalMap} (chartPartials : ∀ index, RationalMap.Expressions (charts index))
    (pullbacks : ∀ index, Field.Pullback (physicalMetrics index) (chartPartials index))
    {localPartials : ∀ index, Field.Expressions (pullbacks index).source}
    {localConnections : ∀ index, Connection.Expressions (pullbacks index).source (localPartials index)}
    {localCurvatures : ∀ index, Curvature.Expressions (localConnections index)}
    {localDensities : Fin count → RationalFunction 2}
    {localFactors : ∀ index, Field.DeterminantFactor.Factorization
      (pullbacks index).source (chartParameters index) (localDensities index)}
    (localScaled : ∀ index, Scaled (localCurvatures index) (localFactors index))
    {regions composites : Fin count → RationalMap}
    (regionPartials : ∀ index, RationalMap.Expressions (regions index))
    (compositePartials : ∀ index, RationalMap.Expressions (composites index))
    (regionDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (regions index).Defined ⟨point.re, point.im⟩)
    (chartAdmitted : ∀ index (point : Canonical), (boxes index).Contains point →
      (chartPartials index).Admitted ((regions index).eval ⟨point.re, point.im⟩))
    (chartData : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      RationalMap.Differential (chartPartials index) ((regions index).eval ⟨point.re, point.im⟩)
        (chartAdmitted index point inside))
    (compositeDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (composites index).Defined ⟨point.re, point.im⟩)
    (compositeImage : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (composites index).eval ⟨point.re, point.im⟩ = (chartData index point inside).image)
    (compositeJacobian : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Matrix2.RationalFunctions.eval
        (Point.environment ⟨point.re, point.im⟩) (compositePartials index).jacobian =
      Matrix2.mul (chartData index point inside).jacobian
        (Matrix2.RationalFunctions.eval
          (Point.environment ⟨point.re, point.im⟩) (regionPartials index).jacobian))
    (third : ∀ index, RationalMap.ThirdDerivatives (chartPartials index))
    (thirdValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (third index).Values (chartData index point inside))
    (physicalAdmitted : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (physicalMetrics index).Admitted (chartData index point inside).image)
    (physicalValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (physicalConnections index) (chartData index point inside).image
        (physicalAdmitted index point inside))
    (localValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (localConnections index) ((regions index).eval ⟨point.re, point.im⟩)
        ((pullbacks index).source_admitted (chartData index point inside) (physicalAdmitted index point inside)))
    (physicalDefined : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (physicalDensities index).Defined (Point.environment (chartData index point inside).image))
    (localDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (localDensities index).Defined (Point.environment ((regions index).eval ⟨point.re, point.im⟩)))
    (physicalPositive : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      0 < (physicalDensities index).eval (Point.environment (chartData index point inside).image))
    (localPositive : ∀ index (point : Canonical), (boxes index).Contains point →
      0 < (localDensities index).eval (Point.environment ((regions index).eval ⟨point.re, point.im⟩)))
    (orientation : Fin count → Rational) (orientationSquare : ∀ index, orientation index * orientation index = 1)
    (orientationPositive : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      0 < orientation index * (chartData index point inside).factor)

include compositeDefined compositeImage compositeJacobian regionDefined chartData third thirdValues
  physicalValues localValues physicalDefined localDefined physicalPositive localPositive
  orientationSquare orientationPositive in
/-- Retain each original source program's payment through an invertible chart above its possibly collapsed region map.

The original local source bank remains the operand. Actual chart third
jets, both curvature chains and positive defined densities identify the
curvature area coefficient; the actual composite image and full formal Jacobian supply
its signed Jacobian. The original samples, residual scale and program
stay fixed. Orientation is retained in the integrand, so a reversing
chart does not acquire an unsigned target meaning.
-/
theorem integrates_chart
    (sources : Sources localScaled boxes horizontal vertical regions regionPartials families curlScales areas programs)
    (index : Fin count) : Family.Integrates (families index)
    (fun point => -(orientation index) * (physicalScaled index).curvatureCoefficient.eval
        (Point.environment ((composites index).eval ⟨point.re, point.im⟩)) *
      (compositePartials index).determinant.eval (fun component => if component.val = 0 then point.re else point.im))
    (curlScales index) (areas.get index) := by
  have original := sources.integrates index
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have curvature := pulledCurvature_of_chart
    (chartData index point inside) (pullbacks index) (third index) (thirdValues index point inside)
    (physicalValues index point inside).differential (localValues index point inside).differential
    (physicalScaled index) (localScaled index) (physicalDefined index point inside) (localDefined index point inside)
    (physicalPositive index point inside) (localPositive index point inside)
    (physicalValues index point inside).curvature (localValues index point inside).curvature
    (orientation index) (orientationSquare index) (orientationPositive index point inside)
    (regionPartials index) (compositePartials index)
    ⟨point.re, point.im⟩ rfl (regionDefined index point inside) (compositeDefined index point inside)
    (compositeImage index point inside) (compositeJacobian index point inside)
  have coefficient : -(orientation index) * (physicalScaled index).curvatureCoefficient.eval
      (Point.environment ((composites index).eval ⟨point.re, point.im⟩)) *
        (compositePartials index).determinant.eval
          (fun component => if component.val = 0 then point.re else point.im) =
      -(localScaled index).curvatureCoefficient.eval
        (Point.environment ((regions index).eval ⟨point.re, point.im⟩)) *
          (regionPartials index).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im) := by
    calc
      _ = -(orientation index * (physicalScaled index).pulledCurvature
          (composites index) (compositePartials index) ⟨point.re, point.im⟩) := by
        have sign (orientation value jacobian : Rational) :
            -orientation * value * jacobian = -(orientation * (value * jacobian)) := by ring1
        exact sign _ _ _
      _ = -((localScaled index).pulledCurvature (regions index) (regionPartials index) ⟨point.re, point.im⟩) :=
        congrArg (fun value : Rational => -value) curvature.symm
      _ = _ := by
        have sign (value jacobian : Rational) : -(value * jacobian) = -value * jacobian := by ring1
        exact sign _ _
  rewrite [coefficient]
  exact original.residual stage point inside

end ChartComposition

/-- The same retained area program has its actual orientation-normalized source-metric curvature meaning.

The target meaning is already derived by the original coefficient/model
constructor. Actual source and target curvature chains, retained third
map derivatives and genuine local density witnesses identify its signed
area coefficient. The original family, program, samples, residual scale
and positive-request payment remain unchanged. No output, coverage or
change-of-variables integral identity is supplied as a premise.
-/
theorem integrates_source
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (pullbacks : ∀ index, Field.Pullback (metrics index) (expressions index))
    (third : ∀ index, RationalMap.ThirdDerivatives (expressions index))
    (mapAdmitted : ∀ index (point : Canonical), (boxes index).Contains point →
      (expressions index).Admitted (⟨point.re, point.im⟩ : Point Rational))
    (mapData : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      RationalMap.Differential (expressions index) ⟨point.re, point.im⟩ (mapAdmitted index point inside))
    (thirdData : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (third index).Values (mapData index point inside))
    (targetAdmitted : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (metrics index).Admitted (mapData index point inside).image)
    (targetValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (connections index) (mapData index point inside).image (targetAdmitted index point inside))
    {sourcePartials : ∀ index, Field.Expressions (pullbacks index).source}
    {sourceConnections : ∀ index, Connection.Expressions (pullbacks index).source (sourcePartials index)}
    {sourceCurvatures : ∀ index, Curvature.Expressions (sourceConnections index)}
    {sourceDensities : Fin count → RationalFunction 2}
    {sourceFactors : ∀ index, Field.DeterminantFactor.Factorization
      (pullbacks index).source (frameParameters index) (sourceDensities index)}
    (sourceScaled : ∀ index, Scaled (sourceCurvatures index) (sourceFactors index))
    (sourceAdmitted : ∀ index (point : Canonical), (boxes index).Contains point →
      (pullbacks index).source.Admitted (⟨point.re, point.im⟩ : Point Rational))
    (sourceValues : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (sourceConnections index) ⟨point.re, point.im⟩ (sourceAdmitted index point inside))
    (targetDefined : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      (densities index).Defined (Point.environment (mapData index point inside).image))
    (sourceDefined : ∀ index (point : Canonical), (boxes index).Contains point →
      (sourceDensities index).Defined (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    (targetPositive : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      0 < (densities index).eval (Point.environment (mapData index point inside).image))
    (sourcePositive : ∀ index (point : Canonical), (boxes index).Contains point →
      0 < (sourceDensities index).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    (orientation : Fin count → Rational) (orientationSquare : ∀ index, orientation index * orientation index = 1)
    (orientationPositive : ∀ index (point : Canonical) (inside : (boxes index).Contains point),
      0 < orientation index * (mapData index point inside).factor)
    (index : Fin count) :
    Family.Integrates (families index)
      (fun point => -(orientation index) * (sourceScaled index).curvatureCoefficient.eval
        (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
      (curlScales index) (areas.get index) := by
  have original := sources.integrates index
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have curvature := curvature_pullback_of_positive (mapData index point inside) (pullbacks index)
    (third index) (thirdData index point inside)
    (targetValues index point inside).differential (sourceValues index point inside).differential
    (scaled index) (sourceScaled index) (targetDefined index point inside) (sourceDefined index point inside)
    (targetPositive index point inside) (sourcePositive index point inside)
    (targetValues index point inside).curvature (sourceValues index point inside).curvature
    (orientation index) (orientationSquare index) (orientationPositive index point inside)
  rewrite [(mapData index point inside).image_eq, (mapData index point inside).factor_original] at curvature
  have units : -(orientation index) * (sourceScaled index).curvatureCoefficient.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      -(scaled index).curvatureCoefficient.eval (Point.environment ((maps index).eval ⟨point.re, point.im⟩)) *
        (expressions index).determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
    rewrite [curvature]
    calc
      _ = -(orientation index * orientation index) *
          ((expressions index).determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
            (scaled index).curvatureCoefficient.eval
              (Point.environment ((maps index).eval ⟨point.re, point.im⟩))) := by ring1
      _ = _ := by rewrite [orientationSquare]; ring1
  rewrite [units]
  exact original.residual stage point inside

variable (forms composed pulled sourcePartials : Fin count → VectorData (RationalFunction 2) 2)
    (reciprocalParameters numerators : Fin count → VectorData (Sparse Rational 2) 2)
    (parameter_original : ∀ index component, (reciprocalParameters index).get component =
      RationalFunction.Reciprocal.parameter ((pulled index).get component) (((boundsData index).get component).get 1))
    (numerator_original : ∀ index component, (numerators index).get component =
      RationalFunction.Reciprocal.scaledNumerator ((pulled index).get component)
        (((boundsData index).get component).get 1))

variable (identities : ∀ index component, ((forms index).get component).Identity ((scaled index).forms.get component))
    (composed_original : ∀ index, ComposedForm (maps index) (forms index) (composed index))
    (pulled_original : ∀ index, pulled index = RationalMap.pullbackForm (expressions index) (composed index))
    (mapDefined : ∀ index point, (boxes index).Contains point → (maps index).Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ index point, (boxes index).Contains point → ∀ component,
      ((forms index).get component).Defined (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))

variable (targetPartials : Fin count → FirstDerivatives)
    (target_original : ∀ index direction component, ((targetPartials index).get direction).get component =
      ((forms index).get component).derivative direction)
    (sourceCurl targetCurl : Fin count → RationalFunction 2)
    (source_original : ∀ index, Family.CurlPartials (pulled index) (sourcePartials index))
    (sourceCurl_original : ∀ index, sourceCurl index = RationalFunction.sub
      ((sourcePartials index).get 1) ((sourcePartials index).get 0))
    (targetCurl_original : ∀ index, targetCurl index = RationalFunction.sub
      (((targetPartials index).get 0).get 1) (((targetPartials index).get 1).get 0))

variable (bounds : ∀ index, Family.ReciprocalBounds (boxes index) (pulled index) (boundsData index))
    (models : ∀ index, Family.ReciprocalModels (pulled index) (boundsData index)
      (reciprocalParameters index) (numerators index) (parameter_original index) (numerator_original index)
      (horizontal index) (vertical index))

variable (program_original : ∀ index, areas.get index = Family.program (families index)
      (Family.reciprocalProgramScale (boxes index) (boundsData index))
      (Family.reciprocalProgramScale_nonnegative (bounds index))
      (Family.reciprocal_coherent (families index) (bounds index) (models index)
        (source_original index) (sourceCurl index) (sourceCurl_original index)))

variable (metricAdmitted : ∀ (index : Fin count) (point : Canonical), (boxes index).Contains point →
      (metrics index).Admitted ((maps index).eval ⟨point.re, point.im⟩))

variable (densityDefined : ∀ (index : Fin count) (point : Canonical), (boxes index).Contains point →
      (densities index).Defined (Point.environment ((maps index).eval ⟨point.re, point.im⟩)))

variable (values : ∀ (index : Fin count) (point : Canonical) (inside : (boxes index).Contains point),
      Curvature.Values (connections index)
      ((maps index).eval ⟨point.re, point.im⟩) (metricAdmitted index point inside))

variable (bottom : ∀ index, ((programs.get index).get 0).Admits
      (Box.bottomCoefficient (boxes index) ((pulled index).get 0)))
    (right : ∀ index, ((programs.get index).get 1).Admits (Box.rightCoefficient (boxes index) ((pulled index).get 1)))
    (top : ∀ index, ((programs.get index).get 2).Admits (Box.topCoefficient (boxes index) ((pulled index).get 0)))
    (left : ∀ index, ((programs.get index).get 3).Admits (Box.leftCoefficient (boxes index) ((pulled index).get 1)))

variable (areaOutputs sideOutputs : VectorData CoherentNamed count)
    (area_original : ∀ index, areaOutputs.get index = (areas.get index).output)
    (side_original : ∀ index, sideOutputs.get index =
      RefinementProgram.outputSum (Family.sidePrograms (programs.get index)))

/-- Exact per-occurrence constructor provenance for an already retained original local bank.

The actual source comparison is constructed from genuine mapped coefficient
identities, reciprocal models, derivative/domain witnesses and independent
whole-side admissions. This is an erased cache equation, not a supplied
local integral or output-equivalence hypothesis.
-/
@[expose] def Construction (original : Family.SourceComparison.Bank areas programs) : Prop := ∀ index,
  original.get index = mapped_source_comparison (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (bounds index) (models index) (areas.get index) (program_original index)
    (metricAdmitted index) (densityDefined index) (values index)
    (programs.get index) (bottom index) (right index) (top index) (left index)
    (areaOutputs.get index) (sideOutputs.get index) (area_original index) (side_original index)

/-- Adopt the supplied original comparison bank and derive every mapped-curvature meaning internally.

Each local physical source law is tied to its actual constructor by the
per-entry provenance view. All curvature residuals and original request
payments follow from the same retained coefficient, map and metric banks;
no desired local or global Stokes relation is an input.
-/
@[expose] def ofMapped (original : Family.SourceComparison.Bank areas programs)
    (_construction : Construction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original original) :
    Sources scaled boxes horizontal vertical maps expressions families
      (fun index => Family.reciprocalCurlScale (boundsData index)) areas programs :=
  ⟨original, fun index => mapped_integrates (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (bounds index) (models index) (areas.get index) (program_original index)
    (metricAdmitted index) (densityDefined index) (values index)⟩

/-- The mapped source constructor retains the supplied complete comparison bank.

This readback uses the original constructor provenance without reducing
any of the retained local area or boundary programs.
-/
theorem ofMapped_bank (original : Family.SourceComparison.Bank areas programs)
    (constructed : Construction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original original) :
    (ofMapped forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original original constructed).bank = original := by
  rfl

/-- Adopt a genuinely derived changed boundary while retaining every unchanged local comparison literally.

The new entry is the original closed-addition construction from actual
coefficient admissions and finite reversed correction occurrences. All
other entries keep the supplied old comparison pointers through proof-only
program-index transport. The original area programs and their derived
curvature residuals and payments are unchanged.
-/
@[expose] def ofClosedAddition
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    {changedPrograms : VectorData (VectorData RefinementProgram 4) count} (index : Fin count)
    (next : Family.SourceComparison.Bank areas changedPrograms) (correction : VectorData RefinementProgram 4)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, ((changedPrograms.get index).get side).Admits (first side))
    (secondAdmitted : ∀ side, ((programs.get index).get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = ((changedPrograms.get index).get side).output)
    (secondHead : ∀ side, secondHeads.get side = ((programs.get index).get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (Family.sidePrograms (changedPrograms.get index)))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (Family.sidePrograms (programs.get index)))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (Family.sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition (changedPrograms.get index).get
      (programs.get index).get correction.get [0, 1, 2, 3])
    (_additionOriginal : Family.SourceComparison.AdditionConstruction first second third
      firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    (pairs : List (Fin 4 × Fin 4))
    (inventory : List.Perm [0, 1, 2, 3] (pairs.flatMap (fun pair => [pair.1, pair.2])))
    (reversed : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 → third pair.2 time = -third pair.1 (1 - time))
    (_changedOriginal : next.get index = Family.SourceComparison.closedAddition (sources.bank.get index)
      first second third firstAdmitted secondAdmitted thirdAdmitted coefficients
      firstHeads secondHeads thirdHeads firstHead secondHead thirdHead firstOutput secondOutput thirdOutput
      firstOriginal secondOriginal thirdOriginal addition _additionOriginal pairs inventory reversed)
    (unchangedPrograms : ∀ other, other ≠ index → programs.get other = changedPrograms.get other)
    (_unchangedEntries : ∀ other different, next.get other =
      Eq.ndrec (motive := fun entries => Family.SourceComparison (areas.get other) entries)
        (sources.bank.get other) (unchangedPrograms other different)) :
    Sources scaled boxes horizontal vertical maps expressions families curlScales areas changedPrograms :=
  ⟨next, sources.property⟩

/-- Adopt the exact retained four-head closed-correction controller in one original source-bank entry.

The changed entry is certified by the original source addition and actual
four-head zero/removal construction, including genuine finite zero samples
and reversed coefficient admissions. Unchanged entries retain their same
original cache pointers; all area programs and derived curvature meanings
remain exact. No new correction controller is substituted.
-/
@[expose] def ofClosedCache
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    {changedPrograms : VectorData (VectorData RefinementProgram 4) count} (index : Fin count)
    (next : Family.SourceComparison.Bank areas changedPrograms) (correction : VectorData RefinementProgram 4)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, ((changedPrograms.get index).get side).Admits (first side))
    (secondAdmitted : ∀ side, ((programs.get index).get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = ((changedPrograms.get index).get side).output)
    (secondHead : ∀ side, secondHeads.get side = ((programs.get index).get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (Family.sidePrograms (changedPrograms.get index)))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (Family.sidePrograms (programs.get index)))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (Family.sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition (changedPrograms.get index).get
      (programs.get index).get correction.get [0, 1, 2, 3])
    (_additionOriginal : Family.SourceComparison.AdditionConstruction first second third
      firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    (samples : ∀ stage, ((correction.get 0).model stage).integralSample = 0)
    (reversed : ∀ time, 0 ≤ time → time ≤ 1 → third 3 time = -third 1 (1 - time))
    (zeroReading : Equivalence.NamedEquivalent (thirdHeads.get 0).name (CoherentNamed.Coherence.exact 0).name)
    (zeroOriginal : Family.SourceComparison.ZeroConstruction (correction.get 0) (thirdHeads.get 0)
      (thirdHead 0) samples zeroReading)
    (reverseReading : Equivalence.NamedEquivalent (CoherentNamed.add (thirdHeads.get 1) (thirdHeads.get 3)).name
      (CoherentNamed.Coherence.exact 0).name)
    (reverseOriginal : reverseReading = (thirdAdmitted 1).reverse_output_zero_ofOutputs (thirdAdmitted 3)
      reversed (thirdHeads.get 1) (thirdHeads.get 3) (thirdHead 1) (thirdHead 3))
    (correctionOriginal : thirdOutput = Coherent.Additive.Sum.sumList
      [thirdHeads.get 0, thirdHeads.get 1, thirdHeads.get 0, thirdHeads.get 3])
    (cancelled : Equivalence.NamedEquivalent thirdOutput.name (CoherentNamed.Coherence.exact 0).name)
    (_cancelledOriginal : cancelled = Family.SourceComparison.fourSideCancellation
      third thirdAdmitted thirdHeads thirdHead samples
      reversed zeroReading zeroOriginal reverseReading reverseOriginal thirdOutput correctionOriginal)
    (_changedOriginal : next.get index = Family.SourceComparison.closedAdditionOfCache (sources.bank.get index)
      first second third firstAdmitted secondAdmitted thirdAdmitted coefficients
      firstHeads secondHeads thirdHeads firstHead secondHead thirdHead firstOutput secondOutput thirdOutput
      firstOriginal secondOriginal thirdOriginal addition _additionOriginal samples reversed zeroReading zeroOriginal
      reverseReading reverseOriginal correctionOriginal cancelled _cancelledOriginal)
    (unchangedPrograms : ∀ other, other ≠ index → programs.get other = changedPrograms.get other)
    (_unchangedEntries : ∀ other different, next.get other =
      Eq.ndrec (motive := fun entries => Family.SourceComparison (areas.get other) entries)
        (sources.bank.get other) (unchangedPrograms other different)) :
    Sources scaled boxes horizontal vertical maps expressions families curlScales areas changedPrograms :=
  ⟨next, sources.property⟩

/-- Retain an indexed curvature bank after a genuine whole-box correction-source interpretation.

The changed entry is constructed from independently paid zero-integrand
meaning and its original finite source comparison, with the same admitted
addition, head observations and whole folds. All other entries retain their
actual original pointers; every original curvature area and residual/payment
witness is unchanged. No closed-output or global balance equation is input.
-/
@[expose] def ofClosedIntegrates
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    {changedPrograms : VectorData (VectorData RefinementProgram 4) count} (index : Fin count)
    (next : Family.SourceComparison.Bank areas changedPrograms) (correction : VectorData RefinementProgram 4)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, ((changedPrograms.get index).get side).Admits (first side))
    (secondAdmitted : ∀ side, ((programs.get index).get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = ((changedPrograms.get index).get side).output)
    (secondHead : ∀ side, secondHeads.get side = ((programs.get index).get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (Family.sidePrograms (changedPrograms.get index)))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (Family.sidePrograms (programs.get index)))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (Family.sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition (changedPrograms.get index).get
      (programs.get index).get correction.get [0, 1, 2, 3])
    (_additionOriginal : Family.SourceComparison.AdditionConstruction first second third
      firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    {correctionBox : Box} {correctionHorizontal correctionVertical : Nat → Sparse Rational 2}
    (correctionFamily : Family (box := correctionBox) correctionHorizontal correctionVertical)
    (correctionScale : Rational) (correctionProgram : CachedProgram)
    (correctionMeaning : Family.Integrates correctionFamily (fun _ => 0) correctionScale correctionProgram)
    (correctionArea : CoherentNamed) (correctionAreaOriginal : correctionArea = correctionProgram.output)
    (correctionGeometric : Geometric.GeometricApproximation)
    (correctionGeometricOriginal : correctionGeometric = correctionProgram.geometric)
    (correctionComparison : Family.SourceComparison correctionProgram correction)
    (_changedOriginal : next.get index = Family.SourceComparison.closedAdditionOfIntegrates (sources.bank.get index)
      first second third firstAdmitted secondAdmitted thirdAdmitted coefficients
      firstHeads secondHeads thirdHeads firstHead secondHead thirdHead firstOutput secondOutput thirdOutput
      firstOriginal secondOriginal thirdOriginal addition _additionOriginal correctionFamily correctionScale
      correctionProgram correctionMeaning correctionArea correctionAreaOriginal
      correctionGeometric correctionGeometricOriginal correctionComparison)
    (unchangedPrograms : ∀ other, other ≠ index → programs.get other = changedPrograms.get other)
    (_unchangedEntries : ∀ other different, next.get other =
      Eq.ndrec (motive := fun entries => Family.SourceComparison (areas.get other) entries)
        (sources.bank.get other) (unchangedPrograms other different)) :
    Sources scaled boxes horizontal vertical maps expressions families curlScales areas changedPrograms :=
  ⟨next, sources.property⟩

/-- Sew the original common-frame sources with their derived mapped-curvature meanings.

The supplied local bank was admitted through genuine mapped metric and
coefficient constructors. Its original sum cache, physical reverse seams,
whole-cell form admissions and boundary addition derive the operational
curvature/boundary cancellation. The corner and ordinary tangent words
remain explicit; no balance, winding, period or Euler equation is supplied.
-/
def assemble {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count) {indices : List (Fin count)}
    (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observation_eq : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (outer : List (Fin count × Fin 4)) (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    {geodesicPrograms ordinaryPrograms : (Fin count × Fin 4) → RefinementProgram}
    (boundary : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms
      (Family.SourceComparison.occurrenceProgram programs) outer)
    (positive corners source target : CoherentNamed) (positive_eq : positive = CoherentNamed.neg retained.area)
    (source_eq : source = CoherentNamed.add (CoherentNamed.add positive boundary.first) corners)
    (target_eq : target = CoherentNamed.add boundary.second corners) :
    Equivalence.NamedEquivalent source.name target.name :=
  Geodesic.Source.assemble cells retained forms curves differentials admitted observations observation_eq
    outer pairs incidence opposite boundary positive corners source target positive_eq source_eq target_eq

/-- Sew curvature-certified chart sources while keeping both actual signed frame-charge inventories.

Each changed local boundary is admitted through the original source
transformation constructor. Genuine frame-source additions, independently
admitted common physical sides and their actual reverse incidence give the
outer-minus-full angular charge. Neither that charge nor a desired output,
period or Euler balance is an input.
-/
def assemble_frame {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count) {indices : List (Fin count)}
    (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (commonForms : (Fin count × Fin 4) → VectorData (RationalFunction 2) 2)
    (commonCurves : (Fin count × Fin 4) → RationalCurve)
    (commonDifferentials : ∀ occurrence, (commonCurves occurrence).Differential)
    (_commonDefined : ∀ occurrence time, 0 ≤ time → time ≤ 1 →
      (commonCurves occurrence).denominatorAt time ≠ 0)
    {commonPrograms angularPrograms : (Fin count × Fin 4) → RefinementProgram}
    (commonAdmitted : ∀ occurrence, (commonPrograms occurrence).Admits
      (RationalForm.coefficient (commonForms occurrence) (commonCurves occurrence)
        (commonDifferentials occurrence)))
    (commonObservations : (Fin count × Fin 4) → CoherentNamed)
    (commonOriginal : ∀ occurrence, commonObservations occurrence = (commonPrograms occurrence).output)
    (outer : List (Fin count × Fin 4)) (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs,
      (cells.get pair.2.1).boundaryEdge pair.2.2 = ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse ∧
        Scaled.FrameChange.Source.Opposite commonForms commonCurves commonDifferentials pair.1 pair.2)
    (fullFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      commonPrograms angularPrograms (Family.SourceComparison.occurrences cells indices))
    (outerFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      commonPrograms angularPrograms outer)
    {geodesicPrograms ordinaryPrograms : (Fin count × Fin 4) → RefinementProgram}
    (boundary : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms
      (Family.SourceComparison.occurrenceProgram programs) outer)
    (positive corners source target : CoherentNamed) (positive_eq : positive = CoherentNamed.neg retained.area)
    (source_eq : source = CoherentNamed.add (CoherentNamed.add positive boundary.first) corners)
    (target_eq : target = CoherentNamed.add (CoherentNamed.add boundary.second corners)
      (CoherentNamed.add outerFrame.third (CoherentNamed.neg fullFrame.third))) :
    Equivalence.NamedEquivalent source.name target.name :=
  Geodesic.Source.assemble_frame cells retained commonForms commonCurves commonDifferentials _commonDefined
    commonAdmitted commonObservations commonOriginal outer pairs incidence opposite fullFrame outerFrame
    boundary positive corners source target positive_eq source_eq target_eq

variable (heads : VectorData (VectorData CoherentNamed 4) count)
    (head_original : ∀ index side, (heads.get index).get side = ((programs.get index).get side).output)
    (areaGeometric sideGeometric : VectorData GeometricApproximation count)
    (areaGeometric_original : ∀ index, areaGeometric.get index = (areas.get index).geometric)
    (sideGeometric_original : ∀ index, sideGeometric.get index =
      RefinementProgram.geometricSum (Family.sidePrograms (programs.get index)))

/-- Exact original observed-factory provenance for a supplied mapped-curvature comparison bank.

The per-cell equations identify actual completed comparisons, including
all retained heads, output folds and geometric folds. They supply no
curvature or desired source equality; the original coefficient, derivative,
domain and reciprocal-model witnesses derive the integration meanings.
-/
@[expose] def ObservationConstruction (original : Family.SourceComparison.Bank areas programs) : Prop := ∀ index,
  original.get index = mapped_source_comparison_ofObservations (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (bounds index) (models index) (areas.get index) (program_original index)
    (metricAdmitted index) (densityDefined index) (values index)
    (programs.get index) (bottom index) (right index) (top index) (left index)
    (heads.get index) (head_original index)
    (areaOutputs.get index) (sideOutputs.get index) (area_original index) (side_original index)
    (areaGeometric.get index) (sideGeometric.get index)
    (areaGeometric_original index) (sideGeometric_original index)

/-- Certify the same completed observed source bank by its genuinely derived mapped-curvature meanings.

The supplied original bank remains the only runtime value. Actual observed
factory equations retain every programme, local comparison and whole cache;
original coefficient identities and finite model bounds derive the signed
curvature residual and request payment without rebuilding observations.
-/
def ofMappedOfObservations (original : Family.SourceComparison.Bank areas programs)
    (_construction : ObservationConstruction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original heads head_original areaGeometric sideGeometric
      areaGeometric_original sideGeometric_original original) :
    Sources scaled boxes horizontal vertical maps expressions families
      (fun index => Family.reciprocalCurlScale (boundsData index)) areas programs :=
  ⟨original, fun index => mapped_integrates (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (bounds index) (models index) (areas.get index) (program_original index)
    (metricAdmitted index) (densityDefined index) (values index)⟩

/-- The observed source certifier returns the exact supplied complete original comparison-bank pointer. -/
theorem ofMappedOfObservations_bank (original : Family.SourceComparison.Bank areas programs)
    (constructed : ObservationConstruction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original heads head_original areaGeometric sideGeometric
      areaGeometric_original sideGeometric_original original) :
    (ofMappedOfObservations forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models program_original metricAdmitted densityDefined values bottom right top left areaOutputs sideOutputs
      area_original side_original heads head_original areaGeometric sideGeometric
      areaGeometric_original sideGeometric_original original constructed).bank = original := by
  rfl

section PhysicalCurves

variable (curves : Fin count → Fin 4 → RationalCurve)
    (differentials : ∀ index side, (curves index side).Differential)
    (points : Fin count → Fin 4 → Rational → Point Rational)
    (velocities : Fin count → Fin 4 → Point Rational)
    (pointOriginal : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (⟨(points index side time).x, (points index side time).y⟩ : Canonical) =
        Affine.line (Corners.sideStart (boxes index) side)
          (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time)
    (velocityOriginal : ∀ index side, (⟨(velocities index side).x, (velocities index side).y⟩ : Canonical) =
      Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side)
    (inside : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (boxes index).Contains ⟨(points index side time).x, (points index side time).y⟩)
    (positions : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (curves index side).point time =
        (⟨((maps index).eval (points index side time)).x,
          ((maps index).eval (points index side time)).y⟩ : Canonical))
    (tangents : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (differentials index side).tangent time =
        let actual := Point.Vector.transform
          (Matrix2.RationalFunctions.eval (Point.environment (points index side time))
            (expressions index).jacobian) (velocities index side)
        (⟨actual.x, actual.y⟩ : Canonical))
    (admitted : ∀ index side, ((programs.get index).get side).Admits
      (RationalForm.coefficient (forms index) (curves index side) (differentials index side)))
    (sourceMeanings : ∀ index, Family.Integrates (families index)
      (fun point => (sourceCurl index).eval
        (fun component => if component.val = 0 then point.re else point.im))
      (curlScales index) (areas.get index))

/-- Exact physical-curve factory equations retain each original observed local comparison.

All four curve and differential owners, signed side equations, programme
admissions and whole observations remain inputs to the original factory.
The source-curl certificates keep their actual per-cell residual scales;
no curvature or Stokes comparison is supplied as an assumption.
-/
@[expose] def CurveConstruction (original : Family.SourceComparison.Bank areas programs) : Prop := ∀ index,
  original.get index = mapped_source_comparison_ofCurves (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (bounds index) (models index) (areas.get index)
    (metricAdmitted index) (densityDefined index) (values index)
    (curves index) (differentials index) (points index) (velocities index)
    (pointOriginal index) (velocityOriginal index) (inside index) (positions index) (tangents index)
    (programs.get index) (admitted index) (sourceMeanings index)
    (heads.get index) (head_original index)
    (areaOutputs.get index) (sideOutputs.get index) (area_original index) (side_original index)
    (areaGeometric.get index) (sideGeometric.get index)
    (areaGeometric_original index) (sideGeometric_original index)

/-- Certify the same original physical-curve source bank at its actual per-cell curl scales.

Concrete source-curl samples and residuals, actual chart/form/metric jets,
whole-domain evidence and image-curve geometry derive the curvature
meanings. The retained factory equations preserve all original comparison
values, programmes, heads and observations without replaying a bank.
-/
def ofMappedOfCurves (original : Family.SourceComparison.Bank areas programs)
    (_construction : CurveConstruction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings original) :
    Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs :=
  ⟨original, fun index => mapped_integrates_ofCurl (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (areas.get index) (metricAdmitted index) (densityDefined index) (values index)
    (sourceMeanings index)⟩

/-- Physical-curve certification returns the exact complete original comparison-bank value. -/
theorem ofMappedOfCurves_bank (original : Family.SourceComparison.Bank areas programs)
    (constructed : CurveConstruction forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings original) :
    (ofMappedOfCurves forms composed pulled sourcePartials reciprocalParameters numerators
      parameter_original numerator_original identities composed_original pulled_original mapDefined formDefined
      targetPartials target_original sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      bounds models metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings original constructed).bank = original := by
  rfl

section PolynomialModels

omit bounds models

variable (horizontalScales verticalScales : Fin count → Rational)
    (horizontalNonnegative : ∀ index, 0 ≤ horizontalScales index)
    (verticalNonnegative : ∀ index, 0 ≤ verticalScales index)
    (horizontalError : ∀ index stage (point : Canonical), (boxes index).Contains point →
      (((pulled index).get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal index stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius (horizontalScales index) stage)
    (verticalError : ∀ index stage (point : Canonical), (boxes index).Contains point →
      (((pulled index).get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical index stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius (verticalScales index) stage)

/-- Exact polynomial-model factory equations retain each original physical-curve comparison.

Actual whole-box coefficient errors and source-curl certificates supply
the original comparison factory. The saved curves, differentials, heads,
geometric observations and completed bank remain its indexed operands.
-/
@[expose] def ModelCurveConstruction (original : Family.SourceComparison.Bank areas programs) : Prop := ∀ index,
  original.get index = mapped_source_comparison_ofModelCurves (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (areas.get index) (metricAdmitted index) (densityDefined index) (values index)
    (curves index) (differentials index) (points index) (velocities index)
    (pointOriginal index) (velocityOriginal index) (inside index) (positions index) (tangents index)
    (programs.get index) (admitted index)
    (horizontalScales index) (verticalScales index) (horizontalNonnegative index) (verticalNonnegative index)
    (horizontalError index) (verticalError index) (sourceMeanings index)
    (heads.get index) (head_original index)
    (areaOutputs.get index) (sideOutputs.get index) (area_original index) (side_original index)
    (areaGeometric.get index) (sideGeometric.get index)
    (areaGeometric_original index) (sideGeometric_original index)

/-- Certify an original indexed bank through its genuine physical polynomial-model comparisons.

The coefficient-error witnesses justify each retained comparison. Actual
source-curl samples, residual scales and chart/metric jets derive curvature
meaning while the complete bank is adopted without recomputation.
-/
def ofMappedOfModelCurves (original : Family.SourceComparison.Bank areas programs)
    (_construction : ModelCurveConstruction forms composed pulled sourcePartials
      identities composed_original pulled_original mapDefined formDefined targetPartials target_original
      sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings horizontalScales verticalScales horizontalNonnegative verticalNonnegative
      horizontalError verticalError original) :
    Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs :=
  ⟨original, fun index => mapped_integrates_ofCurl (scaled index) (expressions index) (identities index)
    (composed_original index) (pulled_original index) (mapDefined index) (formDefined index)
    (targetPartials index) (target_original index) (sourceCurl index) (targetCurl index)
    (source_original index) (sourceCurl_original index) (targetCurl_original index)
    (families index) (areas.get index) (metricAdmitted index) (densityDefined index) (values index)
    (sourceMeanings index)⟩

/-- Polynomial-model certification returns the exact complete supplied comparison-bank value. -/
theorem ofMappedOfModelCurves_bank (original : Family.SourceComparison.Bank areas programs)
    (constructed : ModelCurveConstruction forms composed pulled sourcePartials
      identities composed_original pulled_original mapDefined formDefined targetPartials target_original
      sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings horizontalScales verticalScales horizontalNonnegative verticalNonnegative
      horizontalError verticalError original) :
    (ofMappedOfModelCurves forms composed pulled sourcePartials
      identities composed_original pulled_original mapDefined formDefined targetPartials target_original
      sourceCurl targetCurl source_original sourceCurl_original targetCurl_original
      metricAdmitted densityDefined values areaOutputs sideOutputs area_original side_original
      heads head_original areaGeometric sideGeometric areaGeometric_original sideGeometric_original
      curves differentials points velocities pointOriginal velocityOriginal inside positions tangents admitted
      sourceMeanings horizontalScales verticalScales horizontalNonnegative verticalNonnegative
      horizontalError verticalError original constructed).bank = original := by
  rfl

end PolynomialModels

end PhysicalCurves

section

/-- Full mapped-side point and tangent provenance of an original physical transport curve.

Every unit parameter retains a true source point on the signed box side,
its actual side velocity, map domain and full Jacobian image. This relates
the original curve and differential to the same filling map throughout the
side, rather than only identifying their endpoints.
-/
@[expose] def TransportGeometry (index : Fin count) (side : Fin 4)
    {curve : RationalCurve} (differential : curve.Differential) : Prop :=
  ∀ time : Rational, 0 ≤ time → time ≤ 1 → ∃ point velocity : Point Rational,
    (maps index).Defined point ∧
    (⟨point.x, point.y⟩ : Canonical) = Affine.line (Corners.sideStart (boxes index) side)
      (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time ∧
    (⟨velocity.x, velocity.y⟩ : Canonical) =
      Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side ∧
    curve.point time = (⟨((maps index).eval point).x, ((maps index).eval point).y⟩ : Canonical) ∧
    differential.tangent time =
      (⟨(Point.Vector.transform
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions index).jacobian) velocity).x,
        (Point.Vector.transform
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions index).jacobian) velocity).y⟩ :
        Canonical)

/-- Derive mapped-side transport geometry from the original physical-curve witnesses.

The source point and signed velocity are exactly those used by the physical
curve factory. Whole-side box membership supplies the map domain, and the
supplied position and tangent laws retain the full Jacobian image.
-/
theorem TransportGeometry.ofCurves
    (curves : Fin count → Fin 4 → RationalCurve)
    (differentials : ∀ index side, (curves index side).Differential)
    (points : Fin count → Fin 4 → Rational → Point Rational)
    (velocities : Fin count → Fin 4 → Point Rational)
    (pointOriginal : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (⟨(points index side time).x, (points index side time).y⟩ : Canonical) =
        Affine.line (Corners.sideStart (boxes index) side)
          (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time)
    (velocityOriginal : ∀ index side, (⟨(velocities index side).x, (velocities index side).y⟩ : Canonical) =
      Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side)
    (inside : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (boxes index).Contains ⟨(points index side time).x, (points index side time).y⟩)
    (mapDefined : ∀ index point, (boxes index).Contains point → (maps index).Defined ⟨point.re, point.im⟩)
    (positions : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (curves index side).point time =
        (⟨((maps index).eval (points index side time)).x,
          ((maps index).eval (points index side time)).y⟩ : Canonical))
    (tangents : ∀ index side time, 0 ≤ time → time ≤ 1 →
      (differentials index side).tangent time =
        let actual := Point.Vector.transform
          (Matrix2.RationalFunctions.eval (Point.environment (points index side time))
            (expressions index).jacobian) (velocities index side)
        (⟨actual.x, actual.y⟩ : Canonical))
    (index : Fin count) (side : Fin 4) :
    TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      index side (differentials index side) := by
  intro time lower upper
  exact ⟨points index side time, velocities index side,
    mapDefined index _ (inside index side time lower upper), pointOriginal index side time lower upper,
    velocityOriginal index side, positions index side time lower upper, tangents index side time lower upper⟩

/-- The original mapped-side geometry survives conversion to its actual horizontal word curve.

The original prepared curve and differential, mapped box side, first-partial
bank and converted horizontal realization remain supplied owners. The
original denominator domain and the pointwise curve/tangent laws transport
the same source point, signed side velocity and full Jacobian image at every
unit parameter; no endpoint equality is used.
-/
theorem TransportGeometry.ofHorizontal {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop)
    (horizontal : RationalMap.Horizontal (prepared.rationalMap 0) 0)
    (differential : horizontal.curve.Differential) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap 0) partials)
    (index : Fin count) (side : Fin 4)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (original : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      index side prepared.differential) :
    TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      index side differential := by
  intro time lower upper
  obtain ⟨point, velocity, domain, pointOriginal, velocityOriginal, image, tangent⟩ := original time lower upper
  have same := prepared.horizontal_original horizontal differential partials equations time (defined time lower upper)
  exact ⟨point, velocity, domain, pointOriginal, velocityOriginal, same.2.1.trans image, same.2.2.trans tangent⟩

/-- The converted word base reads the original region map at the same computed side point.

The original denominator and full mapped-side geometry identify the
actual source point at every unit parameter. The box, region map, curve
and differential remain the original owners; no endpoint-only equality is used.
-/
theorem TransportGeometry.base_eval {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (index : Fin count) (side : Fin 4)
    (original : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      index side prepared.differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (defined : curve.denominatorAt time ≠ 0) :
    let sample := Affine.line (Corners.sideStart (boxes index) side)
      (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time
    (prepared.rationalMap 0).eval ⟨time, 0⟩ = (maps index).eval ⟨sample.re, sample.im⟩ := by
  dsimp only
  obtain ⟨point, velocity, domain, onSide, sideVelocity, image, tangent⟩ := original time lower upper
  have actual := prepared.rationalMap_eval 0 ⟨time, 0⟩ defined
  rewrite [Point.environment_zero] at actual
  have location : point = ⟨(Affine.line (Corners.sideStart (boxes index) side)
      (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time).re,
      (Affine.line (Corners.sideStart (boxes index) side)
        (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time).im⟩ :=
    Point.ext (congrArg Canonical.re onSide) (congrArg Canonical.im onSide)
  rewrite [image] at actual
  exact actual.trans (congrArg (maps index).eval location)

/-- Full Jacobian collapse of a signed side in the same retained filling map.

The condition keeps every source point and actual side velocity. A closed
nonconstant curve is not collapsed by equality of its endpoint values.
-/
@[expose] def CollapsedGeometry (index : Fin count) (side : Fin 4) : Prop :=
  ∀ time : Rational, 0 ≤ time → time ≤ 1 → ∃ point velocity : Point Rational,
    (maps index).Defined point ∧
    (⟨point.x, point.y⟩ : Canonical) = Affine.line (Corners.sideStart (boxes index) side)
      (Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side) time ∧
    (⟨velocity.x, velocity.y⟩ : Canonical) =
      Corners.sideFinish (boxes index) side - Corners.sideStart (boxes index) side ∧
    Point.Vector.transform
      (Matrix2.RationalFunctions.eval (Point.environment point) (expressions index).jacobian) velocity = ⟨0, 0⟩

/-- Exact physical transport or collapsed-source provenance of an original side comparison.

Active occurrences retain the full mapped curve and either the original
square-conformal factory or a genuine local metric-frame factory with its
actual field jets and residual payment. Collapsed occurrences retain their
original zero-admitted programme, same cached head and exact reflexivity
factory. Only the existing comparison is runtime data.
-/
def TransportOriginal (index : Fin count) (side : Fin 4) (head target : CoherentNamed)
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation head.name)
      (Name.Sampling.approximation target.name) 0 0 epsilon) : Prop :=
  ((∃ (scale : RationalFunction 2) (map : RationalMap)
    (path : RationalMap.Horizontal map 0) (differential : path.curve.Differential),
    metrics index = Field.conformal (RationalFunction.mul scale scale) ∧
    TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side differential ∧
    Boundary.Sources.ComparisonOriginal (scale := scale) (horizontal := path) (differential := differential)
      head target 0 0 epsilon comparison) ∨
  (CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side ∧
    ((programs.get index).get side).Admits (fun _ => 0) ∧
    ∃ same : target = head, comparison =
      Eq.ndrec (motive := fun actual : CoherentNamed =>
        Equivalence.Comparison (Name.Sampling.approximation head.name)
          (Name.Sampling.approximation actual.name) 0 0 epsilon)
        ((Equivalence.NamedEquivalent.refl head.name).compare 0 0 epsilon positive) same.symm)) ∨
  (∃ (map : RationalMap) (path : RationalMap.Horizontal map 0) (differential : path.curve.Differential),
    TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side differential ∧
    Boundary.Sources.FrameComparisonOriginal (metric := metrics index) differential ((programs.get index).get side)
      head target 0 0 epsilon comparison)

/-- Certify the same paid transport comparison by its full mapped-side geometry and original factory.

The supplied factory witnesses derive the local source comparison; they
do not assert a desired reading, count or curvature balance.
-/
theorem transport_original_ofFactory (index : Fin count) (side : Fin 4) (head target : CoherentNamed)
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation head.name)
      (Name.Sampling.approximation target.name) 0 0 epsilon)
    (scale : RationalFunction 2) (map : RationalMap)
    (path : RationalMap.Horizontal map 0) (differential : path.curve.Differential)
    (metricOriginal : metrics index = Field.conformal (RationalFunction.mul scale scale))
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side differential)
    (factory : Boundary.Sources.ComparisonOriginal (scale := scale) (horizontal := path)
      (differential := differential) head target 0 0 epsilon comparison) :
    TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps) (programs := programs)
      (expressions := expressions) index side head target epsilon positive comparison :=
  Or.inl (Or.inl ⟨scale, map, path, differential, metricOriginal, geometry, factory⟩)

/-- Certify the original same-head zero controller on a genuinely collapsed mapped side. -/
theorem transport_original_ofCollapsed (index : Fin count) (side : Fin 4) (head target : CoherentNamed)
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation head.name)
      (Name.Sampling.approximation target.name) 0 0 epsilon)
    (geometry : CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side)
    (admitted : ((programs.get index).get side).Admits (fun _ => 0))
    (same : target = head)
    (factory : comparison = Eq.ndrec (motive := fun actual : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation head.name)
        (Name.Sampling.approximation actual.name) 0 0 epsilon)
      ((Equivalence.NamedEquivalent.refl head.name).compare 0 0 epsilon positive) same.symm) :
    TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps) (programs := programs)
      (expressions := expressions) index side head target epsilon positive comparison :=
  Or.inl (Or.inr ⟨geometry, admitted, same, factory⟩)

/-- Certify the same physical boundary comparison from genuine general-frame jets and original paid sources. -/
theorem transport_original_ofFrame (index : Fin count) (side : Fin 4) (head target : CoherentNamed)
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation head.name)
      (Name.Sampling.approximation target.name) 0 0 epsilon)
    (map : RationalMap) (path : RationalMap.Horizontal map 0) (differential : path.curve.Differential)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions) index side differential)
    (factory : Boundary.Sources.FrameComparisonOriginal (metric := metrics index) differential
      ((programs.get index).get side) head target 0 0 epsilon comparison) :
    TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps) (programs := programs)
      (expressions := expressions) index side head target epsilon positive comparison :=
  Or.inr ⟨map, path, differential, geometry, factory⟩

/-- Compare genuine independently paid transport sources with the same retained curvature filling.

The four original signed occurrences retain their source programmes,
observations and exact physical or collapsed factory provenance. Their
computed occurrence budget feeds the existing finite source comparison;
its true mapped-curvature meaning and completed Stokes controller derive
both whole comparisons. No local target closeness or global balance is an
independent premise, and no source or observation cache is reconstructed.
-/
def compare_transport_ofObservations
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (index : Fin count)
    (area sides : CoherentNamed)
    (areaOriginal : (sources.bank.get index).area = area)
    (sidesOriginal : (sources.bank.get index).sides = sides)
    (heads targets : Fin 4 → CoherentNamed)
    (headsOriginal : ∀ side, heads side = ((programs.get index).get side).output)
    (views targetViews : Fin 4 → GeometricApproximation)
    (viewsOriginal : ∀ side, views side = GeometricApproximation.ofNamed (heads side).name)
    (targetViewsOriginal : ∀ side, targetViews side = GeometricApproximation.ofNamed (targets side).name)
    (word : List (Fin 4)) (inventory : word = [0, 1, 2, 3])
    (target : CoherentNamed) (geometric targetGeometric : GeometricApproximation)
    (geometricOriginal : geometric = Sum.geometricList (word.map views))
    (targetGeometricOriginal : targetGeometric = Sum.geometricList (word.map targetViews))
    (targetOriginal : target = Sum.sumList (word.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ side, Equivalence.Comparison (Name.Sampling.approximation (heads side).name)
      (Name.Sampling.approximation (targets side).name) 0 0 (Sum.occurrenceTarget (epsilon / 4) word))
    (_original : ∀ side, TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps)
      (programs := programs) (expressions := expressions) index side (heads side) (targets side)
      (Sum.occurrenceTarget (epsilon / 4) word)
      (Sum.occurrenceTarget_positive (epsilon / 4)
        (Fraction.Order.Field.div_pos_direct positive (by decide)) word) (comparisons side))
    (leftStart rightStart : Nat) :=
  (sources.bank.get index).compare_targets_ofObservations area sides areaOriginal sidesOriginal
    heads targets headsOriginal views targetViews viewsOriginal targetViewsOriginal word inventory
    target geometric targetGeometric geometricOriginal targetGeometricOriginal targetOriginal
    epsilon positive comparisons leftStart rightStart

/-- The transport constructor retains the complete original finite-source factory value on every input.

Both computed stage indices, all local controller pointers and the source
bank's completed Stokes operand are the same original ones. The extra
geometric factory certificates are erased and do not change execution.
-/
theorem compare_transport_ofObservations_original
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (index : Fin count)
    (area sides : CoherentNamed)
    (areaOriginal : (sources.bank.get index).area = area)
    (sidesOriginal : (sources.bank.get index).sides = sides)
    (heads targets : Fin 4 → CoherentNamed)
    (headsOriginal : ∀ side, heads side = ((programs.get index).get side).output)
    (views targetViews : Fin 4 → GeometricApproximation)
    (viewsOriginal : ∀ side, views side = GeometricApproximation.ofNamed (heads side).name)
    (targetViewsOriginal : ∀ side, targetViews side = GeometricApproximation.ofNamed (targets side).name)
    (word : List (Fin 4)) (inventory : word = [0, 1, 2, 3])
    (target : CoherentNamed) (geometric targetGeometric : GeometricApproximation)
    (geometricOriginal : geometric = Sum.geometricList (word.map views))
    (targetGeometricOriginal : targetGeometric = Sum.geometricList (word.map targetViews))
    (targetOriginal : target = Sum.sumList (word.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ side, Equivalence.Comparison (Name.Sampling.approximation (heads side).name)
      (Name.Sampling.approximation (targets side).name) 0 0 (Sum.occurrenceTarget (epsilon / 4) word))
    (_original : ∀ side, TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps)
      (programs := programs) (expressions := expressions) index side (heads side) (targets side)
      (Sum.occurrenceTarget (epsilon / 4) word)
      (Sum.occurrenceTarget_positive (epsilon / 4)
        (Fraction.Order.Field.div_pos_direct positive (by decide)) word) (comparisons side))
    (leftStart rightStart : Nat) :
    compare_transport_ofObservations
      (sources := sources)
      (index := index)
      (area := area)
      (sides := sides)
      (areaOriginal := areaOriginal)
      (sidesOriginal := sidesOriginal)
      (heads := heads)
      (targets := targets)
      (headsOriginal := headsOriginal)
      (views := views)
      (targetViews := targetViews)
      (viewsOriginal := viewsOriginal)
      (targetViewsOriginal := targetViewsOriginal)
      (word := word)
      (inventory := inventory)
      (target := target)
      (geometric := geometric)
      (targetGeometric := targetGeometric)
      (geometricOriginal := geometricOriginal)
      (targetGeometricOriginal := targetGeometricOriginal)
      (targetOriginal := targetOriginal)
      (epsilon := epsilon)
      (positive := positive)
      (comparisons := comparisons)
      (_original := _original)
      (leftStart := leftStart)
      (rightStart := rightStart) =
  (sources.bank.get index).compare_targets_ofObservations area sides areaOriginal sidesOriginal
    heads targets headsOriginal views targetViews viewsOriginal targetViewsOriginal word inventory
    target geometric targetGeometric geometricOriginal targetGeometricOriginal targetOriginal
    epsilon positive comparisons leftStart rightStart := by
  rfl

/-- Fold only genuinely collapsed original source heads, deriving their zero relation from admission. -/
private def collapsedFold {Item : Type} (program : Item → RefinementProgram)
    (heads : Item → CoherentNamed) (original : ∀ item, heads item = (program item).output)
    (geometries : Item → GeometricApproximation)
    (geometricOriginal : ∀ item, geometries item = (program item).geometric) :
    (word : List Item) → (∀ item ∈ word, (program item).Admits (fun _ => 0)) →
    (whole : CoherentNamed) ×
      { _comparison : Equivalence.NamedEquivalent whole.name (CoherentNamed.Coherence.exact 0).name //
        whole = RefinementProgram.outputSum (word.map program) }
  | [], _ => ⟨CoherentNamed.Coherence.exact 0, ⟨Equivalence.NamedEquivalent.refl _, rfl⟩⟩
  | item :: remaining, admitted =>
      let tail := collapsedFold program heads original geometries geometricOriginal remaining
        (fun next member => admitted next (List.Mem.tail item member))
      let head := heads item
      let zero := CoherentNamed.Coherence.exact 0
      let whole := CoherentNamed.add head tail.1
      let first := Purelib.Integration.Program.Comparison.output_equivalent_geometric_ofObservations
        (program item) head (geometries item) (original item) (geometricOriginal item)
      let last := Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
        (geometries item) (GeometricApproximation.exact 0) (4 * (program item).errorScale)
        (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
          (program item).errorScale_nonneg) (by
            intro stage
            rewrite [geometricOriginal item]
            exact (admitted item (List.Mem.head remaining)).constant_sample_le 0 stage)
      let zeroCompared := first.trans (last.trans
        (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0))
      let compared := ((Congruence.coherentAdd_respects head zero tail.1 zero zeroCompared tail.2.val).trans
        (Arithmetic.Add.coherentAdd_zero_right zero))
      ⟨whole, ⟨compared, congrArg₂ CoherentNamed.add (original item) tail.2.property⟩⟩

/-- Sew the retained filling while dropping only sides whose full mapped Jacobian velocity is zero.

The original boundary occurrence permutation is used solely for additive
source cancellation. Active occurrences remain in the supplied path order;
collapsed heads and reverse-side observations retain their original owners.
No endpoint equality is used to declare a side collapsed.
-/
def sewn_path_ofObservations {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {indices : List (Fin count)} (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observationOriginal : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (programmeViews : VectorData (VectorData GeometricApproximation 4) count)
    (programmeViewsOriginal : ∀ cell side,
      (programmeViews.get cell).get side = ((programs.get cell).get side).geometric)
    {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
    {start : Vertex} {vertices : List Vertex} (walk : Data.List.Path Step Included start vertices)
    (active : ∀ {first last}, Step first last → Fin count × Fin 4)
    (collapsed : List (Fin count × Fin 4))
    (_collapsedGeometry : ∀ occurrence ∈ collapsed,
      CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) occurrence.1 occurrence.2)
    (collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram programs occurrence).Admits (fun _ => 0))
    (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    (whole : CoherentNamed)
    (wholeOriginal : whole =
      RefinementProgram.outputSum ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram programs))) :
    Equivalence.NamedEquivalent retained.area.name whole.name := by
  let program := Family.SourceComparison.occurrenceProgram programs
  let heads := fun occurrence : Fin count × Fin 4 => (observations.get occurrence.1).get occurrence.2
  have original : ∀ occurrence, heads occurrence = (program occurrence).output :=
    fun occurrence => observationOriginal occurrence.1 occurrence.2
  let zero := collapsedFold program heads original
    (fun occurrence => (programmeViews.get occurrence.1).get occurrence.2)
    (fun occurrence => programmeViewsOriginal occurrence.1 occurrence.2) collapsed collapsedAdmitted
  let joined := RefinementProgram.appendObservations program heads original (walk.readSteps active)
    collapsed whole zero.1 wholeOriginal zero.2.property
  let before := Family.SourceComparison.sewn cells retained forms curves differentials admitted
    observations observationOriginal (walk.readSteps active ++ collapsed) pairs incidence opposite
    joined.1 joined.2.property
  let after := (Congruence.coherentAdd_respects whole whole zero.1 (CoherentNamed.Coherence.exact 0)
    (Equivalence.NamedEquivalent.refl whole.name) zero.2.val).trans
      (Arithmetic.Add.coherentAdd_zero_right whole)
  exact before.trans (joined.2.val.trans after)

/-- The fold of the saved physical heads is the exact source programme fold of the same path.

The existing checked occurrence map selects each head in path order. The
proof reads the original observation identities and retains duplicates.
-/
theorem path_observations_eq_outputSum
    (programs : VectorData (VectorData RefinementProgram 4) count)
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observationOriginal : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
    {start : Vertex} {vertices : List Vertex} (walk : Data.List.Path Step Included start vertices)
    (active : ∀ {first last}, Step first last → Fin count × Fin 4) :
    Sum.sumList (walk.positions.map (fun index =>
      (observations.get (active (walk.step index)).1).get (active (walk.step index)).2)) =
      RefinementProgram.outputSum
        ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram programs)) := by
  symm
  rewrite [RefinementProgram.outputSum_eq_sumList]
  apply congrArg Sum.sumList
  have headEq : ((walk.readSteps active).map
      (fun occurrence => (Family.SourceComparison.occurrenceProgram programs occurrence).output)) =
      (walk.readSteps active).map (fun occurrence => (observations.get occurrence.1).get occurrence.2) := by
    apply Map.map_congr_left
    intro occurrence _
    exact (observationOriginal occurrence.1 occurrence.2).symm
  exact (Map.map_map _ _ _).trans (headEq.trans
    ((walk.map_readSteps active _).trans (walk.map_positions
      (fun actual => (observations.get (active actual).1).get (active actual).2)).symm))

/-- Pay a chronological physical transport word against its original metric-generic curvature filling.

The active comparisons retain genuine original physical paths and exact
paid factories, including general local metric-frame factories. The same
source inventory, collapsed-side admissions and reverse-side geometry
derive filling sewing. Chronological targets and all supplied whole and
geometric observations are preserved. No transport field, Stokes relation
or arbitrary curved-metric transport constructor is assumed or rebuilt.
-/
def compare_path_ofObservations {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {indices : List (Fin count)} (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observationOriginal : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (programmeViews : VectorData (VectorData GeometricApproximation 4) count)
    (programmeViewsOriginal : ∀ cell side,
      (programmeViews.get cell).get side = ((programs.get cell).get side).geometric)
    {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
    {start : Vertex} {vertices : List Vertex} (walk : Data.List.Path Step Included start vertices)
    (active : ∀ {first last}, Step first last → Fin count × Fin 4)
    (collapsed : List (Fin count × Fin 4))
    (_collapsedGeometry : ∀ occurrence ∈ collapsed,
      CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) occurrence.1 occurrence.2)
    (collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram programs occurrence).Admits (fun _ => 0))
    (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    (source target : CoherentNamed)
    (sourceOriginal : source =
      RefinementProgram.outputSum ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram programs)))
    (targets : Fin vertices.length → CoherentNamed)
    (views targetViews : Fin vertices.length → GeometricApproximation)
    (viewsOriginal : ∀ index, views index = GeometricApproximation.ofNamed
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
    (targetViewsOriginal : ∀ index, targetViews index = GeometricApproximation.ofNamed (targets index).name)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceGeo_metricOriginal : sourceGeometric = Sum.geometricList (walk.positions.map views))
    (targetGeo_metricOriginal : targetGeometric = Sum.geometricList (walk.positions.map targetViews))
    (targetOriginal : target = Sum.sumList (walk.positions.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ index, Equivalence.Comparison
      (Name.Sampling.approximation
        ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
      (Name.Sampling.approximation (targets index).name) 0 0
        (Sum.occurrenceTarget (epsilon / 4)
          (Family.SourceComparison.occurrences cells indices)))
    (_original : ∀ index, TransportOriginal (metrics := metrics) (boxes := boxes) (maps := maps)
      (programs := programs) (expressions := expressions) (active (walk.step index)).1 (active (walk.step index)).2
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2) (targets index)
      (Sum.occurrenceTarget (epsilon / 4) (Family.SourceComparison.occurrences cells indices))
      (Sum.occurrenceTarget_positive (epsilon / 4)
        (Fraction.Order.Field.div_pos_direct positive (by decide))
        (Family.SourceComparison.occurrences cells indices)) (comparisons index))
    (leftStart rightStart : Nat) :
    Equivalence.NamedEquivalent retained.area.name source.name ×
    Equivalence.Comparison (Name.Sampling.approximation source.name)
      (Name.Sampling.approximation target.name) 0 rightStart (epsilon / 4) ×
    Equivalence.Comparison (Name.Sampling.approximation retained.area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon := by
  let heads := fun index : Fin vertices.length =>
    (observations.get (active (walk.step index)).1).get (active (walk.step index)).2
  have original : source = Sum.sumList (walk.positions.map heads) :=
    sourceOriginal.trans (path_observations_eq_outputSum programs observations observationOriginal walk active).symm
  have portionPositive : 0 < epsilon / 4 :=
    Fraction.Order.Field.div_pos_direct positive (by decide)
  have activeLength : (walk.readSteps active).length = vertices.length :=
    (congrArg List.length (walk.readSteps_eq_ofFn active)).trans OfFn.Basic.length_ofFn
  have totalLength := Permutation.length_eq incidence
  have allocationLength : walk.positions.length ≤
      (Family.SourceComparison.occurrences cells indices).length := by
    have before : (walk.readSteps active).length ≤
        ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])).length := by
      rewrite [Append.length_append, Append.length_append]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact (walk.positions_length.trans activeLength.symm).le.trans (before.trans_eq totalLength.symm)
  have allocation := Sum.occurrenceTarget_antitone_length (epsilon / 4) portionPositive
    walk.positions (Family.SourceComparison.occurrences cells indices) allocationLength
  let activeComparisons (index : Fin vertices.length) : Equivalence.Comparison
      (Name.Sampling.approximation (heads index).name) (Name.Sampling.approximation (targets index).name)
      0 0 (Sum.occurrenceTarget (epsilon / 4) walk.positions) :=
    let original := comparisons index
    ⟨original.leftIndex, original.rightIndex, original.left_ge, original.right_ge,
      fun {_ _} firstOrder lastOrder => (original.close firstOrder lastOrder).trans_le allocation⟩
  let compared := Sum.comparison_geometric_ofObservations heads targets views targetViews
    viewsOriginal targetViewsOriginal walk.positions source target sourceGeometric targetGeometric
    original sourceGeo_metricOriginal targetGeo_metricOriginal targetOriginal
    (epsilon / 4) portionPositive activeComparisons 0 rightStart
  let sewn := sewn_path_ofObservations sources cells retained forms curves differentials admitted
    observations observationOriginal programmeViews programmeViewsOriginal
    walk active collapsed _collapsedGeometry collapsedAdmitted
    pairs incidence opposite source sourceOriginal
  let before := sewn.compare leftStart compared.leftIndex (epsilon / 4) portionPositive
  have budget : 2 * (epsilon / 4 + epsilon / 4) = epsilon := by
    calc
      _ = (epsilon / 4) * 4 := by ring1
      _ = epsilon := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  exact ⟨sewn, compared, Eq.ndrec (motive := fun bound =>
    Equivalence.Comparison (Name.Sampling.approximation retained.area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart bound) (before.trans compared) budget⟩

end

/-- Pay a chronological heterogeneous transport path against its same genuine mapped-curvature filling.

Active source occurrences follow the original dependent path exactly.
Only additive filling cancellation uses the separate incidence permutation.
Every active comparison comes from the original paid boundary-source
factory under one common physical metric and scale, with full point and
Jacobian-tangent provenance. Collapsed sides have genuine zero admissions;
opposite interior sides cancel by their original reversed coefficient laws.
Both supplied whole observations and their geometric folds are retained.
-/
def compare_transport_path_ofObservations {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {indices : List (Fin count)} (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observationOriginal : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (programmeViews : VectorData (VectorData GeometricApproximation 4) count)
    (programmeViewsOriginal : ∀ cell side,
      (programmeViews.get cell).get side = ((programs.get cell).get side).geometric)
    {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
    {start : Vertex} {vertices : List Vertex} (walk : Data.List.Path Step Included start vertices)
    (active : ∀ {first last}, Step first last → Fin count × Fin 4)
    (collapsed : List (Fin count × Fin 4))
    (_collapsedGeometry : ∀ occurrence ∈ collapsed,
      CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) occurrence.1 occurrence.2)
    (collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram programs occurrence).Admits (fun _ => 0))
    (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    (source target : CoherentNamed)
    (sourceOriginal : source =
      RefinementProgram.outputSum ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram programs)))
    (targets : Fin vertices.length → CoherentNamed)
    (views targetViews : Fin vertices.length → GeometricApproximation)
    (viewsOriginal : ∀ index, views index = GeometricApproximation.ofNamed
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
    (targetViewsOriginal : ∀ index, targetViews index = GeometricApproximation.ofNamed (targets index).name)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceGeo_metricOriginal : sourceGeometric = Sum.geometricList (walk.positions.map views))
    (targetGeo_metricOriginal : targetGeometric = Sum.geometricList (walk.positions.map targetViews))
    (targetOriginal : target = Sum.sumList (walk.positions.map targets))
    (scale : RationalFunction 2) (physicalMaps : Fin vertices.length → RationalMap)
    (paths : ∀ index, RationalMap.Horizontal (physicalMaps index) 0)
    (physicalDifferentials : ∀ index, (paths index).curve.Differential)
    (_metricOriginal : ∀ index, metrics (active (walk.step index)).1 =
      Field.conformal (RationalFunction.mul scale scale))
    (_geometry : ∀ index, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      (active (walk.step index)).1 (active (walk.step index)).2 (physicalDifferentials index))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ index, Equivalence.Comparison
      (Name.Sampling.approximation
        ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
      (Name.Sampling.approximation (targets index).name) 0 0
        (Sum.occurrenceTarget (epsilon / 4)
          (Family.SourceComparison.occurrences cells indices)))
    (_comparisonOriginal : ∀ index, Boundary.Sources.ComparisonOriginal
      (scale := scale) (horizontal := paths index) (differential := physicalDifferentials index)
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2)
      (targets index) 0 0 (Sum.occurrenceTarget (epsilon / 4)
          (Family.SourceComparison.occurrences cells indices)) (comparisons index))
    (leftStart rightStart : Nat) :
    Equivalence.NamedEquivalent retained.area.name source.name ×
    Equivalence.Comparison (Name.Sampling.approximation source.name)
      (Name.Sampling.approximation target.name) 0 rightStart (epsilon / 4) ×
    Equivalence.Comparison (Name.Sampling.approximation retained.area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon :=
  compare_path_ofObservations sources cells retained forms curves differentials admitted
    observations observationOriginal programmeViews programmeViewsOriginal walk active collapsed
    _collapsedGeometry collapsedAdmitted pairs incidence opposite source target sourceOriginal targets
    views targetViews viewsOriginal targetViewsOriginal sourceGeometric targetGeometric
    sourceGeo_metricOriginal targetGeo_metricOriginal targetOriginal epsilon positive comparisons
    (fun index => transport_original_ofFactory
      (metrics := metrics) (boxes := boxes) (maps := maps) (programs := programs) (expressions := expressions)
      (active (walk.step index)).1 (active (walk.step index)).2
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2) (targets index)
      (Sum.occurrenceTarget (epsilon / 4) (Family.SourceComparison.occurrences cells indices))
      (Sum.occurrenceTarget_positive (epsilon / 4)
        (Fraction.Order.Field.div_pos_direct positive (by decide))
        (Family.SourceComparison.occurrences cells indices)) (comparisons index)
      scale (physicalMaps index) (paths index) (physicalDifferentials index)
      (_metricOriginal index) (_geometry index) (_comparisonOriginal index)) leftStart rightStart

/-- The original conformal path factory retains its complete value in the same metric-generic implementation. -/
theorem compare_transport_path_ofObservations_original {vertexCount : Nat}
    (sources : Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {indices : List (Fin count)} (retained : Family.SourceComparison.SumComparison sources.bank indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observationOriginal : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (programmeViews : VectorData (VectorData GeometricApproximation 4) count)
    (programmeViewsOriginal : ∀ cell side,
      (programmeViews.get cell).get side = ((programs.get cell).get side).geometric)
    {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
    {start : Vertex} {vertices : List Vertex} (walk : Data.List.Path Step Included start vertices)
    (active : ∀ {first last}, Step first last → Fin count × Fin 4)
    (collapsed : List (Fin count × Fin 4))
    (_collapsedGeometry : ∀ occurrence ∈ collapsed,
      CollapsedGeometry (boxes := boxes) (maps := maps) (expressions := expressions) occurrence.1 occurrence.2)
    (collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram programs occurrence).Admits (fun _ => 0))
    (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    (source target : CoherentNamed)
    (sourceOriginal : source =
      RefinementProgram.outputSum ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram programs)))
    (targets : Fin vertices.length → CoherentNamed)
    (views targetViews : Fin vertices.length → GeometricApproximation)
    (viewsOriginal : ∀ index, views index = GeometricApproximation.ofNamed
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
    (targetViewsOriginal : ∀ index, targetViews index = GeometricApproximation.ofNamed (targets index).name)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceGeo_metricOriginal : sourceGeometric = Sum.geometricList (walk.positions.map views))
    (targetGeo_metricOriginal : targetGeometric = Sum.geometricList (walk.positions.map targetViews))
    (targetOriginal : target = Sum.sumList (walk.positions.map targets))
    (scale : RationalFunction 2) (physicalMaps : Fin vertices.length → RationalMap)
    (paths : ∀ index, RationalMap.Horizontal (physicalMaps index) 0)
    (physicalDifferentials : ∀ index, (paths index).curve.Differential)
    (_metricOriginal : ∀ index, metrics (active (walk.step index)).1 =
      Field.conformal (RationalFunction.mul scale scale))
    (_geometry : ∀ index, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      (active (walk.step index)).1 (active (walk.step index)).2 (physicalDifferentials index))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ index, Equivalence.Comparison
      (Name.Sampling.approximation
        ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2).name)
      (Name.Sampling.approximation (targets index).name) 0 0
        (Sum.occurrenceTarget (epsilon / 4)
          (Family.SourceComparison.occurrences cells indices)))
    (_comparisonOriginal : ∀ index, Boundary.Sources.ComparisonOriginal
      (scale := scale) (horizontal := paths index) (differential := physicalDifferentials index)
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2)
      (targets index) 0 0 (Sum.occurrenceTarget (epsilon / 4)
          (Family.SourceComparison.occurrences cells indices)) (comparisons index))
    (leftStart rightStart : Nat) :
    compare_transport_path_ofObservations sources cells retained forms curves differentials admitted
      observations observationOriginal
      programmeViews programmeViewsOriginal walk active collapsed _collapsedGeometry collapsedAdmitted pairs incidence
      opposite source target sourceOriginal targets views targetViews viewsOriginal targetViewsOriginal
      sourceGeometric targetGeometric sourceGeo_metricOriginal targetGeo_metricOriginal targetOriginal
      scale physicalMaps paths physicalDifferentials _metricOriginal _geometry epsilon positive comparisons
      _comparisonOriginal leftStart rightStart =
    compare_path_ofObservations sources cells retained forms curves differentials admitted
    observations observationOriginal programmeViews programmeViewsOriginal walk active collapsed
    _collapsedGeometry collapsedAdmitted pairs incidence opposite source target sourceOriginal targets
    views targetViews viewsOriginal targetViewsOriginal sourceGeometric targetGeometric
    sourceGeo_metricOriginal targetGeo_metricOriginal targetOriginal epsilon positive comparisons
    (fun index => transport_original_ofFactory
      (metrics := metrics) (boxes := boxes) (maps := maps) (programs := programs) (expressions := expressions)
      (active (walk.step index)).1 (active (walk.step index)).2
      ((observations.get (active (walk.step index)).1).get (active (walk.step index)).2) (targets index)
      (Sum.occurrenceTarget (epsilon / 4) (Family.SourceComparison.occurrences cells indices))
      (Sum.occurrenceTarget_positive (epsilon / 4)
        (Fraction.Order.Field.div_pos_direct positive (by decide))
        (Family.SourceComparison.occurrences cells indices)) (comparisons index)
      scale (physicalMaps index) (paths index) (physicalDifferentials index)
      (_metricOriginal index) (_geometry index) (_comparisonOriginal index)) leftStart rightStart := by rfl

end Sources

end Purelib.Geometry.Plane.Metric.Connection.Scaled
