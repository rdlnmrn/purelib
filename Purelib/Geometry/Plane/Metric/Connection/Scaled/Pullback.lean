module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Plane.Metric.Curvature.Pullback
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Tactic.Ring

/-!
# Actual supplied scaled curvature and exterior forms under rational charts

Both original supplied determinant factors retain the same parameter. The
actual curvature transform and positive density transport then give the
same signed scaled curvature and exterior readings at the original points.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section

variable {metric : Field} {partials : Field.Expressions metric} {connection : Expressions metric partials}
variable {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
variable {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- Pull the same retained scaled curvature coefficient through an actual map and its original determinant bank.

This coefficient is defined directly on the original coordinate expressions.
It does not construct numeric inverse-Jacobian data, so its original forward
domain includes a collapsed parametrization boundary when defined there.
-/
@[expose] def pulledCurvature (scaled : Scaled curvature factor) (map : RationalMap)
    (mapPartials : RationalMap.Expressions map) (point : Point Rational) : Rational :=
  scaled.curvatureCoefficient.eval (Point.environment (map.eval point)) *
    mapPartials.determinant.eval (Point.environment point)

end

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable (pullback : Field.Pullback metric expressions)
variable (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}
variable (targetDifferential : Differential targetExpressions targetData targetRetained targetConnection)
variable {sourceAdmitted : pullback.source.Admitted point}
variable {sourceData : Field.Differential pullback.source point sourceAdmitted}
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
variable (sourceDifferential : Differential sourceExpressions sourceData sourceRetained sourceConnection)
variable {targetCurvatureExpressions : Curvature.Expressions targetExpressions}
variable {sourceCurvatureExpressions : Curvature.Expressions sourceExpressions}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable {sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity}

include third thirdData

section

variable {targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity}
    {sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity}
variable (targetScaled : Scaled targetCurvatureExpressions targetFactorization)
    (sourceScaled : Scaled sourceCurvatureExpressions sourceFactorization)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))

include targetDefined sourceDefined targetPositive sourcePositive

/-- Genuine local density readings identify the actual signed curvature-area coefficients under the same chart.

Both original factorizations, numeric curvature chains and retained third
map derivatives remain inputs. The original Gaussian pullback and actual
positive-square density cancellation derive the signed area law without
a global positive density extension or an assumed integral identity.
-/
theorem curvature_pullback_of_positive
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceScaled.curvatureCoefficient.eval (Point.environment point) =
      orientation * mapData.factor *
        targetScaled.curvatureCoefficient.eval (Point.environment mapData.image) := by
  rewrite [sourceScaled.curvature_eval sourceCurvature, targetScaled.curvature_eval targetCurvature,
    Curvature.gaussian_pullback mapData pullback third thirdData targetDifferential sourceDifferential
      sourceCurvature targetCurvature,
    Field.DeterminantFactor.density_pullback_of_positive mapData pullback targetFactorization sourceFactorization
      targetAdmitted sourceAdmitted targetDefined sourceDefined targetPositive sourcePositive
      orientation orientationSquare orientationPositive]
  ring1

/-- Chart curvature transport follows the retained whole image and formal Jacobian product above a forward region map.

Only the chart differential is invertible. Both original curvature chains,
third jets and positive densities derive the signed coefficient law. The
region and composite retain their own maps, expressions and forward domains;
the region Jacobian may vanish.
-/
theorem pulledCurvature_of_chart
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor)
    {region composite : RationalMap} (regionExpressions : RationalMap.Expressions region)
    (compositeExpressions : RationalMap.Expressions composite)
    (parameterPoint : Point Rational) (sourceOriginal : point = region.eval parameterPoint)
    (regionDefined : region.Defined parameterPoint) (compositeDefined : composite.Defined parameterPoint)
    (imageOriginal : composite.eval parameterPoint = mapData.image)
    (jacobianOriginal : Matrix.RationalFunctions.eval (Point.environment parameterPoint)
      compositeExpressions.jacobian = Matrix.mul mapData.jacobian
        (Matrix.RationalFunctions.eval (Point.environment parameterPoint) regionExpressions.jacobian)) :
    sourceScaled.pulledCurvature region regionExpressions parameterPoint =
      orientation * targetScaled.pulledCurvature composite compositeExpressions parameterPoint := by
  have actual := curvature_pullback_of_positive mapData pullback third thirdData
    targetDifferential sourceDifferential targetScaled sourceScaled targetDefined sourceDefined
    targetPositive sourcePositive targetCurvature sourceCurvature orientation orientationSquare orientationPositive
  have determinant : compositeExpressions.determinant.eval (Point.environment parameterPoint) =
      mapData.factor * regionExpressions.determinant.eval (Point.environment parameterPoint) := by
    rewrite [compositeExpressions.determinant_eval parameterPoint compositeDefined, jacobianOriginal,
      Matrix.determinant_mul, ← mapData.factor_eq,
      ← regionExpressions.determinant_eval parameterPoint regionDefined]
    rfl
  dsimp only [pulledCurvature]
  rewrite [← sourceOriginal, actual, imageOriginal, determinant]
  ring1

/-- Actual chart curvature transport commutes with a retained forward region parametrization, including zero Jacobians.

Only the chart differential is invertible. Its original third jets and
the two curvature/density chains derive the curvature transform; the
retained composite factory and formal Jacobian product supply the region
factor. The signed orientation remains explicit, and the region map needs
only its actual forward domain.
-/
theorem pulledCurvature_compose_of_positive
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor)
    {region composite : RationalMap} (regionExpressions : RationalMap.Expressions region)
    (compositeExpressions : RationalMap.Expressions composite)
    (compositeOriginal : composite = map.compose region)
    (parameterPoint : Point Rational) (sourceOriginal : point = region.eval parameterPoint)
    (regionDefined : region.Defined parameterPoint) :
    sourceScaled.pulledCurvature region regionExpressions parameterPoint =
      orientation * targetScaled.pulledCurvature composite compositeExpressions parameterPoint := by
  cases compositeOriginal
  cases sourceOriginal
  have image := (RationalMap.compose_eval map region parameterPoint regionDefined mapAdmitted.1).trans
    mapData.image_eq.symm
  have jacobian := RationalMap.Expressions.jacobian_compose expressions regionExpressions
    compositeExpressions parameterPoint regionDefined mapAdmitted.1
  rewrite [← mapData.jacobian_eq] at jacobian
  exact pulledCurvature_of_chart mapData pullback third thirdData targetDifferential sourceDifferential
    targetScaled sourceScaled targetDefined sourceDefined targetPositive sourcePositive
    targetCurvature sourceCurvature orientation orientationSquare orientationPositive
    regionExpressions compositeExpressions parameterPoint rfl regionDefined
    (RationalMap.compose_defined map region parameterPoint regionDefined mapAdmitted.1) image jacobian

/-- The original retained exterior coefficients have the same signed local area transport.

Actual source/image density domains justify their original exterior laws.
The supplied curvature and map derivative caches then give the same local
coefficient reading; no exterior, boundary or source balance is assumed.
-/
theorem exterior_pullback_of_positive
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceScaled.exteriorCoefficient.eval (Point.environment point) =
      orientation * mapData.factor *
        targetScaled.exteriorCoefficient.eval (Point.environment mapData.image) := by
  rewrite [sourceScaled.exterior_eval sourceDefined sourceCurvature,
    targetScaled.exterior_eval targetDefined targetCurvature,
    curvature_pullback_of_positive mapData pullback third thirdData targetDifferential sourceDifferential
      targetScaled sourceScaled targetDefined sourceDefined targetPositive sourcePositive
      targetCurvature sourceCurvature orientation orientationSquare orientationPositive]
  ring1

end

/-- Both actual scaled curvature coefficients transform by the same oriented retained Jacobian factor.

The original rational Gaussian expressions and both supplied density
certificates remain inputs, with the same positive parameter. The genuine
curvature chart law and actual positive-density transport establish the
coefficient equality at the same original admitted source and image points.
-/
theorem curvature_pullback (targetScaled : Scaled targetCurvatureExpressions targetFactor.factorization)
    (sourceScaled : Scaled sourceCurvatureExpressions sourceFactor.factorization)
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceScaled.curvatureCoefficient.eval (Point.environment point) =
      orientation * mapData.factor *
        targetScaled.curvatureCoefficient.eval (Point.environment mapData.image) :=
  curvature_pullback_of_positive mapData pullback third thirdData targetDifferential sourceDifferential
    targetScaled sourceScaled (targetFactor.density_defined mapData.image targetAdmitted)
    (sourceFactor.density_defined point sourceAdmitted)
    (targetFactor.density_positive mapData.image targetAdmitted) (sourceFactor.density_positive point sourceAdmitted)
    targetCurvature sourceCurvature orientation orientationSquare orientationPositive

/-- Both actual retained scaled exterior coefficients transform by the same oriented Jacobian factor.

Each original exterior coefficient consumes the derivatives of its own
actual retained scaled connection. Their proved exterior-curvature laws
and the genuine scaled curvature pullback identify these same readings.
-/
theorem exterior_pullback (targetScaled : Scaled targetCurvatureExpressions targetFactor.factorization)
    (sourceScaled : Scaled sourceCurvatureExpressions sourceFactor.factorization)
    (targetCurvature : Curvature targetDifferential) (sourceCurvature : Curvature sourceDifferential)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceScaled.exteriorCoefficient.eval (Point.environment point) =
      orientation * mapData.factor *
        targetScaled.exteriorCoefficient.eval (Point.environment mapData.image) :=
  exterior_pullback_of_positive mapData pullback third thirdData targetDifferential sourceDifferential
    targetScaled sourceScaled (targetFactor.density_defined mapData.image targetAdmitted)
    (sourceFactor.density_defined point sourceAdmitted)
    (targetFactor.density_positive mapData.image targetAdmitted) (sourceFactor.density_positive point sourceAdmitted)
    targetCurvature sourceCurvature orientation orientationSquare orientationPositive

end Purelib.Geometry.Plane.Metric.Connection.Scaled
