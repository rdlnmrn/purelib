module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGuardedBounds

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Multivariate.Rational.Partial

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.CoordinateBounds

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal
open Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal.CoefficientBounds

/-- Read one coordinate from the same original retained nonlinear chart-region position map. -/
private def input (index component : Fin 2) : RationalFunction 2 :=
  Point.environment (positions.get index).1 component

/-- The input getter keeps the original map, occurrence and actual coordinate owner verbatim. -/
private theorem input_original (index component : Fin 2) : input index component =
    Point.environment (positions.get index).1 component := by rfl

/-- Each exact dependent field retains its original rational coordinate and original unit-box bounds. -/
private def HornerFields (index component : Fin 2) : Type := Horners (input index component) Box.unit

/-- A coordinate row contains precisely the two missing Horner fields of the same retained map. -/
private def HornerRow (index : Fin 2) : Type _ := DependentVector (HornerFields index)

/-- Both actual source-side occurrences index their own retained coordinate-Horner row. -/
private def HornerBank : Type _ := DependentVector HornerRow

/-- Compute only the missing two coordinate-Horner fields for one original stored map. -/
private def hornerRow (index : Fin 2) : HornerRow index :=
  DependentVector.ofFn fun component => Horners.ofInput (input index component) Box.unit

/-- The exact row factory computes the original six coefficient folds once per coordinate owner. -/
private theorem horner_row_factory (index : Fin 2) : hornerRow index =
    DependentVector.ofFn (fun component => Horners.ofInput (input index component) Box.unit) := by rfl

/-- Materialize all four genuinely missing coordinate-Horner caches once before any downstream producer. -/
private def horners : HornerBank := DependentVector.ofFn hornerRow

/-- The outer bank is the exact original dependent-vector materialization of its two coordinate rows. -/
private theorem horners_factory : horners = DependentVector.ofFn hornerRow := by rfl

/-- Every cached field is the complete original Horner constructor at its exact retained coordinate and box. -/
private theorem horners_get (index component : Fin 2) : (horners.get index).get component =
    Horners.ofInput (input index component) Box.unit := by
  change ((DependentVector.ofFn hornerRow).get index).get component = _
  rewrite [DependentVector.ofFn_get]
  change (DependentVector.ofFn (fun selected => Horners.ofInput (input index selected) Box.unit)).get component = _
  exact DependentVector.ofFn_get _ component

/-- The actual scalar cache floors retain both original coordinate signs and give true squared exclusion. -/
private theorem floor (index component : Fin 2) (point : Point Rational) :
    1 ≤ (input index component).denominator.eval (Point.environment point) ^ 2 := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) component
  · exact GuardedBounds.first_floor index point
  · exact GuardedBounds.second_floor index point

/-- Each plain scalar row stores the five derived bounds for both same-map coordinate owners. -/
private def DataRow : Type := VectorData (VectorData Rational 5) 2

/-- Read the actual five-entry bound fields from the saved Horner row at its proved unit lower floor. -/
private def dataRow (index : Fin 2) : DataRow :=
  vectorOfFn fun component => Horners.data ((horners.get index).get component) 1

/-- Hoist all original denominator, numerator and partial ceilings outside coefficient/model consumers. -/
private def data : VectorData DataRow 2 := vectorOfFn dataRow

/-- Every complete scalar-bound entry reads the same saved six Horner fields and actual lower floor. -/
private theorem data_original (index component : Fin 2) : (data.get index).get component =
    Horners.data ((horners.get index).get component) 1 := by
  change ((vectorOfFn dataRow).get index).get component = _
  rewrite [vectorOfFn_apply]
  change (vectorOfFn (fun selected => Horners.data ((horners.get index).get selected) 1)).get component = _
  exact vectorOfFn_apply _ component

/-- Both scalar bound banks keep the proved original unit denominator floor in their first field. -/
private theorem lower_original (index component : Fin 2) : ((data.get index).get component).get 0 = 1 := by
  rewrite [data_original]
  rfl

/-- The compact certificate type retains its exact original coordinate, box, direction and saved bound bank. -/
private def Bounds (index component direction : Fin 2) : Prop :=
  CoefficientBounds Box.unit (input index component) direction ((data.get index).get component)

/-- The same saved Horner fields and true scalar-domain floor derive actual value/partial reciprocal bounds. -/
private theorem bounds (index component direction : Fin 2) : Bounds index component direction := by
  have actual := Horners.coefficient_bounds (input := input index component) (box := Box.unit)
    ((horners.get index).get component) 1 (by decide)
    (fun (point : Canonical) (_inside : Box.unit.Contains point) =>
      floor index component (⟨point.re, point.im⟩ : Point Rational)) direction
  exact Eq.mp (congrArg (CoefficientBounds Box.unit (input index component) direction)
    (data_original index component).symm) actual

/-- The original retained reciprocal value scale is nonnegative for every actual coordinate preparation. -/
private theorem value_scale_nonnegative (index component : Fin 2) :
    0 ≤ valueScale ((data.get index).get component) := valueScale_nonnegative (bounds index component 0)

/-- The original retained reciprocal derivative scale is nonnegative for the same actual coordinate preparation. -/
private theorem partial_scale_nonnegative (index component : Fin 2) :
    0 ≤ partialScale ((data.get index).get component) := partialScale_nonnegative (bounds index component 0)

/-- The actual outer coordinate square is bounded by the same retained reciprocal value scale on the original box. -/
private theorem value_bound (index component : Fin 2) (point : Canonical) (inside : Box.unit.Contains point) :
    (input index component).eval (fun axis => if axis.val = 0 then point.re else point.im) ^ 2 ≤
      valueScale ((data.get index).get component) := by
  have certificate := bounds index component 0
  have actual := certificate.2.2.2.2.2 point inside
  exact (input index component).value_square_le _ (((data.get index).get component).get 0)
    (((data.get index).get component).get 2) certificate.1 actual.1 actual.2.2.1

/-- The same original formal first-jet cache has its true finite quotient-partial ceiling from these Horner data. -/
private theorem partial_bound (index component direction : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) :
    (((firsts.get index).get direction).get component).eval
      (fun axis => if axis.val = 0 then point.re else point.im) ^ 2 ≤
      2 * ((((data.get index).get component).get 3) * (((data.get index).get component).get 1) +
        (((data.get index).get component).get 2) * (((data.get index).get component).get 4)) /
          (((data.get index).get component).get 0) ^ 2 := by
  have certificate := bounds index component direction
  have actual := certificate.2.2.2.2.2 point inside
  exact (input index component).partial_square_le _ direction (((firsts.get index).get direction).get component)
    (first_equations index direction component)
    (((data.get index).get component).get 0) (((data.get index).get component).get 1)
    (((data.get index).get component).get 2) (((data.get index).get component).get 3)
    (((data.get index).get component).get 4) certificate.1 actual.1 actual.2.1 actual.2.2.1
    actual.2.2.2.1 actual.2.2.2.2

/-- The stored first and second coordinate certificates give the same old horizontal quotient its actual box floor. -/
public theorem curve_floor (index : Fin 2) (time : Rational)
    (inside : Box.unit.Contains (⟨time, 0⟩ : Canonical)) :
    1 ≤ ((curves.get index).curve.denominatorAt time).normSq := by
  have first := bounds index 0 0
  have last := bounds index 1 0
  have actual := (curves.get index).denominator_sq_lower time
    (((data.get index).get 0).get 0) (((data.get index).get 1).get 0) first.1.le last.1.le
    ((first.2.2.2.2.2 _ inside).1) ((last.2.2.2.2.2 _ inside).1)
  rewrite [lower_original index 0, lower_original index 1] at actual
  exact actual


end Jacobian.Boundary.SurfaceReference.Triangle.Curves.CoordinateBounds

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
