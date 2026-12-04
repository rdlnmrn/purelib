module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period
import Purelib.Data.List.Map
import Purelib.Data.Rat.List.Minimum

/-! # Metric floors inherited from an accepted polygon's actual square cover -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.List.Minimum.Maximality
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (environment)
open Triangles.Surface (SquareCell squareCells mem_squareCells)

variable {loops : List (List (Point Rational))} {region : Region loops}
  {metric : Field} {metricDepth : Nat}

/-- Inherit the original metric floors on a domain covered by the retained accepted physical squares.

Each original square's complete physical admission is computed once. A finite
minimum of its exact saved floors for each coefficient or principal minor
then gives a positive common floor everywhere in the supplied domain.
-/
@[noinline] public def admissionOfSquareCover (sources : PeriodSources region metric metricDepth)
    (domain : Point Rational → Prop)
    (cover : ∀ point, domain point → ∃ cell, region.surface.squareImage cell point) :
    metric.Admission domain := by
  let cells := squareCells region.triangles
  let Row := (cell : SquareCell region.triangles) × metric.Admission (region.surface.squareImage cell)
  let entry (cell : SquareCell region.triangles) : Row :=
    ⟨cell, sources.admission cell⟩
  let rows := cells.map entry
  let lower (read : Point Rational → Rational)
      (floor : ∀ cell, metric.Admission (region.surface.squareImage cell) →
        Field.FloorOn (region.surface.squareImage cell) read) : Field.FloorOn domain read := by
    let value (row : Row) : Rational :=
      (floor row.1 row.2).val
    let values := rows.map value
    have positive : ∀ margin ∈ values, 0 < margin := by
      intro margin member
      obtain ⟨retained, _, exactMargin⟩ := Map.mem_map.mp member
      exact exactMargin ▸ (floor retained.1 retained.2).property.1
    refine ⟨positiveMinimum values, positiveMinimum_pos values positive, ?_⟩
    intro point member
    obtain ⟨cell, inside⟩ := cover point member
    have inRows : entry cell ∈ rows := Map.mem_map.mpr
      ⟨cell, mem_squareCells _ cell, rfl⟩
    have seen : value (entry cell) ∈ values := Map.mem_map.mpr ⟨entry cell, inRows, rfl⟩
    exact (positiveMinimum_le_of_mem seen).trans ((floor cell (sources.admission cell)).property.2 point inside)
  exact ⟨lower (fun point => metric.xx.denominator.eval (environment point) ^ 2) (fun _ row => row.xxDenominator),
    lower (fun point => metric.xy.denominator.eval (environment point) ^ 2) (fun _ row => row.xyDenominator),
    lower (fun point => metric.yy.denominator.eval (environment point) ^ 2) (fun _ row => row.yyDenominator),
    lower (fun point => (metric.formAt point).matrix.a) (fun _ row => row.first),
    lower (fun point => (metric.formAt point).determinant) (fun _ row => row.determinant)⟩

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources
