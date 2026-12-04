module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenChart
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Directed
-- The exact boundary identity compares the existing auxiliary and spatial folds directly.
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Exact original oriented affine chord readback of mapped triangle Green -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box (affineCoefficient)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Read the original oriented triangle point as the same pair of physical rational coordinates. -/
private def tagOf (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- The exact stellar edge contracts the same original physical form as the literal affine chord. -/
private theorem edgeCoefficient_eq_affine (triangle : Triangle) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 3) (time : Rational) :
    triangle.edgeCoefficient forms side time =
      affineCoefficient forms (tagOf (triangle.vertex side)) (tagOf (triangle.vertex (Corner.nextPosition side)))
        time := by
  let start := triangle.vertex side
  let last := triangle.vertex (Corner.nextPosition side)
  let delta := tagOf last - tagOf start
  let point := Affine.line (tagOf start) delta time
  have atPoint : triangle.edge side time = ⟨point.re, point.im⟩ := by
    apply Point.ext <;>
      dsimp only [Triangle.edge, Point.Affine.affineCombination, point, delta, Affine.line, tagOf,
        Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im, start, last] <;> ring1
  have tangent : triangle.edgeVelocity side = ⟨delta.re, delta.im⟩ := by
    apply Point.ext <;>
      dsimp only [Triangle.edgeVelocity, Point.Vector.displacement, delta, tagOf, Basic.sub_re, Basic.sub_im,
        start, last]
  unfold Triangle.edgeCoefficient affineCoefficient
  rw [atPoint, tangent]

/-- Both finite sums retain their original signed weights when adding two sampled source coefficients. -/
private theorem tagged_reading_add (clock : List ClockCell) (first last : Rational → Rational) :
    ClockCell.taggedReading clock (fun time => first time + last time) =
      ClockCell.taggedReading clock first + ClockCell.taggedReading clock last := by
  unfold ClockCell.taggedReading
  rw [← sum_add]
  exact sum_congr _ _ clock (fun _ _ => by ring1)

/-- Native radial Green reads exactly the three original normalized affine chord terms.

Each chord uses the same original spatial tag word and original
auxiliary period word. The collapsed radial square side contributes
zero at every actual tag.
-/
public theorem graphMappedBoundary_triangle_eq (height : Sparse Rational 2) (triangle : Triangle)
    (grid clock : Quadrature) :
    graphMappedBoundary Box.unit height triangle.radialExpressions grid clock =
      periodChordReading height grid clock ⟨triangle.first.x, triangle.first.y⟩
        ⟨triangle.second.x, triangle.second.y⟩ +
      periodChordReading height grid clock ⟨triangle.second.x, triangle.second.y⟩
        ⟨triangle.third.x, triangle.third.y⟩ +
      periodChordReading height grid clock ⟨triangle.third.x, triangle.third.y⟩
        ⟨triangle.first.x, triangle.first.y⟩ := by
  let original := graphCurvature height
  let forms (time : Rational) := periodConnection original time
  let chord (side : Fin 3) (time : Rational) :=
    ClockCell.taggedReading clock.cells (triangle.edgeCoefficient (forms time) side)
  let divisor := grid.fullTurnDenominator
  have slices (time : Rational) :
      Purelib.Geometry.Plane.RationalForm.Green.directedReading Box.unit
        (Period.pulledForms triangle.radialExpressions original time) clock.cells =
      chord 0 time + chord 1 time + chord 2 time :=
    triangle.radialDirected_eq (forms time) clock.cells
      (fun _ member => (clock.contained member).1)
      (fun point _ => periodConnection_defined original time point (polynomialMetric_admitted height point))
  have same : Period.directedPeriod Box.unit triangle.radialExpressions original grid clock.cells =
      ClockCell.taggedReading grid.cells (fun time => chord 0 time + chord 1 time + chord 2 time) := by
    unfold Period.directedPeriod
    exact ClockCell.taggedReading_congr _ (fun cell _ => slices cell.start)
  have word (side : Fin 3) :
      ClockCell.taggedReading grid.cells (chord side) / divisor =
        periodChordReading height grid clock (tagOf (triangle.vertex side))
          (tagOf (triangle.vertex (Corner.nextPosition side))) := by
    unfold periodChordReading
    apply congrArg (fun total : Rational => total / divisor)
    apply ClockCell.taggedReading_congr
    intro time _
    apply ClockCell.taggedReading_congr
    intro spatial _
    exact edgeCoefficient_eq_affine triangle (forms time.start) side spatial.start
  unfold graphMappedBoundary
  rw [same, tagged_reading_add, tagged_reading_add]
  calc
    _ = (ClockCell.taggedReading grid.cells (chord 0) / divisor) +
        (ClockCell.taggedReading grid.cells (chord 1) / divisor) +
        (ClockCell.taggedReading grid.cells (chord 2) / divisor) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [word 0, word 1, word 2]; rfl

end Purelib.Geometry.Surfaces.Implicit.Graph
