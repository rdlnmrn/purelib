module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.QuadraticCrossing
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.TangentWinding
import Purelib.Algebra.Quadratic.Pair.Basic

/-! The Euclidean corner data of the two graph-strip crossings in their exact scalar extensions. -/

public section

namespace Purelib.Examples.Geometry.GraphStrip.QuadraticCrossings

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

/-- The upper-envelope crossing, written as the positive generator divided by two. -/
@[expose] def upperEnvelope := positiveGeneratorRoot 1 0 (-(1 / 2))

/-- The height of the parabola equals the horizontal graph at the same retained root. -/
theorem upperEnvelope_height :
    upperEnvelope ^ 2 = Pair.scalar (1 / 2) := by
  decide +kernel

/-- The exact spread and cross for the horizontal-to-parabola join are rational. -/
theorem upperEnvelope_corner :
    let right := (quadraticTangent 1 0 upperEnvelope).y
    tangentSpread 0 right = Pair.scalar (2 / 3) ∧
      tangentCross 0 right = Pair.scalar (1 / 3) := by
  decide +kernel

/-- The line–parabola crossing, written as the positive generator minus one, divided by two. -/
@[expose] def lineParabola : Pair Rational (-5) := positiveGeneratorRoot 1 1 (-1)

/-- The heights of the original line and parabola coincide at the same retained root. -/
theorem lineParabola_height :
    Pair.scalar (3 / 4) - Pair.scalar (1 / 2) * lineParabola =
      Pair.scalar (1 / 4) + Pair.scalar (1 / 2) * lineParabola ^ 2 := by
  decide +kernel

/-- The line–parabola spread and cross have opposite generator terms in the same extension. -/
theorem lineParabola_corner :
    let left := (quadraticTangent 0 (-(1 / 2)) lineParabola).y
    let right := (quadraticTangent (1 / 2) 0 lineParabola).y
    tangentSpread left right = ⟨1 / 2, 1 / 10⟩ ∧
      tangentCross left right = ⟨1 / 2, -(1 / 10)⟩ := by
  decide +kernel

/-- The Euclidean upper-envelope strip has one full turn with its exact two crossing slopes. -/
theorem upperEnvelope_winding :
    TangentRay.graphStripTurn (0 : Pair Rational (-discriminant 1 0 (-(1 / 2)))) 2 [0]
      [(quadraticTangent 1 0 upperEnvelope).y, 0, 0] =
      Purelib.Geometry.Rational.Plane.Turn.Lifted.fullTurn (by decide +kernel) :=
  TangentRay.graphStripTurn_eq_one _ _ _ _

/-- Spread and cross sum to one at both quadratic crossings, including a degenerate zero radicand. -/
theorem crossing_spread_add_cross :
    tangentSpread 0 (quadraticTangent 1 0 upperEnvelope).y +
      tangentCross 0 (quadraticTangent 1 0 upperEnvelope).y = 1 ∧
    tangentSpread (quadraticTangent 0 (-(1 / 2)) lineParabola).y
      (quadraticTangent (1 / 2) 0 lineParabola).y +
      tangentCross (quadraticTangent 0 (-(1 / 2)) lineParabola).y
        (quadraticTangent (1 / 2) 0 lineParabola).y = 1 ∧
    tangentSpread (0 : Pair Rational (-(0 : Rational))) (Pair.scalar 1) +
      tangentCross (0 : Pair Rational (-(0 : Rational))) (Pair.scalar 1) = 1 :=
  ⟨tangentSpread_add_cross (delta := discriminant 1 0 (-(1 / 2))) (by decide +kernel) _ _,
   tangentSpread_add_cross (delta := 5) (by decide +kernel) _ _,
   tangentSpread_add_cross (delta := 0) (by decide +kernel) _ _⟩

/-- The Euclidean line–parabola strip has one full turn with its exact two crossing slopes. -/
theorem lineParabola_winding :
    TangentRay.graphStripTurn (0 : Pair Rational (-5)) 1 [0]
      [(quadraticTangent (1 / 2) 0 lineParabola).y, Pair.scalar (-(1 / 2)), Pair.scalar (-(1 / 2))] =
      Purelib.Geometry.Rational.Plane.Turn.Lifted.fullTurn (by decide +kernel) :=
  TangentRay.graphStripTurn_eq_one _ _ _ _

end Purelib.Examples.Geometry.GraphStrip.QuadraticCrossings

end
