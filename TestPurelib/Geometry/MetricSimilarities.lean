module
import Purelib.Geometry.Plane.Metric.Similarity

import Purelib.Geometry.Triangles.Metric.Similarity
import Purelib.Geometry.Triangles.Metric.Reversal
import Purelib.Data.Rat.Fraction.Field

/-!
# Original metric-triangle similarity regressions

Translation and cyclic relabeling adopt the original corner caches. Positive
common scaling consumes a supplied matrix and scalar-square cache and keeps
the actual normalized and lifted corners of an obtuse nonidentity metric.
-/

namespace TestPurelib.Geometry.MetricSimilarities

open Purelib.Geometry
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)

/-- The same original nonidentity Gram form has parameter five. -/
private def form : Gram Rational := Gram.ofCoefficients 2 1 3

/-- The original Gram form has positive leading minors. -/
private theorem positive : form.Positive := by
  constructor <;> decide

/-- The original triangle retains an obtuse second corner. -/
private def triangle : Triangles.Metric.Dissection form ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ :=
  Triangles.Metric.Dissection.ofVertices form positive _ _ _ (by decide)

/-- Translate the actual original vertices by a supplied rational point. -/
private def translated := triangle.translate ⟨3, -4⟩

/-- Translation consumes the exact existing vectors and pair of the original first corner. -/
theorem translated_caches : translated.first.left = triangle.first.left ∧
    translated.first.right = triangle.first.right ∧ translated.first.turn = triangle.first.turn := ⟨rfl, rfl, rfl⟩

/-- Translation adopts the original half-open partition itself with its unchanged cached rays. -/
theorem translated_partition (vector : Point Rational) :
    Sector.HalfTurnContains form translated.first.left vector ↔
      Sector.Contains translated.first.left translated.first.right vector ∨
        Sector.Contains (Point.Vector.opposite translated.third.left) (Point.Vector.opposite translated.third.right)
          vector ∨ Sector.Contains translated.second.left translated.second.right vector := triangle.partition vector

/-- Translation preserves the actual original positive lifted sum. -/
theorem translated_sum : translated.liftedSum positive = triangle.liftedSum positive :=
  triangle.translate_liftedSum positive ⟨3, -4⟩

/-- The supplied common-scaling matrix is retained as its original numerical object. -/
private def scaleMap : Matrix2 Rational := Matrix2.scalarScale 2 Matrix2.identity

/-- The supplied square cache is the exact original scalar square. -/
private def square : Rational := 4

/-- Scale the original triangle using that same retained matrix and square cache. -/
private def scaled := triangle.ofScaleMap positive 2 scaleMap rfl square (by decide) (by decide)

/-- The actual target corner uses the supplied square times the same original cached pair. -/
theorem scaled_pair : scaled.first.turn = Purelib.Algebra.Quadratic.Pair.scale square triangle.first.turn := rfl

/-- The actual scaled vectors are the supplied matrix images of the original cached vectors. -/
theorem scaled_vectors : scaled.first.left = transform scaleMap triangle.first.left ∧
    scaled.first.right = transform scaleMap triangle.first.right := ⟨rfl, rfl⟩

/-- Positive common scaling keeps the actual original canonical obtuse corner direction. -/
theorem scaled_obtuse_direction : scaled.second.direction = triangle.second.direction :=
  triangle.second.ofScaleMap_direction 2 scaleMap rfl square (by decide) (by decide)

/-- The scaled actual corner has its own normalization factor twenty-four in the unchanged original parameter. -/
theorem scaled_parameter_and_length : form.determinant = 5 ∧ scaled.first.turn.l1Norm = 24 := by
  constructor <;> decide

/-- The actual common-scaled triangle retains its original lifted sum rather than assuming an angle identity. -/
theorem scaled_sum : scaled.liftedSum positive = triangle.liftedSum positive :=
  triangle.ofScaleMap_liftedSum positive 2 scaleMap rfl square (by decide) (by decide)

/-- The public positive-scaling constructor uses the same actual scalar-identity action. -/
theorem named_scaling : (triangle.scaled positive 2 (by decide)).first.turn = scaled.first.turn := rfl

/-- The named positive-scaling constructor supplies the same original lifted triangle soundness law. -/
theorem named_scaling_sum : (triangle.scaled positive 2 (by decide)).liftedSum positive =
    triangle.liftedSum positive := triangle.scaled_liftedSum positive 2 (by decide)

/-- The actual original common-scaling quadrance law holds for every original vector. -/
theorem actual_quadrance (vector : Point Rational) :
    form.quadrance (transform scaleMap vector) = (2 : Rational) * 2 * form.quadrance vector :=
  form.quadrance_scaled 2 vector

/-- Cyclic relabeling starts at the same original second corner and retains its entire cached record. -/
private def cycled := triangle.cycle positive

/-- The cyclic constructor adopts the actual original corner records in order one, two, zero. -/
theorem cyclic_caches : cycled.first = triangle.second ∧ cycled.second = triangle.third ∧
    cycled.third = triangle.first := ⟨rfl, rfl, rfl⟩

/-- Cyclic relabeling preserves the actual original positive lifted sum. -/
theorem cyclic_sum : cycled.liftedSum positive = triangle.liftedSum positive := triangle.cycle_liftedSum positive

end TestPurelib.Geometry.MetricSimilarities
