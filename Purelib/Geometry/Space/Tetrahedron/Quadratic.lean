module

public import Purelib.Geometry.Space.Tetrahedron.FaceBounds
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quadratic barycentric readings

An ordered coefficient array evaluates using the same barycentric
weights in both slots. A range of original coefficients on a labeled
face encloses every such reading supported on the face.
-/

namespace Purelib.Geometry.Space.Tetrahedron.Barycentric

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (hull hull_contains_left hull_contains_right)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Evaluate the original ordered quadratic coefficients with the weights in both slots. -/
@[expose] public def quadratic (point : Barycentric) (coefficients : Fin 4 → Fin 4 → Rational) : Rational :=
  point.affine (fun row => point.affine (coefficients row))

/-- Applying equal scalar readings at all original vertices gives the same weighted reading. -/
private theorem affine_congr (point : Barycentric) {first last : Fin 4 → Rational}
    (same : ∀ vertex, first vertex = last vertex) : point.affine first = point.affine last :=
  sumFin_congr (fun vertex => congrArg (fun value => point.weight vertex * value) (same vertex))

/-- Moving an original scalar addition through the barycentric reading preserves both summands. -/
private theorem affine_add (point : Barycentric) (first last : Fin 4 → Rational) :
    point.affine (fun vertex => first vertex + last vertex) = point.affine first + point.affine last := by
  unfold affine
  rw [← sumFin_add]
  apply sumFin_congr
  intro vertex
  ring1

/-- A constant may be subtracted before or after a barycentric reading. -/
private theorem affine_sub_constant (point : Barycentric) (values : Fin 4 → Rational) (constant : Rational) :
    point.affine (fun vertex => values vertex - constant) = point.affine values - constant := by
  unfold affine
  calc
    _ = sumFin (fun vertex => point.weight vertex * values vertex - point.weight vertex * constant) :=
      sumFin_congr (fun _ => by ring1)
    _ = _ := by
      rw [sumFin_sub, sumFin_mul_right, point.total, one_mul]

/-- Adding two coefficient arrays adds the readings of both original arrays. -/
public theorem quadratic_add (point : Barycentric) (left right : Fin 4 → Fin 4 → Rational) :
    point.quadratic (fun row column => left row column + right row column) =
      point.quadratic left + point.quadratic right := by
  unfold quadratic
  calc
    _ = point.affine (fun row => point.affine (left row) + point.affine (right row)) :=
      point.affine_congr (fun row => point.affine_add (left row) (right row))
    _ = _ := point.affine_add _ _

/-- Subtracting a constant from every coefficient subtracts it from the quadratic reading. -/
public theorem quadratic_sub_constant (point : Barycentric) (values : Fin 4 → Fin 4 → Rational)
    (constant : Rational) :
    point.quadratic (fun row column => values row column - constant) = point.quadratic values - constant := by
  unfold quadratic
  calc
    _ = point.affine (fun row => point.affine (values row) - constant) :=
      point.affine_congr (fun row => point.affine_sub_constant (values row) constant)
    _ = _ := point.affine_sub_constant _ _

/-- The quadratic coefficients given by a product read the two original affine factors. -/
public theorem quadratic_product (point : Barycentric) (left right : Fin 4 → Rational) :
    point.quadratic (fun row column => left row * right column) = point.affine left * point.affine right := by
  unfold quadratic
  have rowRead (row : Fin 4) :
      point.affine (fun column => left row * right column) = left row * point.affine right := by
    unfold affine
    calc
      _ = sumFin (fun column => left row * (point.weight column * right column)) :=
        sumFin_congr (fun _ => by ring1)
      _ = _ := sumFin_mul_left _ _
  calc
    _ = point.affine (fun row => left row * point.affine right) := point.affine_congr rowRead
    _ = _ := by
      unfold affine
      rw [← sumFin_mul_right]
      exact sumFin_congr (fun _ => by ring1)

/-- The entries formed by the original vertex dot products read the position's original Euclidean quadrance. -/
public theorem quadratic_dot (point : Barycentric) (vertices : Fin 4 → Vector3 Rational) :
    point.quadratic (fun row column => (vertices row).dot (vertices column)) =
      (point.position vertices).quadrance := by
  let x := fun vertex => (vertices vertex).t
  let y := fun vertex => (vertices vertex).r
  let z := fun vertex => (vertices vertex).s
  change point.quadratic (fun row column => x row * x column + y row * y column + z row * z column) =
    point.affine x * point.affine x + point.affine y * point.affine y + point.affine z * point.affine z
  rw [quadratic_add, quadratic_add, quadratic_product, quadratic_product, quadratic_product]

/-- Only the original selected rows contribute to the hull of coefficients. -/
private def faceRowBounds (coefficients : Fin 4 → Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected : Fin 4) (selectedLabel : labels selected = side) (row : Fin 4) : Bounds :=
  let retained := if labels row = side then row else selected
  faceBounds (coefficients retained) labels side selected selectedLabel

/-- Enclose the original coefficients with both slots supported on the specified labeled face. -/
public def faceQuadraticBounds (coefficients : Fin 4 → Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected : Fin 4) (selectedLabel : labels selected = side) : Bounds :=
  let range := faceRowBounds coefficients labels side selected selectedLabel
  hull (hull (range 0) (range 1)) (hull (range 2) (range 3))

/-- The coefficient hull contains every original quadratic reading supported on the face. -/
public theorem faceQuadraticBounds_contains (point : Barycentric) (coefficients : Fin 4 → Fin 4 → Rational)
    (labels : Fin 4 → Bool) (side : Bool) (selected : Fin 4) (selectedLabel : labels selected = side)
    (outside : ∀ vertex, labels vertex ≠ side → point.weight vertex = 0) :
    (faceQuadraticBounds coefficients labels side selected selectedLabel).Contains (point.quadratic coefficients) := by
  unfold quadratic
  apply point.affine_mem
  intro row nonzero
  have onFace : labels row = side := by
    by_cases yes : labels row = side
    · exact yes
    · exact (nonzero (outside row yes)).elim
  let range := faceRowBounds coefficients labels side selected selectedLabel
  have own : (range row).Contains (point.affine (coefficients row)) := by
    change (faceBounds (coefficients (if labels row = side then row else selected))
      labels side selected selectedLabel).Contains (point.affine (coefficients row))
    rw [ite_eq_left onFace]
    exact point.faceBounds_affine (coefficients row) labels side selected selectedLabel outside
  have all : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide
  rcases all row with equal | equal | equal | equal <;> cases equal
  · exact hull_contains_left _ _ (hull_contains_left _ _ own)
  · exact hull_contains_left _ _ (hull_contains_right _ _ own)
  · exact hull_contains_right _ _ (hull_contains_left _ _ own)
  · exact hull_contains_right _ _ (hull_contains_right _ _ own)

end Purelib.Geometry.Space.Tetrahedron.Barycentric
