module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
public import Purelib.Polynomial.Multivariate.Rational.Quadratic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-!
# Quadratic face bounds from the original sparse terms
-/

namespace Purelib.Geometry.Surfaces.Implicit.FaceValueRange

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Sparse.Quadratic (factor evaluateTerms pairTerms)

/-- A constant survives the original barycentric reading. -/
private theorem affine_constant (point : Barycentric) (constant : Rational) :
    point.affine (fun _ => constant) = constant := by
  unfold Barycentric.affine
  rw [sumFin_mul_right, point.total, one_mul]

/-- A scalar factor can be taken out of an affine reading. -/
private theorem affine_scale (point : Barycentric) (scale : Rational) (values : Fin 4 → Rational) :
    point.affine (fun vertex => scale * values vertex) = scale * point.affine values := by
  unfold Barycentric.affine
  rw [← sumFin_mul_left]
  exact sumFin_congr (fun _ => by ring1)

/-- Both retained weight slots preserve multiplication by one scalar. -/
private theorem quadratic_scale (point : Barycentric) (scale : Rational) (values : Fin 4 → Fin 4 → Rational) :
    point.quadratic (fun row column => scale * values row column) = scale * point.quadratic values := by
  unfold Barycentric.quadratic
  calc
    _ = point.affine (fun row => scale * point.affine (values row)) :=
      sumFin_congr (fun row => congrArg (fun value => point.weight row * value)
        (affine_scale point scale (values row)))
    _ = _ := affine_scale point scale _

/-- The original weighted affine vertex reading commutes with each accepted factor slot. -/
private theorem affine_factor {arity : Nat} (point : Barycentric) (vertices : Fin 4 → Fin arity → Rational)
    (slot : Option (Fin arity)) :
    point.affine (fun vertex => factor (vertices vertex) slot) =
      factor (fun axis => point.affine (fun vertex => vertices vertex axis)) slot := by
  cases slot with
  | none => exact affine_constant point 1
  | some axis => rfl

/-- The symmetric coefficient of one actual factor term reads that term at the original position. -/
private theorem pairTerm_eval {arity : Nat} (point : Barycentric) (vertices : Fin 4 → Fin arity → Rational)
    (term : Sparse.Quadratic.Term arity) :
    point.quadratic (fun row column => term.pair (vertices row) (vertices column)) =
      term.eval (fun axis => point.affine (fun vertex => vertices vertex axis)) := by
  let first := fun vertex => factor (vertices vertex) term.first
  let last := fun vertex => factor (vertices vertex) term.last
  let coordinate := fun axis => point.affine (fun vertex => vertices vertex axis)
  change point.quadratic
      (fun row column => term.coefficient * ((1 / 2 : Rational) *
        (first row * last column + last row * first column))) = term.eval coordinate
  rw [quadratic_scale, quadratic_scale, Barycentric.quadratic_add, Barycentric.quadratic_product,
    Barycentric.quadratic_product]
  have firstRead : point.affine first = factor coordinate term.first :=
    affine_factor point vertices term.first
  have lastRead : point.affine last = factor coordinate term.last :=
    affine_factor point vertices term.last
  rw [firstRead, lastRead]
  change term.coefficient * ((1 / 2 : Rational) *
      (factor coordinate term.first * factor coordinate term.last +
        factor coordinate term.last * factor coordinate term.first)) =
    term.coefficient * (factor coordinate term.first * factor coordinate term.last)
  calc
    _ = term.coefficient * (((1 / 2 : Rational) * (1 + 1)) *
        (factor coordinate term.first * factor coordinate term.last)) := by ring1
    _ = _ := by rw [show (1 / 2 : Rational) * (1 + 1) = 1 by decide +kernel, one_mul]

/-- The ordered sum of original factored terms preserves the exact quadratic readback. -/
private theorem pairTerms_eval {arity : Nat} (point : Barycentric) (vertices : Fin 4 → Fin arity → Rational) :
    (terms : List (Sparse.Quadratic.Term arity)) →
      point.quadratic (fun row column => pairTerms (vertices row) (vertices column) terms) =
        evaluateTerms (fun axis => point.affine (fun vertex => vertices vertex axis)) terms
  | [] => by
      change point.affine (fun _ => point.affine (fun _ => 0)) = 0
      rw [affine_constant, affine_constant]
  | first :: remaining => by
      change point.quadratic (fun row column =>
        first.pair (vertices row) (vertices column) + pairTerms (vertices row) (vertices column) remaining) = _
      rw [Barycentric.quadratic_add, pairTerm_eval, pairTerms_eval]
      rfl

/-- The compiled pair coefficients read the original sparse polynomial at its actual barycentric position. -/
public theorem sparseQuadratic_eval {equation : Sparse Rational 3} (saved : Sparse.Quadratic equation)
    (box : Box) (index : Fin 6) (point : Barycentric) :
    let vertex := fun row axis => box.tetrahedronCoordinate index axis row
    spatialEval equation (point.position (box.tetrahedronVertices index)) =
      point.quadratic (fun row column => saved.coefficient (vertex row) (vertex column)) := by
  let vertices := fun row axis => box.tetrahedronCoordinate index axis row
  let coordinates := fun axis => point.affine (fun row => vertices row axis)
  calc
    _ = equation.eval coordinates := by
      rw [box.tetrahedron_position_eq, spatialEval_coordinates equation coordinates]
    _ = evaluateTerms coordinates saved.terms := (saved.eval_eq coordinates).symm
    _ = _ := (pairTerms_eval point vertices saved.terms).symm

/-- Apply the compiled original sparse degree-two plan to one actual labeled tetrahedron face. -/
public def ofSparseQuadratic {equation : Sparse Rational 3} (saved : Sparse.Quadratic equation)
    {box : Box} {index : Fin 6} {labels : Fin 4 → Bool}
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) :
    FaceValueRange equation box index labels side :=
  let coordinates := fun row axis => box.tetrahedronCoordinate index axis row
  ofQuadratic side seed (fun row column => saved.coefficient (coordinates row) (coordinates column))
    (sparseQuadratic_eval saved box index)

/-- Compile an exact fallback from the degree-two terms of the supplied equation.

The coefficient plan is computed once for the entire equation. The
enclosure callback reuses it at every original tetrahedron visited.
-/
public def automatic (equation : Sparse Rational 3) : Option (Fallback equation) :=
  match Sparse.Quadratic.inspect equation with
  | .accepted saved => some (fun box index {_} side seed =>
      ofSparseQuadratic saved (box := box) (index := index) side seed)
  | .higherDegree _ => none

end Purelib.Geometry.Surfaces.Implicit.FaceValueRange
