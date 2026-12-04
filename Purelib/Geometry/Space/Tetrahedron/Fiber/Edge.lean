module

public import Purelib.Geometry.Space.Tetrahedron.Fiber

/-!
# Crossings of the linear interpolant on tetrahedron edges

The original negative and positive vertices specify a particular
complementary-face fiber. Its affine crossing is a closed tetrahedral
point supported on those same two vertices.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace Barycentric

/-- Give all barycentric mass to the selected original vertex. -/
public def vertex (selected : Fin 4) : Barycentric where
  weight index := if index = selected then 1 else 0
  nonnegative index := by
    split
    · decide
    · exact Basic.le_refl _
  total := sumFin_ite_eq selected (fun _ => 1)

/-- A tetrahedron vertex has weight one at exactly its original index. -/
public theorem vertex_weight (selected index : Fin 4) :
    (vertex selected).weight index = (if index = selected then 1 else 0) := (rfl)

/-- An affine reading at a tetrahedron vertex is its original vertex value. -/
public theorem vertex_affine (selected : Fin 4) (values : Fin 4 → Rational) :
    (vertex selected).affine values = values selected := by
  change sumFin (fun index => (if index = selected then 1 else 0) * values index) = _
  calc
    _ = sumFin (fun index => if index = selected then values index else 0) := by
      apply sumFin_congr
      intro index
      by_cases same : index = selected
      · rewrite [ite_eq_left same, ite_eq_left same]
        exact one_mul _
      · rewrite [ite_eq_right same, ite_eq_right same]
        exact zero_mul _
    _ = _ := sumFin_ite_eq selected values

/-- The barycentric point supported on one vertex gives that vertex's original spatial position. -/
public theorem vertex_position (selected : Fin 4) (vertices : Fin 4 → Vector3 Rational) :
    (vertex selected).position vertices = vertices selected := by
  apply Vector3.ext
  · exact vertex_affine selected (fun index => (vertices index).t)
  · exact vertex_affine selected (fun index => (vertices index).r)
  · exact vertex_affine selected (fun index => (vertices index).s)

end Barycentric

namespace Fiber

variable {labels : Fin 4 → Bool}

/-- Use two original vertices with opposite labels as the endpoints of a fiber. -/
public def ofEdge (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) : Fiber labels where
  first := Barycentric.vertex first
  last := Barycentric.vertex last
  first_off index other := by
    rewrite [Barycentric.vertex_weight]
    apply ite_eq_right
    intro same
    exact Bool.false_ne_true (firstLabel.symm.trans ((congrArg labels same).symm.trans other))
  last_off index other := by
    rewrite [Barycentric.vertex_weight]
    apply ite_eq_right
    intro same
    exact Bool.false_ne_true (other.symm.trans ((congrArg labels same).trans lastLabel))

/-- The two affine endpoint readings are the values at the original two edge indices. -/
public theorem ofEdge_affine (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (values : Fin 4 → Rational) :
    let edge := ofEdge first last firstLabel lastLabel
    edge.first.affine values = values first ∧ edge.last.affine values = values last :=
  ⟨Barycentric.vertex_affine first values, Barycentric.vertex_affine last values⟩

/-- The two spatial endpoints of an edge fiber are its original vertices. -/
public theorem ofEdge_position (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (vertices : Fin 4 → Vector3 Rational) :
    let edge := ofEdge first last firstLabel lastLabel
    edge.first.position vertices = vertices first ∧ edge.last.position vertices = vertices last :=
  ⟨Barycentric.vertex_position first vertices, Barycentric.vertex_position last vertices⟩

/-- Every clock on the original edge is supported on its original endpoint indices. -/
public theorem ofEdge_atTime_weight (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (index : Fin 4) :
    ((ofEdge first last firstLabel lastLabel).atTime time lower upper).weight index =
      (if index = first then (1 - time) else 0) + (if index = last then time else 0) := by
  rewrite [atTime_weight]
  change (1 - time) * (Barycentric.vertex first).weight index +
    time * (Barycentric.vertex last).weight index = _
  rewrite [Barycentric.vertex_weight, Barycentric.vertex_weight]
  have scale (selected : Fin 4) (factor : Rational) :
      factor * (if index = selected then 1 else 0) = (if index = selected then factor else 0) := by
    by_cases same : index = selected
    · rewrite [ite_eq_left same, ite_eq_left same]
      exact mul_one _
    · rewrite [ite_eq_right same, ite_eq_right same]
      exact mul_zero _
  rewrite [scale first, scale last]
  rfl

/-- Compute the vertex of the linear zero section on an original sign-changing edge. -/
public def affineEdgePoint (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (values : Fin 4 → Rational)
    (negative : values first < 0) (positive : 0 < values last) : Barycentric :=
  let edge := ofEdge first last firstLabel lastLabel
  let endpointValues := ofEdge_affine first last firstLabel lastLabel values
  let inside := edge.affineZero_inside values (endpointValues.1.symm ▸ negative) (endpointValues.2.symm ▸ positive)
  edge.atTime (edge.affineZero values) inside.1.le inside.2.le

/-- The original edge crossing vanishes under the same original affine interpolant. -/
public theorem affineEdgePoint_eval (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (values : Fin 4 → Rational)
    (negative : values first < 0) (positive : 0 < values last) :
    (affineEdgePoint first last firstLabel lastLabel values negative positive).affine values = 0 := by
  let edge := ofEdge first last firstLabel lastLabel
  have endpointValues := ofEdge_affine first last firstLabel lastLabel values
  exact edge.affineZero_eval values (endpointValues.1.symm ▸ negative) (endpointValues.2.symm ▸ positive)

/-- The crossing weights depend only on the two retained endpoint values and their original indices. -/
public theorem affineEdgePoint_weight (first last : Fin 4) (firstLabel : labels first = false)
    (lastLabel : labels last = true) (values : Fin 4 → Rational)
    (negative : values first < 0) (positive : 0 < values last) (index : Fin 4) :
    let time := -(values first) / (values last - values first)
    (affineEdgePoint first last firstLabel lastLabel values negative positive).weight index =
      (if index = first then (1 - time) else 0) + (if index = last then time else 0) := by
  dsimp only [affineEdgePoint]
  rewrite [ofEdge_atTime_weight]
  have endpointValues := ofEdge_affine first last firstLabel lastLabel values
  dsimp only [affineZero]
  rewrite [endpointValues.1, endpointValues.2]
  rfl

end Fiber

end Purelib.Geometry.Space.Tetrahedron
