module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
public import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Global edge keys for vertices of a linear implicit mesh

Each crossing is keyed by its two original ambient mesh vertices, in the
order from negative to positive. Evaluating either local occurrence of
that edge produces the same rational point of the interpolated section.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- A section vertex retains the original ambient edge and its two opposite value signs. -/
public abbrev EdgeRoot {ambientCount : Nat} (values : Fin ambientCount → Rational) : Type :=
  { edge : Stokes.OrientedEdge ambientCount // values edge.start < 0 ∧ 0 < values edge.finish }

namespace EdgeRoot

variable {ambientCount : Nat} {values : Fin ambientCount → Rational}

/-- Keep the global original endpoints of a locally selected sign-changing edge. -/
@[expose] public def ofTetrahedron (ambient : Fin 4 → Fin ambientCount) (first last : Fin 4)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) : EdgeRoot values :=
  ⟨⟨ambient first, ambient last⟩, negative, positive⟩

/-- The local-to-global key reads the exact two original tetrahedral endpoint indices. -/
public theorem ofTetrahedron_endpoints (ambient : Fin 4 → Fin ambientCount) (first last : Fin 4)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) :
    let key := ofTetrahedron ambient first last negative positive
    key.val.start = ambient first ∧ key.val.finish = ambient last :=
  ⟨rfl, rfl⟩

/-- Read the rational clock of the linear interpolant's zero on the original oriented edge. -/
@[expose] public def clock (edge : EdgeRoot values) : Rational :=
  -(values edge.val.start) / (values edge.val.finish - values edge.val.start)

/-- The original values of opposite sign put the crossing strictly inside its edge. -/
public theorem clock_inside (edge : EdgeRoot values) : 0 < edge.clock ∧ edge.clock < 1 := by
  let first := values edge.val.start
  let last := values edge.val.finish
  have gap := Arithmetic.sub_pos_direct (edge.property.1.trans edge.property.2)
  have numerator := Arithmetic.neg_lt_neg_direct edge.property.1
  rewrite [neg_zero] at numerator
  refine ⟨Field.div_pos_direct numerator gap, (Field.div_lt_iff_pos gap).mpr ?_⟩
  change -first < 1 * (last - first)
  calc
    -first < last + -first := by
      have shifted := Arithmetic.add_lt_add_right_direct edge.property.2 (-first)
      rewrite [zero_add] at shifted
      exact shifted
    _ = _ := by ring1

/-- A key made from local tetrahedral indices uses the original endpoint values for its clock. -/
public theorem clock_ofTetrahedron (ambient : Fin 4 → Fin ambientCount) (first last : Fin 4)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) :
    (ofTetrahedron ambient first last negative positive).clock =
      -(values (ambient first)) / (values (ambient last) - values (ambient first)) := (rfl)

/-- Read the linear section point at its original global edge endpoints. -/
public def position (edge : EdgeRoot values) (positions : Fin ambientCount → Vector3 Rational) : Vector3 Rational :=
  let time := edge.clock
  Vector3.add (Vector3.scale (1 - time) (positions edge.val.start))
    (Vector3.scale time (positions edge.val.finish))

/-- The original key position reads its endpoints at the same retained clock. -/
public theorem position_eq (edge : EdgeRoot values) (positions : Fin ambientCount → Vector3 Rational) :
    edge.position positions =
      Vector3.add (Vector3.scale (1 - edge.clock) (positions edge.val.start))
        (Vector3.scale edge.clock (positions edge.val.finish)) := (rfl)

/-- The original key's endpoints are exactly the two selected local tetrahedral vertices. -/
public theorem position_at_tetrahedron_edge (ambient : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational) (first last : Fin 4)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) :
    let key := ofTetrahedron ambient first last negative positive
    key.position positions =
      Vector3.add (Vector3.scale (1 - key.clock) (positions (ambient first)))
        (Vector3.scale key.clock (positions (ambient last))) := (rfl)

/-- An affine scalar supported at one vertex evaluates at that same single vertex. -/
private theorem weighted_single (scale : Rational) (selected : Fin 4) (entries : Fin 4 → Rational) :
    sumFin (fun index => (if index = selected then scale else 0) * entries index) = scale * entries selected := by
  calc
    _ = sumFin (fun index => if index = selected then scale * entries index else 0) := by
      apply sumFin_congr
      intro index
      by_cases selectedHere : index = selected
      · rewrite [ite_eq_left selectedHere, ite_eq_left selectedHere]
        rfl
      · rewrite [ite_eq_right selectedHere, ite_eq_right selectedHere]
        exact zero_mul _
    _ = _ := sumFin_ite_eq selected (fun index => scale * entries index)

/-- Two original edge weights read exactly the global edge-root position at the same indexed vertices. -/
public theorem position_of_weights (ambient : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational) (first last : Fin 4)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) (point : Barycentric)
    (weights : ∀ index, let time := -(values (ambient first)) / (values (ambient last) - values (ambient first))
      point.weight index =
        (if index = first then (1 - time) else 0) + (if index = last then time else 0)) :
    point.position (fun index => positions (ambient index)) =
      (ofTetrahedron ambient first last negative positive).position positions := by
  let time := -(values (ambient first)) / (values (ambient last) - values (ambient first))
  have reading (entries : Fin 4 → Rational) :
      point.affine entries = (1 - time) * entries first + time * entries last := by
    change sumFin (fun index => point.weight index * entries index) = _
    calc
      _ = sumFin (fun index =>
          (if index = first then (1 - time) else 0) * entries index +
            (if index = last then time else 0) * entries index) := by
        apply sumFin_congr
        intro index
        rewrite [weights]
        change ((if index = first then (1 - time) else 0) +
          (if index = last then time else 0)) * entries index = _
        exact add_mul _ _ _
      _ = _ := by
        rewrite [sumFin_add, weighted_single, weighted_single]
        rfl
  apply Vector3.ext
  · exact reading (fun index => (positions (ambient index)).t)
  · exact reading (fun index => (positions (ambient index)).r)
  · exact reading (fun index => (positions (ambient index)).s)

/-- A local edge crossing reads exactly the global edge-root position at the same indexed vertices. -/
public theorem position_ofTetrahedron (ambient : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational) {labels : Fin 4 → Bool}
    (first last : Fin 4) (firstLabel : labels first = false) (lastLabel : labels last = true)
    (negative : values (ambient first) < 0) (positive : 0 < values (ambient last)) :
    (Fiber.affineEdgePoint first last firstLabel lastLabel (fun index => values (ambient index))
      negative positive).position (fun index => positions (ambient index)) =
      (ofTetrahedron ambient first last negative positive).position positions :=
  position_of_weights ambient positions first last negative positive _
    (Fiber.affineEdgePoint_weight first last firstLabel lastLabel
      (fun index => values (ambient index)) negative positive)

end EdgeRoot

end Purelib.Geometry.Surfaces.Implicit
