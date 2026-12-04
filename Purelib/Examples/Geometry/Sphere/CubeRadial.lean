module

public import Purelib.Examples.Geometry.Polytope.Cube
public import Purelib.Geometry.Space.Polytope.Coverage
public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The unit-sphere equation on the twelve coned cube triangles -/

namespace Purelib.Examples.Geometry.Sphere.CubeRadial

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Examples.Geometry.Polytope
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Polytope (trianglePoint)
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original triangle indices in the six checked cube fans. -/
public abbrev Face := Fin Cube.body.entries.length

/-- Take the original unit cube to the ambient box with endpoints negative and positive two. -/
public def expand (point : Vector3 Rational) : Vector3 Rational :=
  ⟨4 * point.t - 2, 4 * point.r - 2, 4 * point.s - 2⟩

/-- Cone the displayed outer triangle from the origin in the original vertex order. -/
private def coned (first second third : Vector3 Rational) : Fin 4 → Vector3 Rational :=
  Fin.cases Vector3.zero (Fin.cases first (Fin.cases second (Fin.cases third Fin.elim0)))

/-- Each original cube boundary triangle is coned to the origin, which has vertex index zero. -/
public def vertices (face : Face) : Fin 4 → Vector3 Rational :=
  let triangle := Cube.body.triangulation.faces face
  coned (expand (Cube.body.positions triangle.first)) (expand (Cube.body.positions triangle.second))
    (expand (Cube.body.positions triangle.third))

/-- Only the three actual cube vertices belong to the outer face of the cone. -/
public def outer (index : Fin 4) : Bool :=
  Fin.cases false (fun _ => true) index

/-- The original sparse polynomial observed at each coned tetrahedron vertex. -/
public def values (face : Face) (index : Fin 4) : Rational :=
  Sphere.equation.eval (Sphere.environment (vertices face index))

/-- The sparse polynomial applied to a displayed vector reads its quadrance minus one. -/
private theorem level_eq (point : Vector3 Rational) :
    Sphere.equation.eval (Sphere.environment point) = point.quadrance - 1 := by
  cases point
  exact Sphere.equation_eval _

/-- The original vertex samples are negative one at the origin and eleven at every outer vertex. -/
public theorem values_eq (face : Face) (index : Fin 4) :
    values face index = if outer index then 11 else -1 := by
  have corners : ∀ index : Fin 8, (expand (Cube.body.positions index)).quadrance = 12 := by decide +kernel
  let triangle := Cube.body.triangulation.faces face
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun index => Fin.elim0 index)))) index
  · rw [values, level_eq]
    change ((Vector3.zero : Vector3 Rational).quadrance - 1) = -1
    decide +kernel
  · rw [values, level_eq]
    change (expand (Cube.body.positions triangle.first)).quadrance - 1 = 11
    rw [corners]
    decide +kernel
  · rw [values, level_eq]
    change (expand (Cube.body.positions triangle.second)).quadrance - 1 = 11
    rw [corners]
    decide +kernel
  · rw [values, level_eq]
    change (expand (Cube.body.positions triangle.third)).quadrance - 1 = 11
    rw [corners]
    decide +kernel

/-- The sum over the cone's four vertices has exactly the four displayed terms. -/
private theorem sumFour (values : Fin 4 → Rational) :
    sumFin values = values 0 + values 1 + values 2 + values 3 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
  change values 0 + (values 1 + (values 2 + (values 3 + 0))) = _
  ring1

/-- The outer triangle coordinates assign no weight to the center of the cone. -/
private def faceWeight (first second : Rational) : Fin 4 → Rational :=
  Fin.cases 0 (Fin.cases (1 - first - second) (Fin.cases first (Fin.cases second Fin.elim0)))

/-- The point on the original outer triangle with the supplied two affine coordinates. -/
private def facePoint (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) : Tetrahedron.Barycentric where
  weight := faceWeight first second
  nonnegative index :=
    Fin.cases (Basic.le_refl _) (Fin.cases (by
      change 0 ≤ (1 : Rational) - first - second
      rw [show (1 : Rational) - first - second = 1 - (first + second) from by ring1]
      exact Arithmetic.sub_nonneg_direct total) (Fin.cases a (Fin.cases b (fun index => Fin.elim0 index)))) index
  total := by
    rw [sumFour]
    change (0 : Rational) + (1 - first - second) + first + second = 1
    ring1

/-- The original radial fiber runs from the common center to an actual triangle point. -/
public def ray (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) : Tetrahedron.Fiber outer where
  first := Tetrahedron.Barycentric.vertex 0
  last := facePoint first second a b total
  first_off index side := by
    rw [Tetrahedron.Barycentric.vertex_weight, ite_eq_right]
    intro same
    cases same
    exact Bool.false_ne_true side
  last_off index side := by
    refine Fin.cases (fun _ => rfl) (fun _ side => False.elim (Bool.false_ne_true side.symm)) index side

/-- The outer endpoint's affine reading uses the three original triangle weights. -/
private theorem facePoint_affine (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (data : Fin 4 → Rational) :
    (facePoint first second a b total).affine data =
      (1 - first - second) * data 1 + first * data 2 + second * data 3 := by
  unfold Tetrahedron.Barycentric.affine
  rw [sumFour]
  change 0 * data 0 + (1 - first - second) * data 1 + first * data 2 + second * data 3 = _
  rw [zero_mul, zero_add]

/-- Expansion of an affine point uses the same weights on the expanded outer vertices. -/
private theorem facePoint_position (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (u v w : Vector3 Rational) :
    (facePoint first second a b total).position (coned (expand u) (expand v) (expand w)) =
      expand (Vector3.add u (Face.Chart.coordinates
        (Vector3.displacement u v) (Vector3.displacement u w) ⟨first, second⟩)) := by
  unfold Tetrahedron.Barycentric.position
  apply Vector3.ext
  all_goals
    dsimp only
    rw [facePoint_affine]
    rw [show coned (expand u) (expand v) (expand w) 1 = expand u by rfl,
      show coned (expand u) (expand v) (expand w) 2 = expand v by rfl,
      show coned (expand u) (expand v) (expand w) 3 = expand w by rfl]
    dsimp only [expand, Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.displacement]
    ring1

/-- The ambient endpoint of the same checked ray is in its original outer triangle. -/
public def endpoint (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) : Vector3 Rational :=
  (ray first second a b total).last.position (vertices face)

/-- The outward point is the uniform expansion of the original cube face chart. -/
public theorem endpoint_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    endpoint face first second a b total =
      expand (trianglePoint Cube.body.positions (Cube.body.triangulation.faces face) first second) := by
  let triangle := Cube.body.triangulation.faces face
  exact facePoint_position first second a b total
    (Cube.body.positions triangle.first) (Cube.body.positions triangle.second) (Cube.body.positions triangle.third)

/-- The vertex barycentric weights recover the same vertex in space. -/
private theorem vertex_position (index : Fin 4) (data : Fin 4 → Vector3 Rational) :
    (Tetrahedron.Barycentric.vertex index).position data = data index := by
  unfold Tetrahedron.Barycentric.position
  apply Vector3.ext
  · exact Tetrahedron.Barycentric.vertex_affine index (fun i => (data i).t)
  · exact Tetrahedron.Barycentric.vertex_affine index (fun i => (data i).r)
  · exact Tetrahedron.Barycentric.vertex_affine index (fun i => (data i).s)

/-- The center is the first spatial endpoint of every original tetrahedral fiber. -/
private theorem first_position (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    (ray first second a b total).first.position (vertices face) = Vector3.zero :=
  vertex_position 0 (vertices face)

/-- The first and last affine samples are the retained values negative one and eleven. -/
private theorem affine_endpoints (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    (ray first second a b total).first.affine (values face) = -1 ∧
      (ray first second a b total).last.affine (values face) = 11 := by
  constructor
  · exact (Tetrahedron.Barycentric.vertex_affine 0 _).trans (values_eq face 0)
  · change (facePoint first second a b total).affine (values face) = 11
    rw [facePoint_affine, values_eq face 1, values_eq face 2, values_eq face 3]
    change (1 - first - second) * 11 + first * 11 + second * 11 = 11
    ring1

/-- At any admissible tetrahedral clock the actual linear interpolant has value twelve times time minus one. -/
public theorem affine_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((ray first second a b total).atTime time lower upper).affine (values face) = 12 * time - 1 := by
  have endpoints := affine_endpoints face first second a b total
  rw [Tetrahedron.Fiber.atTime_affine, endpoints.1, endpoints.2]
  ring1

/-- The original piecewise-linear level crosses every coned fiber at the same clock. -/
public theorem affineZero_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    (ray first second a b total).affineZero (values face) = 1 / 12 := by
  have endpoints := affine_endpoints face first second a b total
  rw [Tetrahedron.Fiber.affineZero, endpoints.1, endpoints.2]
  decide +kernel

/-- A tetrahedral fiber point scales its actual outer endpoint by its original clock. -/
public theorem position_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((ray first second a b total).atTime time lower upper).position (vertices face) =
      Vector3.scale time (endpoint face first second a b total) := by
  rw [Tetrahedron.Fiber.atTime_position, first_position, Vector3.scale_zero]
  apply Vector3.ext <;> exact zero_add _

/-- The linear section is the scaled original closed cube, with the unchanged original triangle indices. -/
public theorem affineSection_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    let time : Rational := 1 / 12
    let point := (ray first second a b total).atTime time (by decide) (by decide)
    point.affine (values face) = 0 ∧
      point.position (vertices face) = Vector3.scale time (endpoint face first second a b total) := by
  exact ⟨(affine_eq _ _ _ a b total _ _ _).trans (by decide +kernel), position_eq _ _ _ a b total _ _ _⟩

/-- Restrict the original sparse sphere equation along the same coned tetrahedral fiber. -/
public def clock (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) : Rational → Rational :=
  (ray first second a b total).restrict (vertices face) (fun point => Sphere.equation.eval (Sphere.environment point))

/-- The curved restriction reads the square of the clock times the ambient endpoint quadrance minus one. -/
public theorem clock_eq (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    clock face first second a b total time = time ^ 2 * (endpoint face first second a b total).quadrance - 1 := by
  rw [clock, Tetrahedron.Fiber.restrict_atTime _ _ _ time lower upper,
    position_eq, level_eq, Vector3.quadrance_scale]

/-- Each signed coordinate of the expanded cube lies between negative and positive two. -/
private theorem expand_bounds {value : Rational} (bounds : 0 ≤ value ∧ value ≤ 1) :
    -2 ≤ 4 * value - 2 ∧ 4 * value - 2 ≤ 2 := by
  have nonnegative := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide) bounds.1
  have atMost := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 (show (0 : Rational) ≤ 4 by decide)
  constructor
  · have ordered := Arithmetic.add_le_add_right_direct nonnegative (-2)
    rw [zero_add] at ordered
    exact ordered
  · have ordered := Arithmetic.add_le_add_right_direct atMost (-2)
    exact ordered.trans (by decide)

/-- Squaring a coordinate in the signed ambient box gives a bound of four. -/
private theorem square_le_of_signed {value radius : Rational}
    (lower : -radius ≤ value) (upper : value ≤ radius) : value ^ 2 ≤ radius ^ 2 := by
  have first := Arithmetic.sub_nonneg_direct lower
  have last := Arithmetic.sub_nonneg_direct upper
  apply Arithmetic.le_of_sub_nonneg_direct
  calc
    0 ≤ (value - -radius) * (radius - value) := Arithmetic.mul_nonneg_direct first last
    _ = radius ^ 2 - value ^ 2 := by ring1

/-- The vector quadrance is the sum of its three coordinate squares. -/
private theorem quadrance_eq (point : Vector3 Rational) :
    point.quadrance = point.t ^ 2 + point.r ^ 2 + point.s ^ 2 := by
  unfold Vector3.quadrance Vector3.dot
  ring1

/-- Each individual coordinate contributes at most the whole nonnegative quadrance. -/
private theorem squares_le_quadrance (point : Vector3 Rational) :
    point.t ^ 2 ≤ point.quadrance ∧ point.r ^ 2 ≤ point.quadrance ∧ point.s ^ 2 ≤ point.quadrance := by
  rw [quadrance_eq]
  have first := Arithmetic.sq_nonneg_direct point.t
  have second := Arithmetic.sq_nonneg_direct point.r
  have third := Arithmetic.sq_nonneg_direct point.s
  have firstPair := Arithmetic.add_le_add_direct (Basic.le_refl (point.t ^ 2)) second
  have secondPair := Arithmetic.add_le_add_direct first (Basic.le_refl (point.r ^ 2))
  have both := Arithmetic.add_le_add_direct first second
  rw [add_zero] at firstPair
  rw [zero_add] at secondPair both
  have prefixLe := Arithmetic.add_le_add_direct (Basic.le_refl (point.t ^ 2 + point.r ^ 2)) third
  have lastLe := Arithmetic.add_le_add_direct both (Basic.le_refl (point.s ^ 2))
  rw [add_zero] at prefixLe
  rw [zero_add] at lastLe
  exact ⟨firstPair.trans prefixLe, secondPair.trans prefixLe, lastLe⟩

/-- Every ray endpoint has quadrance between four and twelve.

The signed ambient cube bounds all three coordinates. At least one actual
coordinate equals a cube endpoint and contributes exactly four.
-/
public theorem endpoint_quadrance (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    4 ≤ (endpoint face first second a b total).quadrance ∧
      (endpoint face first second a b total).quadrance ≤ 12 := by
  let unit := trianglePoint Cube.body.positions (Cube.body.triangulation.faces face) first second
  have boundary := (Cube.prepared.boundary_iff_triangle unit).mpr
    ⟨face, first, second, a, b, total, rfl⟩
  obtain ⟨⟨t, r, s⟩, side⟩ := (Cube.boundary_iff_coordinates unit).mp boundary
  rw [endpoint_eq]
  change 4 ≤ (expand unit).quadrance ∧ (expand unit).quadrance ≤ 12
  constructor
  · have bounds := squares_le_quadrance (expand unit)
    have square (value : Rational) (side : value = 0 ∨ value = 1) : (4 * value - 2) ^ 2 = 4 := by
      rcases side with rfl | rfl <;> decide +kernel
    rcases side with ht | ht | hr | hr | hs | hs
    · exact (square unit.t (.inl ht)) ▸ bounds.1
    · exact (square unit.t (.inr ht)) ▸ bounds.1
    · exact (square unit.r (.inl hr)) ▸ bounds.2.1
    · exact (square unit.r (.inr hr)) ▸ bounds.2.1
    · exact (square unit.s (.inl hs)) ▸ bounds.2.2
    · exact (square unit.s (.inr hs)) ▸ bounds.2.2
  · rw [quadrance_eq]
    have bound (value : Rational) (inside : 0 ≤ value ∧ value ≤ 1) : (4 * value - 2) ^ 2 ≤ 4 := by
      exact (square_le_of_signed (expand_bounds inside).1 (expand_bounds inside).2).trans (by decide)
    exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bound _ t) (bound _ r))
      (bound _ s)).trans (by decide)

/-- The original quadratic difference has its exact rational secant factor. -/
public theorem clock_difference (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) (before after : Rational) (lower : 0 ≤ before)
    (ordered : before ≤ after) (upper : after ≤ 1) :
    clock face first second a b total after - clock face first second a b total before =
      (after - before) * ((before + after) * (endpoint face first second a b total).quadrance) := by
  rw [clock_eq face first second a b total after (lower.trans ordered) upper,
    clock_eq face first second a b total before lower (ordered.trans upper)]
  ring1

/-- On the original positive subinterval the oriented secant factor is uniformly at least one. -/
public theorem clock_secant_lower (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) {before after : Rational} (lower : 1 / 8 ≤ before) (order : before ≤ after) :
    1 ≤ (before + after) * (endpoint face first second a b total).quadrance := by
  have quarter : (1 : Rational) / 4 ≤ before + after :=
    (show (1 : Rational) / 4 ≤ 1 / 8 + 1 / 8 by decide).trans
      (Arithmetic.add_le_add_direct lower (lower.trans order))
  have nonnegative : 0 ≤ before + after := (show (0 : Rational) ≤ 1 / 4 by decide).trans quarter
  exact (show (1 : Rational) ≤ (1 / 4) * 4 by decide).trans
    (Arithmetic.mul_le_mul_direct quarter (endpoint_quadrance face first second a b total).1
      (by decide) nonnegative)

/-- The original sparse polynomial is strictly increasing on the retained positive clock subinterval. -/
public theorem clock_lt (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) {before after : Rational} (lower : 1 / 8 ≤ before)
    (upper : after ≤ 1) (order : before < after) :
    clock face first second a b total before < clock face first second a b total after := by
  apply Arithmetic.lt_of_sub_pos_direct
  rw [clock_difference face first second a b total before after ((show (0 : Rational) ≤ 1 / 8 by decide).trans lower)
    order.le upper]
  exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct order)
    ((show (0 : Rational) < 1 by decide).trans_le (clock_secant_lower face first second a b total lower order.le))

/-- The original interval retains both strict polynomial signs without requiring a rational sphere intersection. -/
public def bracket (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) : Bracket (clock face first second a b total) 0 := by
  let bounds : Bounds := ⟨1 / 8, 1, by decide⟩
  apply Bracket.ofInterval _ 0 bounds
  · change clock face first second a b total (1 / 8) ≤ 0
    rw [clock_eq _ _ _ _ _ _ _ (by decide) (by decide)]
    have ordered := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (endpoint_quadrance face first second a b total).2 (Arithmetic.sq_nonneg_direct (1 / 8))
    exact (Arithmetic.sub_le_sub_right_direct ordered 1).trans (by decide)
  · change 0 ≤ clock face first second a b total 1
    rw [clock_eq _ _ _ _ _ _ _ (by decide) (by decide)]
    have ordered := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (endpoint_quadrance face first second a b total).1 (Arithmetic.sq_nonneg_direct 1)
    exact (show (0 : Rational) ≤ (1 : Rational) ^ 2 * 4 - 1 by decide).trans
      (Arithmetic.sub_le_sub_right_direct ordered 1)

/-- The original checked bracket uses exactly the indicated positive clock bounds. -/
public theorem bracket_interval (face : Face) (first second : Rational) (a : 0 ≤ first) (b : 0 ≤ second)
    (total : first + second ≤ 1) :
    (bracket face first second a b total).interval = ⟨1 / 8, 1, by decide⟩ := by
  unfold bracket Bracket.ofInterval Bracket.ofValues
  rfl

/-- The largest signed coordinate magnitude of an original point. -/
private def radius (point : Vector3 Rational) : Rational :=
  max (Fraction.abs point.t) (max (Fraction.abs point.r) (Fraction.abs point.s))

/-- All original coordinates lie between the signed bounds from the same radius. -/
private theorem radius_bounds (point : Vector3 Rational) :
    (-radius point ≤ point.t ∧ point.t ≤ radius point) ∧
      (-radius point ≤ point.r ∧ point.r ≤ radius point) ∧
      (-radius point ≤ point.s ∧ point.s ≤ radius point) := by
  have recover (value : Rational) (bound : Fraction.abs value ≤ radius point) :
      -radius point ≤ value ∧ value ≤ radius point := by
    have negative := Arithmetic.neg_le_neg_direct ((Basic.le_max_right value (-value)).trans bound)
    rw [neg_neg] at negative
    exact ⟨negative, (Basic.le_max_left value (-value)).trans bound⟩
  have finalPair := Basic.le_max_right (Fraction.abs point.t) (max (Fraction.abs point.r) (Fraction.abs point.s))
  exact ⟨recover _ (Basic.le_max_left _ _), recover _ ((Basic.le_max_left _ _).trans finalPair),
    recover _ ((Basic.le_max_right _ _).trans finalPair)⟩

/-- A rational maximum is one of its two original arguments. -/
private theorem max_choice (left right : Rational) : max left right = left ∨ max left right = right := by
  rcases Basic.le_total left right with earlier | later
  · exact .inr (Basic.max_eq_right earlier)
  · exact .inl (Basic.max_eq_left later)

/-- Some signed coordinate attains the same retained radius. -/
private theorem radius_choice (point : Vector3 Rational) :
    radius point = point.t ∨ radius point = -point.t ∨ radius point = point.r ∨
      radius point = -point.r ∨ radius point = point.s ∨ radius point = -point.s := by
  unfold radius
  rcases max_choice (Fraction.abs point.t) (max (Fraction.abs point.r) (Fraction.abs point.s)) with first | others
  · rw [first]
    rcases max_choice point.t (-point.t) with positive | negative
    · exact .inl positive
    · exact .inr (.inl negative)
  · rw [others]
    rcases max_choice (Fraction.abs point.r) (Fraction.abs point.s) with second | third
    · rw [second]
      rcases max_choice point.r (-point.r) with positive | negative
      · exact .inr (.inr (.inl positive))
      · exact .inr (.inr (.inr (.inl negative)))
    · rw [third]
      rcases max_choice point.s (-point.s) with positive | negative
      · exact .inr (.inr (.inr (.inr (.inl positive))))
      · exact .inr (.inr (.inr (.inr (.inr negative))))

/-- Unit quadrance bounds the nonzero radius between one half and one. -/
private theorem radius_unit (point : Vector3 Rational) (unit : point.quadrance = 1) :
    1 / 2 ≤ radius point ∧ radius point ≤ 1 := by
  constructor
  · by_cases lower : (1 : Rational) / 2 ≤ radius point
    · exact lower
    · have upper := (Basic.le_total (radius point) (1 / 2)).resolve_right lower
      have negative := Arithmetic.neg_le_neg_direct upper
      have bound (value : Rational) (inside : -radius point ≤ value ∧ value ≤ radius point) :
          value ^ 2 ≤ (1 : Rational) / 4 :=
        (square_le_of_signed (negative.trans inside.1) (inside.2.trans upper)).trans (by decide)
      obtain ⟨t, r, s⟩ := radius_bounds point
      have total := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bound _ t) (bound _ r)) (bound _ s)
      rw [← quadrance_eq, unit] at total
      exact False.elim ((show ¬((1 : Rational) ≤ 1 / 4 + 1 / 4 + 1 / 4) by decide) total)
  · have maximum (value : Rational) (squared : value ^ 2 ≤ (1 : Rational) ^ 2) : Fraction.abs value ≤ 1 := by
      have positive := Arithmetic.le_of_sq_le_sq_direct (by decide) squared
      have negative := Arithmetic.neg_le_neg_direct (Arithmetic.neg_le_of_sq_le_sq_direct (by decide) squared)
      rw [neg_neg] at negative
      exact Basic.max_le positive negative
    obtain ⟨t, r, s⟩ := squares_le_quadrance point
    rw [unit] at t r s
    have squaredOne : (1 : Rational) ^ 2 = 1 := by decide +kernel
    rw [← squaredOne] at t r s
    exact Basic.max_le (maximum _ t) (Basic.max_le (maximum _ r) (maximum _ s))

/-- Affine normalization sends the signed coordinate interval to the unit interval. -/
private def normalizeCoordinate (scale coord : Rational) : Rational :=
  (coord + scale) / (2 * scale)

/-- Normalizing a signed coordinate stays within the original unit cube chart. -/
private theorem normalize_bounds {scale coord : Rational} (positive : 0 < scale)
    (inside : -scale ≤ coord ∧ coord ≤ scale) :
    0 ≤ normalizeCoordinate scale coord ∧ normalizeCoordinate scale coord ≤ 1 := by
  have denom := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide) positive
  constructor
  · apply Field.div_nonneg_direct _ denom.le
    calc
      0 ≤ coord - -scale := Arithmetic.sub_nonneg_direct inside.1
      _ = coord + scale := by ring1
  · apply (Field.div_le_iff_pos denom).mpr
    calc
      coord + scale ≤ scale + scale := Arithmetic.add_le_add_right_direct inside.2 scale
      _ = 1 * (2 * scale) := by ring1

/-- The normalized unit cube point which identifies the same outward ray. -/
public def normalize (point : Vector3 Rational) : Vector3 Rational :=
  ⟨normalizeCoordinate (radius point) point.t, normalizeCoordinate (radius point) point.r,
    normalizeCoordinate (radius point) point.s⟩

/-- The radius equals an attained signed coordinate, so normalization hits an original cube face. -/
private theorem normalize_boundary (point : Vector3 Rational) (unit : point.quadrance = 1) :
    Cube.body.Boundary (normalize point) := by
  have pos := (show (0 : Rational) < 1 / 2 by decide).trans_le (radius_unit point unit).1
  have denom := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide) pos
  have zeroCoordinate {coord : Rational} (signed : radius point = -coord) :
      normalizeCoordinate (radius point) coord = 0 := by
    change (coord + radius point) / (2 * radius point) = 0
    rw [show coord + radius point = 0 by rw [signed]; ring1]
    exact Purelib.Data.Rat.Fraction.Field.zero_div_direct _
  have oneCoordinate {coord : Rational} (signed : radius point = coord) :
      normalizeCoordinate (radius point) coord = 1 := by
    change (coord + radius point) / (2 * radius point) = 1
    rw [show coord + radius point = 2 * radius point by rw [signed]; ring1]
    change (2 * radius point) * (2 * radius point)⁻¹ = 1
    exact Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _ denom.ne'
  obtain ⟨t, r, s⟩ := radius_bounds point
  apply (Cube.boundary_iff_coordinates (normalize point)).mpr
  refine ⟨⟨normalize_bounds pos t, normalize_bounds pos r, normalize_bounds pos s⟩, ?_⟩
  rcases radius_choice point with side | side | side | side | side | side
  · exact .inr (.inl (oneCoordinate side))
  · exact .inl (zeroCoordinate side)
  · exact .inr (.inr (.inr (.inl (oneCoordinate side))))
  · exact .inr (.inr (.inl (zeroCoordinate side)))
  · exact .inr (.inr (.inr (.inr (.inr (oneCoordinate side)))))
  · exact .inr (.inr (.inr (.inr (.inl (zeroCoordinate side)))))

/-- The original clock of a unit sphere point on its normalized cube ray. -/
public def zeroTime (point : Vector3 Rational) : Rational :=
  radius point / 2

/-- Every spherical zero is strictly inside the positive clock bracket. -/
private theorem zeroTime_inside (point : Vector3 Rational) (unit : point.quadrance = 1) :
    (1 : Rational) / 8 ≤ zeroTime point ∧ zeroTime point ≤ 1 := by
  unfold zeroTime
  have positive : (0 : Rational) < 2 := by decide
  exact ⟨(Field.le_div_iff_pos positive).mpr
    ((show (1 : Rational) / 8 * 2 ≤ 1 / 2 by decide).trans (radius_unit point unit).1),
    (Field.div_le_iff_pos positive).mpr ((radius_unit point unit).2.trans (by decide))⟩

/-- The original clock undoes the signed-coordinate normalization in the physical cube. -/
private theorem recompose (point : Vector3 Rational) (unit : point.quadrance = 1) :
    Vector3.scale (zeroTime point) (expand (normalize point)) = point := by
  let scale := radius point
  have positive : 0 < scale := (show (0 : Rational) < 1 / 2 by decide).trans_le (radius_unit point unit).1
  have denom := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide) positive
  have coord (value : Rational) :
      (scale / 2) * (4 * normalizeCoordinate scale value - 2) = value := by
    let part := (value + scale) / (2 * scale)
    have half : (2 : Rational)⁻¹ * 2 = 1 := by decide +kernel
    change (scale * (2 : Rational)⁻¹) * (4 * part - 2) = value
    calc
      _ = ((2 : Rational)⁻¹ * 2) * (part * (2 * scale) - scale) := by ring1
      _ = value := by
        rw [half, one_mul]
        change (value + scale) / (2 * scale) * (2 * scale) - scale = value
        rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denom.ne']
        ring1
  exact Vector3.ext (coord point.t) (coord point.r) (coord point.s)

/-- Find the original fan occurrence of an arbitrary rational zero using the bounded original cube scan. -/
public def locate (point : Vector3 Rational) (zero : Sphere.equation.eval (Sphere.environment point) = 0) :
    (face : Face) × Cube.body.FacePreimage face (normalize point) :=
  Cube.prepared.locate (normalize point) (normalize_boundary point ((Sphere.equation_zero_iff_unit point).mp zero))

/-- Every rational zero has its exact original location on one of the twelve checked rays.

The point retains the original face chosen by the finite cube scan. The
clock in the original positive bracket evaluates the polynomial to zero
and gives the input point in the same coned tetrahedron.
-/
public theorem locate_readback (point : Vector3 Rational) (zero : Sphere.equation.eval (Sphere.environment point) = 0) :
    let found := locate point zero
    let native := Radial.map.eval found.2.2.val
    ∃ (a : 0 ≤ native.x) (b : 0 ≤ native.y) (total : native.x + native.y ≤ 1)
      (lower : 0 ≤ zeroTime point) (upper : zeroTime point ≤ 1),
      (bracket found.1 native.x native.y a b total).interval.Contains (zeroTime point) ∧
      clock found.1 native.x native.y a b total (zeroTime point) = 0 ∧
      ((ray native.x native.y a b total).atTime (zeroTime point) lower upper).position (vertices found.1) = point := by
  let found := locate point zero
  let native := Radial.map.eval found.2.2.val
  have inside : 0 ≤ native.x ∧ 0 ≤ native.y ∧ native.x + native.y ≤ 1 :=
    (Radial.contains_iff _).mp (Radial.contains found.2.2.val found.2.2.property.2.2.1.1
      found.2.2.property.2.2.1.2.1 found.2.2.property.2.2.1.2.2.1 found.2.2.property.2.2.1.2.2.2)
  let a := inside.1
  let b := inside.2.1
  let total := inside.2.2
  have unit := (Sphere.equation_zero_iff_unit point).mp zero
  have interval := zeroTime_inside point unit
  have lower := (show (0 : Rational) ≤ 1 / 8 by decide).trans interval.1
  have image : ((ray native.x native.y a b total).atTime (zeroTime point) lower interval.2).position
      (vertices found.1) = point := by
    rw [position_eq, endpoint_eq, ← Cube.body.facePosition_triangle found.1 native, found.2.2.property.2.2.2.2]
    exact recompose point unit
  refine ⟨a, b, total, lower, interval.2, ?_, ?_, image⟩
  · rw [bracket_interval]
    exact interval
  · rw [clock, Tetrahedron.Fiber.restrict_atTime _ _ _ _ lower interval.2, image]
    exact zero

/-- The affine section's retained incidence gives Euler characteristic two. -/
public theorem euler : Cube.body.triangulation.eulerCharacteristic = 2 :=
  Cube.euler

end Purelib.Examples.Geometry.Sphere.CubeRadial
