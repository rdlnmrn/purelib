module

public import Purelib.Geometry.Space.Polytope.Turning
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
-- Reduce the original anchored facet fan and edge cycles for the finite cube checks.
import Purelib.Geometry.Space.Polytope.Boundary
-- Reduce the actual endpoint gluing in the execution check for the closed cube.
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation -- shake: keep
-- Reduce the bounded occurrence matching used by the same computed gluing.
import Purelib.Data.List.Permutation -- shake: keep
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The unit cube from six original square facets -/

namespace Purelib.Examples.Geometry.Polytope.Cube

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Polytope
open Purelib.Geometry.Space
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- The original cube vertices use the three binary coordinates of each label. -/
@[expose] public def positions : VectorData (Vector3 Rational) 8 := vectorOfFn fun vertex =>
  ⟨if vertex.val % 2 = 0 then 0 else 1,
    if vertex.val / 2 % 2 = 0 then 0 else 1,
    if vertex.val / 4 = 0 then 0 else 1⟩

/-- The cyclic outward squares are the lower and upper faces in each of the three coordinate directions. -/
@[expose] public def facet (face : Fin 6) : Facet 8 :=
  if face.val = 0 then ⟨0, 2, 3, [1], ⟨0, 0, -1⟩⟩
  else if face.val = 1 then ⟨4, 5, 7, [6], ⟨0, 0, 1⟩⟩
  else if face.val = 2 then ⟨0, 1, 5, [4], ⟨0, -1, 0⟩⟩
  else if face.val = 3 then ⟨2, 6, 7, [3], ⟨0, 1, 0⟩⟩
  else if face.val = 4 then ⟨0, 4, 6, [2], ⟨-1, 0, 0⟩⟩
  else ⟨1, 3, 7, [5], ⟨1, 0, 0⟩⟩

/-- The original cube half-spaces, vertex bank and strictly interior center. -/
@[expose] public def body : Description 8 6 :=
  ⟨positions, vectorOfFn facet, ⟨1 / 2, 1 / 2, 1 / 2⟩⟩

/-- Every original square satisfies its supporting plane, strict convexity and fan-orientation checks. -/
public theorem valid : ∀ face, (body.facets face).Valid body.positions body.interior := by
  decide +kernel

/-- Each original face index is one of the six coordinate squares. -/
private theorem face_cases : ∀ face : Fin 6,
    face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 ∨ face = 4 ∨ face = 5 := by decide +kernel

/-- Read each actual facet plane as its signed coordinate displacement. -/
private def plane (face : Fin 6) (point : Vector3 Rational) : Rational :=
  if face.val = 0 then 0 - point.s
  else if face.val = 1 then point.s - 1
  else if face.val = 2 then 0 - point.r
  else if face.val = 3 then point.r - 1
  else if face.val = 4 then 0 - point.t
  else point.t - 1

/-- The signed plane expression reads the same original spatial half-space. -/
private theorem plane_eq (face : Fin 6) (point : Vector3 Rational) :
    (body.facets face).planeValue body.positions point = plane face point := by
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [ite_eq_left, ite_eq_right, body, facet, plane, positions, vectorOfFn_apply,
      Facet.planeValue, Vector3.dot, Vector3.displacement] <;>
    ring1

/-- All three original spatial coordinates of an admitted cube point lie in the closed unit interval. -/
public theorem inside_coordinates (point : Vector3 Rational) (inside : body.Contains point) :
    (0 ≤ point.t ∧ point.t ≤ 1) ∧ (0 ≤ point.r ∧ point.r ≤ 1) ∧ (0 ≤ point.s ∧ point.s ≤ 1) :=
  by
    have paid (face : Fin 6) : plane face point ≤ 0 := by
      rewrite [← plane_eq face point]
      exact inside face
    exact ⟨⟨Boundary.sub_nonpositive_iff.mp (paid 4), Boundary.sub_nonpositive_iff.mp (paid 5)⟩,
      ⟨Boundary.sub_nonpositive_iff.mp (paid 2), Boundary.sub_nonpositive_iff.mp (paid 3)⟩,
      ⟨Boundary.sub_nonpositive_iff.mp (paid 0), Boundary.sub_nonpositive_iff.mp (paid 1)⟩⟩

/-- Equal coordinates are recovered from the difference vanishing at the active plane. -/
private theorem eq_of_difference_zero {first last : Rational} (zero : first - last = 0) : first = last := by
  calc
    first = (first - last) + last := by ring1
    _ = last := by rewrite [zero]; ring1

-- The endpoint comparisons below use the independent original supporting planes.
/-- The cube boundary consists of points in the closed unit cube with a coordinate at an endpoint. -/
public theorem boundary_iff_coordinates (point : Vector3 Rational) :
    body.Boundary point ↔
      ((0 ≤ point.t ∧ point.t ≤ 1) ∧ (0 ≤ point.r ∧ point.r ≤ 1) ∧ (0 ≤ point.s ∧ point.s ≤ 1)) ∧
        (point.t = 0 ∨ point.t = 1 ∨ point.r = 0 ∨ point.r = 1 ∨ point.s = 0 ∨ point.s = 1) := by
  constructor
  · rintro ⟨inside, face, active⟩
    refine ⟨inside_coordinates point inside, ?_⟩
    rw [plane_eq] at active
    rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl (eq_of_difference_zero active).symm))))
    · exact .inr (.inr (.inr (.inr (.inr (eq_of_difference_zero active)))))
    · exact .inr (.inr (.inl (eq_of_difference_zero active).symm))
    · exact .inr (.inr (.inr (.inl (eq_of_difference_zero active))))
    · exact .inl (eq_of_difference_zero active).symm
    · exact .inr (.inl (eq_of_difference_zero active))
  · rintro ⟨⟨t, r, s⟩, side⟩
    constructor
    · intro face
      rw [plane_eq]
      rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Boundary.sub_nonpositive_iff.mpr s.1
      · exact Boundary.sub_nonpositive_iff.mpr s.2
      · exact Boundary.sub_nonpositive_iff.mpr r.1
      · exact Boundary.sub_nonpositive_iff.mpr r.2
      · exact Boundary.sub_nonpositive_iff.mpr t.1
      · exact Boundary.sub_nonpositive_iff.mpr t.2
    · rcases side with zero | one | zero | one | zero | one
      · exact ⟨4, (plane_eq _ _).trans (by change 0 - point.t = 0; rw [zero]; decide +kernel)⟩
      · exact ⟨5, (plane_eq _ _).trans (by change point.t - 1 = 0; rw [one]; decide +kernel)⟩
      · exact ⟨2, (plane_eq _ _).trans (by change 0 - point.r = 0; rw [zero]; decide +kernel)⟩
      · exact ⟨3, (plane_eq _ _).trans (by change point.r - 1 = 0; rw [one]; decide +kernel)⟩
      · exact ⟨0, (plane_eq _ _).trans (by change 0 - point.s = 0; rw [zero]; decide +kernel)⟩
      · exact ⟨1, (plane_eq _ _).trans (by change point.s - 1 = 0; rw [one]; decide +kernel)⟩

/-- Read the square's two oriented unit coordinates from an original spatial point. -/
@[expose] public def coordinates (face : Fin 6) (point : Vector3 Rational) : Rational × Rational :=
  if face.val = 0 then ⟨point.r, point.t⟩
  else if face.val = 1 then ⟨point.t, point.r⟩
  else if face.val = 2 then ⟨point.t, point.s⟩
  else if face.val = 3 then ⟨point.s, point.t⟩
  else if face.val = 4 then ⟨point.s, point.r⟩
  else ⟨point.r, point.s⟩

/-- The corresponding spatial point with the active facet coordinate fixed. -/
@[expose] public def onPlane (face : Fin 6) (a b : Rational) : Vector3 Rational :=
  if face.val = 0 then ⟨b, a, 0⟩
  else if face.val = 1 then ⟨a, b, 1⟩
  else if face.val = 2 then ⟨a, 0, b⟩
  else if face.val = 3 then ⟨b, 1, a⟩
  else if face.val = 4 then ⟨0, b, a⟩
  else ⟨1, a, b⟩

/-- The two free coordinates of an active facet recover the actual original spatial point. -/
public theorem onPlane_eq (face : Fin 6) (point : Vector3 Rational)
    (active : (body.facets face).planeValue body.positions point = 0) :
    onPlane face (coordinates face point).1 (coordinates face point).2 = point := by
  rewrite [plane_eq] at active
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Vector3.ext rfl rfl (eq_of_difference_zero active)
  · exact Vector3.ext rfl rfl (eq_of_difference_zero active).symm
  · exact Vector3.ext rfl (eq_of_difference_zero active) rfl
  · exact Vector3.ext rfl (eq_of_difference_zero active).symm rfl
  · exact Vector3.ext (eq_of_difference_zero active) rfl rfl
  · exact Vector3.ext (eq_of_difference_zero active).symm rfl rfl

/-- The two free facet coordinates of an admitted point lie in the closed unit square. -/
private theorem coordinates_inside (face : Fin 6) (point : Vector3 Rational) (inside : body.Contains point) :
    (0 ≤ (coordinates face point).1 ∧ (coordinates face point).1 ≤ 1) ∧
      (0 ≤ (coordinates face point).2 ∧ (coordinates face point).2 ≤ 1) := by
  rcases inside_coordinates point inside with ⟨t, r, s⟩
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨r, t⟩
  · exact ⟨t, r⟩
  · exact ⟨t, s⟩
  · exact ⟨s, t⟩
  · exact ⟨s, r⟩
  · exact ⟨r, s⟩

/-- The first actual triangle in a square's anchored fan. -/
private def firstTriangle (face : Fin 6) : Stokes.OrientedTriangle 8 :=
  let square := facet face
  ⟨square.anchor, square.next, square.third⟩

/-- The second actual triangle in the same square's anchored fan. -/
private def secondTriangle (face : Fin 6) : Stokes.OrientedTriangle 8 :=
  let square := facet face
  ⟨square.anchor, square.third, square.tail.headD square.anchor⟩

/-- The first selected triangle is an original occurrence of the face's fan. -/
private theorem first_member (face : Fin 6) : firstTriangle face ∈ (body.facets face).triangles := by
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.Mem.head _

/-- The second selected triangle is an original occurrence of the same face's fan. -/
private theorem second_member (face : Fin 6) : secondTriangle face ∈ (body.facets face).triangles := by
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.Mem.tail _ (List.Mem.head _)

/-- The actual first fan triangle's rational affine chart reads its original free coordinates. -/
private theorem first_read (face : Fin 6) (a b : Rational) :
    trianglePoint body.positions (firstTriangle face) (a - b) b = onPlane face a b := by
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply Vector3.ext <;>
    simp (disch := decide) only [ite_eq_left, ite_eq_right, trianglePoint, body, firstTriangle, facet, positions,
      vectorOfFn_apply, onPlane,
      Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.displacement] <;>
    ring1

/-- The actual second fan triangle's rational affine chart reads its original free coordinates. -/
private theorem second_read (face : Fin 6) (a b : Rational) :
    trianglePoint body.positions (secondTriangle face) a (b - a) = onPlane face a b := by
  rcases face_cases face with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply Vector3.ext <;>
    simp (disch := decide) only [ite_eq_left, ite_eq_right, trianglePoint, body, secondTriangle, facet, positions,
      vectorOfFn_apply, onPlane,
      Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.displacement] <;>
    ring1

/-- Every active square is covered by its two original rational fan triangles.

Comparing the two free coordinates selects their side of the original
diagonal. The resulting rational barycentric weights refer to the actual
global vertex bank and cover seams and the diagonal itself.
-/
public theorem coverage : body.Coverage := by
  apply Description.Coverage.ofFacets
  intro point inside face active
  let a := (coordinates face point).1
  let b := (coordinates face point).2
  have inSquare := coordinates_inside face point inside
  have original := onPlane_eq face point active
  by_cases lower : b ≤ a
  · refine ⟨firstTriangle face, first_member face, a - b, b, Arithmetic.sub_nonneg_direct lower,
      inSquare.2.1, ?_, original.symm.trans (first_read face a b).symm⟩
    rewrite [show a - b + b = a by ring1]
    exact inSquare.1.2
  · refine ⟨secondTriangle face, second_member face, a, b - a, inSquare.1.1,
      Arithmetic.sub_nonneg_direct (Arithmetic.lt_of_not_ge_direct lower).le,
      ?_, original.symm.trans (second_read face a b).symm⟩
    rewrite [show a + (b - a) = b by ring1]
    exact inSquare.2.2

/-- The six square fans produce the twelve actual triangle occurrences. -/
public theorem triangle_count : body.entries.length = 12 := by decide +kernel

/-- The original triangle bank pairs all its diagonals and cube edges. -/
public theorem closed : body.triangulation.boundary.length = 0 := by decide +kernel

/-- The actual checker accepts the cube's original facet, incidence and spatial data. -/
public theorem accepts : (body.prepare coverage).Accepted := by decide +kernel

/-- The original geometric and topological realization of the six square facets. -/
@[expose] public def prepared : Prepared body := (body.prepare coverage).value accepts

/-- The preparation retains the same accepted realization used by the cube's vertex computations. -/
public theorem prepared_eq : body.prepare coverage = .ready prepared :=
  (body.prepare coverage).value_eq accepts

/-- Each chart pulled back from the original cube positions has determinant one. -/
private theorem parameters : ∀ face, (Spatial.inputs prepared.charts face).form.determinant = 1 := by decide +kernel

/-- All actual cube corner turns evaluate in the common determinant-one plane. -/
public def common : CommonParameter prepared.realization.bank 1 := CommonParameter.ofConstant (by decide) parameters

/-- The exact lifted positive quarter turn in the common determinant-one plane. -/
public def quarter : Lifted 1 := Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide))

/-- Each of the eight actual original link defects evaluates to a positive quarter of a turn. -/
public theorem vertex_quarter (vertex : Fin 8) :
    (Expression.vertexContribution (realization := prepared.realization.bank)
      (orders := prepared.orders) vertex).evaluate common = quarter := by
  apply Lifted.ext
  · apply Direction.ext
    revert vertex
    decide +kernel
  · revert vertex
    decide +kernel

/-- The actual fan's independently counted Euler characteristic is two. -/
public theorem euler : body.triangulation.eulerCharacteristic = 2 := by decide +kernel

end Purelib.Examples.Geometry.Polytope.Cube
