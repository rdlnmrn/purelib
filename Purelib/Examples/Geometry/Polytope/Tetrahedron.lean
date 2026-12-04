module

-- Reduce the original stored fans for exact finite checks and triangle membership.
public import Purelib.Geometry.Space.Polytope.Preparation
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Face.Spatial
-- Reduce the concrete endpoint permutation and original matching order in the acceptance proof.
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation -- shake: keep
import Purelib.Data.List.Permutation -- shake: keep
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Tactic.Ring

/-! # A rational tetrahedron with mixed intrinsic Gram determinants -/

namespace Purelib.Examples.Geometry.Polytope.Tetrahedron

open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Polytope
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The original outward facets and a strictly interior point of the spatial tetrahedron.

The four shared vertices are `(0,0,0)`, `(1,0,0)`, `(1,1,1)` and
`(1,1,2)`. Each listed normal reads the negative of the affine weight
of the omitted vertex when its plane is based at the facet anchor.
-/
@[expose] public def description : Description 4 4 :=
  ⟨.cons ⟨0, 0, 0⟩ (.cons ⟨1, 0, 0⟩ (.cons ⟨1, 1, 1⟩ (.cons ⟨1, 1, 2⟩ .nil))),
    .cons ⟨0, 2, 1, [], ⟨0, 1, -1⟩⟩ (.cons ⟨0, 1, 3, [], ⟨0, -2, 1⟩⟩
      (.cons ⟨0, 3, 2, [], ⟨-1, 1, 0⟩⟩ (.cons ⟨1, 2, 3, [], ⟨1, 0, 0⟩⟩ .nil))),
    ⟨3 / 4, 1 / 2, 3 / 4⟩⟩

/-- The original four planes, edge tests and triangle orientations satisfy the facet conditions. -/
public theorem valid : ∀ facet : Fin 4,
    (description.facets facet).Valid description.positions description.interior := by decide +kernel

/-- The affine weight of each original vertex at the given spatial point. -/
private def weight (vertex : Fin 4) (point : Vector3 Rational) : Rational :=
  if vertex.val = 0 then 1 - point.t else if vertex.val = 1 then point.t - point.r
  else if vertex.val = 2 then 2 * point.r - point.s else point.s - point.r

/-- The outward facet order omits vertices in reverse order. -/
private def omitted (facet : Fin 4) : Fin 4 := Fin.rev facet

/-- The four actual bounded facet indices exhaust the original description. -/
private theorem facet_cases (facet : Fin 4) : facet = 0 ∨ facet = 1 ∨ facet = 2 ∨ facet = 3 :=
  (by decide +kernel : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) facet

/-- Each original supporting plane reads the negative weight of its omitted vertex. -/
private theorem plane_eq (facet : Fin 4) (point : Vector3 Rational) :
    (description.facets facet).planeValue description.positions point = -weight (omitted facet) point := by
  rcases facet_cases facet with same | same | same | same <;> subst facet
  · change 0 * (point.t - 0) + 1 * (point.r - 0) + (-1) * (point.s - 0) = -(point.s - point.r)
    ring1
  · change 0 * (point.t - 0) + (-2) * (point.r - 0) + 1 * (point.s - 0) = -(2 * point.r - point.s)
    ring1
  · change (-1) * (point.t - 0) + 1 * (point.r - 0) + 0 * (point.s - 0) = -(point.t - point.r)
    ring1
  · change 1 * (point.t - 1) + 0 * (point.r - 0) + 0 * (point.s - 0) = -(1 - point.t)
    ring1

/-- All original weights are nonnegative for any point inside the supporting half-spaces. -/
private theorem weight_nonnegative {point : Vector3 Rational} (inside : description.Contains point)
    (vertex : Fin 4) : 0 ≤ weight vertex point := by
  have bound := inside (omitted vertex)
  have twice : omitted (omitted vertex) = vertex :=
    (by decide +kernel : ∀ index : Fin 4, omitted (omitted index) = index) vertex
  rw [plane_eq, twice] at bound
  have reversed := Arithmetic.neg_le_neg_direct bound
  exact (show (0 : Rational) = -0 by ring1).trans_le (reversed.trans_eq (by ring1))

/-- An original active facet has zero weight at the omitted vertex. -/
private theorem weight_zero {point : Vector3 Rational} {facet : Fin 4}
    (active : (description.facets facet).planeValue description.positions point = 0) :
    weight (omitted facet) point = 0 := by
  rw [plane_eq] at active
  calc
    weight (omitted facet) point = -(-weight (omitted facet) point) := by ring1
    _ = 0 := by rw [active]; ring1

/-- A vanishing coordinate difference gives equality of those two coordinates. -/
private theorem eq_of_difference {left right : Rational} (zero : left - right = 0) : left = right := by
  calc
    left = (left - right) + right := by ring1
    _ = right := by rw [zero]; ring1

/-- Nonnegative anchor weight pays for the other two weights to lie in the unit simplex. -/
private theorem sum_le_unit {first second anchor : Rational} (nonnegative : 0 ≤ anchor)
    (total : first + second + anchor = 1) : first + second ≤ 1 := by
  have bound := Arithmetic.add_le_add_direct (Basic.le_refl (first + second)) nonnegative
  exact (show first + second = first + second + 0 by ring1).trans_le (bound.trans_eq total)

/-- Every actual boundary point has rational barycentric coordinates in its active original triangle.

The four supporting plane tests are precisely the four weight inequalities.
The vanishing weight on an active facet leaves the original three vertex weights.
-/
public theorem coverage : description.Coverage := by
  apply Description.Coverage.ofFacets
  intro point inside facet active
  have nonnegative := weight_nonnegative inside
  have zero := weight_zero active
  rcases facet_cases facet with same | same | same | same <;> subst facet
  · have coordinate : point.s = point.r := eq_of_difference zero
    refine ⟨⟨0, 2, 1⟩, List.Mem.head _, weight 2 point, weight 1 point,
      nonnegative 2, nonnegative 1, sum_le_unit (nonnegative 0) ?_, ?_⟩
    · change (2 * point.r - point.s) + (point.t - point.r) + (1 - point.t) = 1
      rw [coordinate]
      ring1
    · apply Vector3.ext
      · change point.t = 0 + ((2 * point.r - point.s) * (1 - 0) + (point.t - point.r) * (1 - 0))
        rw [coordinate]
        ring1
      · change point.r = 0 + ((2 * point.r - point.s) * (1 - 0) + (point.t - point.r) * (0 - 0))
        rw [coordinate]
        ring1
      · change point.s = 0 + ((2 * point.r - point.s) * (1 - 0) + (point.t - point.r) * (0 - 0))
        rw [coordinate]
        ring1
  · have coordinate : point.s = 2 * point.r := (eq_of_difference zero).symm
    refine ⟨⟨0, 1, 3⟩, List.Mem.head _, weight 1 point, weight 3 point,
      nonnegative 1, nonnegative 3, sum_le_unit (nonnegative 0) ?_, ?_⟩
    · change (point.t - point.r) + (point.s - point.r) + (1 - point.t) = 1
      rw [coordinate]
      ring1
    · apply Vector3.ext
      · change point.t = 0 + ((point.t - point.r) * (1 - 0) + (point.s - point.r) * (1 - 0))
        rw [coordinate]
        ring1
      · change point.r = 0 + ((point.t - point.r) * (0 - 0) + (point.s - point.r) * (1 - 0))
        rw [coordinate]
        ring1
      · change point.s = 0 + ((point.t - point.r) * (0 - 0) + (point.s - point.r) * (2 - 0))
        rw [coordinate]
        ring1
  · have coordinate : point.t = point.r := eq_of_difference zero
    refine ⟨⟨0, 3, 2⟩, List.Mem.head _, weight 3 point, weight 2 point,
      nonnegative 3, nonnegative 2, sum_le_unit (nonnegative 0) ?_, ?_⟩
    · change (point.s - point.r) + (2 * point.r - point.s) + (1 - point.t) = 1
      rw [coordinate]
      ring1
    · apply Vector3.ext
      · change point.t = 0 + ((point.s - point.r) * (1 - 0) + (2 * point.r - point.s) * (1 - 0))
        rw [coordinate]
        ring1
      · change point.r = 0 + ((point.s - point.r) * (1 - 0) + (2 * point.r - point.s) * (1 - 0))
        ring1
      · change point.s = 0 + ((point.s - point.r) * (2 - 0) + (2 * point.r - point.s) * (1 - 0))
        ring1
  · have coordinate : point.t = 1 := (eq_of_difference zero).symm
    refine ⟨⟨1, 2, 3⟩, List.Mem.head _, weight 2 point, weight 3 point,
      nonnegative 2, nonnegative 3, sum_le_unit (nonnegative 1) ?_, ?_⟩
    · change (2 * point.r - point.s) + (point.s - point.r) + (point.t - point.r) = 1
      rw [coordinate]
      ring1
    · apply Vector3.ext
      · change point.t = 1 + ((2 * point.r - point.s) * (1 - 1) + (point.s - point.r) * (1 - 1))
        rw [coordinate]
        ring1
      · change point.r = 0 + ((2 * point.r - point.s) * (1 - 0) + (point.s - point.r) * (1 - 0))
        ring1
      · change point.s = 0 + ((2 * point.r - point.s) * (1 - 0) + (point.s - point.r) * (2 - 0))
        ring1

/-- The original first face has Gram determinant two, computed from its spatial edges. -/
public theorem first_gram_determinant :
    (Chart.gram (Spatial.firstEdge description.triangulation description.positions
      ⟨0, by decide +kernel⟩) (Spatial.secondEdge description.triangulation description.positions
      ⟨0, by decide +kernel⟩)).determinant = 2 := by decide +kernel

/-- The actual original first face Gram determinant is not the square of any rational. -/
public theorem first_gram_nonsquare (candidate : Rational) :
    candidate * candidate ≠
      (Chart.gram (Spatial.firstEdge description.triangulation description.positions
        ⟨0, by decide +kernel⟩) (Spatial.secondEdge description.triangulation description.positions
        ⟨0, by decide +kernel⟩)).determinant := by
  rw [first_gram_determinant]
  exact (Fraction.Square.inspect (2 : Rational)).not_square_of_missing (by decide +kernel) candidate

/-- Run the polytope preparation on the original tetrahedron and its half-space coverage. -/
public def preparation : Preparation description := description.prepare coverage

/-- The original supporting boundary passes finite facet, incidence and chart preparation. -/
private theorem preparation_ready : preparation.Accepted := by decide +kernel

/-- Retain the original tetrahedron's checker-produced closed spatial and metric boundary. -/
public def prepared : Prepared description := preparation.value preparation_ready

/-- The original preparation returns the very same retained spatial tetrahedron boundary. -/
public theorem preparation_eq : preparation = .ready prepared := preparation.value_eq preparation_ready

end Purelib.Examples.Geometry.Polytope.Tetrahedron
