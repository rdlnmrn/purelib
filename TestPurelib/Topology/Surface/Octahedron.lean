module

import Purelib.Data.List.Membership
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Height.Quadrance
-- Reduce the original finite pivot computation for the exact rational sample table.
import Purelib.Geometry.Plane.Metric.DiagonalBasis
meta import Purelib.Topology.Surface.Triangulation.Octahedron
meta import Purelib.Topology.Surface.Triangulation.Height.Quadrance
meta import Purelib.Data.Rat.Fraction

/-!
# Original octahedral finite topology

The original eight-face owner retains its checked incidence and closed vertex
links. Its Euler reading comes from the original independent cell counts,
without a curvature or spherical-area premise.
-/

namespace TestPurelib.Topology.Surface.Octahedron

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.List
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (scale)

/-- The actual original closed octahedral owner has no boundary and twelve internal edge cells. -/
example : Octahedron.owner.boundary.length = 0 ∧ Octahedron.owner.internalEdges.length = 12 :=
  Octahedron.cell_counts

/-- Its original finite vertex/edge/face count independently has Euler value two. -/
example : Octahedron.owner.eulerCharacteristic = 2 := Octahedron.euler

/-- Each original bounded vertex retains its actual closed cyclic link from the same prepared manifold. -/
example (vertex : Fin 6) : (Octahedron.orders vertex).closed = true := Octahedron.closed_links vertex

/-- The original checked incidence proves its exact closed face/edge count. -/
example : 3 * 8 = Octahedron.owner.boundary.length + 2 * Octahedron.owner.internalEdges.length :=
  Octahedron.surface.cell_count

/-- Every original bounded corner occurrence recovers through the same retained gluing lookup tables. -/
example (index : Fin 24) : Octahedron.gluing.corners (Octahedron.gluing.slots index) = index :=
  Octahedron.surface.incidence.cornerInverse index

/-- A strict elevation with the two original poles as the global minimum and maximum. -/
private def height (vertex : Fin 6) : Rational :=
  if vertex.val = 0 then 0 else if vertex.val = 1 then 5
  else if vertex.val = 2 then 1 else if vertex.val = 3 then 2 else if vertex.val = 4 then 3 else 4

/-- The six original labels all have distinct assigned heights. -/
private theorem height_injective : Function.Injective height := by
  change ∀ first last : Fin 6, height first = height last → first = last
  decide +kernel

/-- Assigned octahedral faces are precisely the lower edges of the checked original links. -/
example (vertex : Fin 6) (face : Fin 8) :
    (Octahedron.owner.highestFaceCorner height face).vertex = vertex ↔
      ∃ corner : Corner Octahedron.owner, corner ∈ (Octahedron.orders vertex).corners ∧ corner.face = face ∧
        height corner.next.vertex < height vertex ∧ height corner.previous.vertex < height vertex :=
  Purelib.Topology.Polygon.Stokes.Triangulation.highestFaceVertex_eq_iff_lowerLink height
    Octahedron.surface.incidence.distinctFaces height_injective (Octahedron.surface.links vertex) face

/-- The original lower stars sum to two by the same incidence-based Euler count. -/
example : sumFin (Octahedron.owner.heightIndex height) = 2 :=
  (Octahedron.owner.heightIndex_sum height).trans Octahedron.euler

#guard (List.ofFn (Octahedron.owner.heightIndex height) == [1, 1, 0, 0, 0, 0])

#guard (List.ofFn (Octahedron.owner.heightIndex (fun _ => 0)) == [1, 1, -1, 0, 0, 1])

/-- A distinct height order with both pole vertices below the first equatorial vertex. -/
private def saddleHeight (vertex : Fin 6) : Rational :=
  if vertex.val = 0 then 0 else if vertex.val = 1 then 1
  else if vertex.val = 2 then 2 else if vertex.val = 3 then 3 else if vertex.val = 4 then 4 else 5

/-- The saddle check uses strict elevations on the actual original vertex labels. -/
private theorem saddleHeight_injective : Function.Injective saddleHeight := by
  change ∀ first last : Fin 6, saddleHeight first = saddleHeight last → first = last
  decide +kernel

/-- The first equatorial vertex has the two original lower runs of a saddle. -/
example : Octahedron.owner.heightIndex saddleHeight 2 = -1 :=
  (Octahedron.surface.links 2).heightIndex_eq_neg_one_of_saddle (Octahedron.closed_links 2)
    saddleHeight saddleHeight_injective (by decide +kernel)

/-- The completely upper and completely lower checked cycles each have index one. -/
example : Octahedron.owner.heightIndex saddleHeight 0 = 1 ∧ Octahedron.owner.heightIndex saddleHeight 5 = 1 := by
  constructor
  · apply (Octahedron.surface.links 0).heightIndex_eq_one_of_definite (Octahedron.closed_links 0)
      saddleHeight saddleHeight_injective
    apply Or.inl
    intro corner member
    obtain ⟨index, valid, same⟩ := Membership.getElem_of_mem member
    have tested : ∀ index : Fin (Octahedron.orders 0).corners.length,
        saddleHeight 0 < saddleHeight ((Octahedron.orders 0).corners[index.val]'index.isLt).next.vertex := by
      decide +kernel
    exact same ▸ tested ⟨index, valid⟩
  · apply (Octahedron.surface.links 5).heightIndex_eq_one_of_definite (Octahedron.closed_links 5)
      saddleHeight saddleHeight_injective
    apply Or.inr
    intro corner member
    obtain ⟨index, valid, same⟩ := Membership.getElem_of_mem member
    have tested : ∀ index : Fin (Octahedron.orders 5).corners.length,
        saddleHeight ((Octahedron.orders 5).corners[index.val]'index.isLt).next.vertex < saddleHeight 5 := by
      decide +kernel
    exact same ▸ tested ⟨index, valid⟩

#guard (VertexLink.lowerRunStarts (Octahedron.orders 2) saddleHeight 2).map Corner.code == [23, 11]

#guard (VertexLink.lowerVertices (Octahedron.orders 0) saddleHeight 0).isEmpty &&
  (VertexLink.lowerRunStarts (Octahedron.orders 0) saddleHeight 0).isEmpty

#guard (VertexLink.lowerVertices (Octahedron.orders 5) saddleHeight 5).length == 4 &&
  (VertexLink.lowerRunStarts (Octahedron.orders 5) saddleHeight 5).isEmpty

/-- The saddle form with zero initial diagonal pivots is twice the mixed product. -/
private def mixedForm : Gram Rational := Gram.ofCoefficients 0 1 0

/-- The mixed term makes the original saddle determinant strictly negative. -/
private theorem mixedNegative : mixedForm.determinant < 0 := by decide +kernel

/-- Keep the exact cyclic order through the first original equatorial vertex. -/
private def quadraticCorner (index : Fin 4) : Corner Octahedron.owner :=
  Corner.ofCode Octahedron.owner
    (if index.val = 0 then 1 else if index.val = 1 then 23 else if index.val = 2 then 13 else 11)

/-- The first two directed rays have unit radius and the opposing rays have radius two. -/
private def quadraticRadius (index : Fin 4) : Rational :=
  if index.val < 2 then 1 else 2

/-- The actual original four heights are the mixed-form readings at the four distinct samples. -/
private def quadraticHeight (vertex : Fin 6) : Rational :=
  if vertex.val = 0 then -2 else if vertex.val = 1 then -1 / 2 else if vertex.val = 2 then 0
  else if vertex.val = 3 then 2 else if vertex.val = 4 then 1 else 8

/-- Independent vertex labels have different readings after taking different radii on opposite rays. -/
private theorem quadraticHeight_injective : Function.Injective quadraticHeight := by
  change ∀ first last : Fin 6, quadraticHeight first = quadraticHeight last → first = last
  decide +kernel

/-- Every actual outgoing vertex reads the exact rational quadratic form at its selected radius. -/
private theorem quadraticReading : ∀ index : Fin 4,
    quadraticHeight (quadraticCorner index).next.vertex - quadraticHeight 2 =
      mixedForm.quadrance (scale (quadraticRadius index) ((mixedForm.saddleBasis mixedNegative).val.ray index)) := by
  decide +kernel

/-- An actual checked cyclic link reads negative one from the exact zero-pivot saddle construction. -/
example : Octahedron.owner.heightIndex quadraticHeight 2 = -1 :=
  (Octahedron.surface.links 2).heightIndex_eq_neg_one_of_saddleQuadrance
    (Octahedron.closed_links 2) quadraticHeight quadraticHeight_injective mixedForm mixedNegative
    quadraticCorner (by rfl) quadraticRadius (by decide +kernel) quadraticReading

/-- Reverse the exact saddle heights by a common factor and move all off-center readings by one eighth. -/
private def reversedApproxHeight (vertex : Fin 6) : Rational :=
  -3 * quadraticHeight vertex + if vertex = 2 then 0 else 1 / 8

/-- The reversed perturbed heights are strict on the original six labels. -/
private theorem reversedApproxHeight_injective : Function.Injective reversedApproxHeight := by
  change ∀ first last : Fin 6, reversedApproxHeight first = reversedApproxHeight last → first = last
  decide +kernel

/-- Each nonzero saddle error fits strictly inside the magnitude of its reversed prediction. -/
private theorem reversedApproxReading : ∀ index : Fin 4,
    let model := -3 * mixedForm.quadrance (scale (quadraticRadius index) ((mixedForm.saddleBasis mixedNegative).val.ray
      index))
    ratAbs (reversedApproxHeight (quadraticCorner index).next.vertex - reversedApproxHeight 2 - model) <
      ratAbs model := by
  decide +kernel

/-- The actual cyclic link still has index negative one with nonzero errors and all four signs reversed. -/
example : Octahedron.owner.heightIndex reversedApproxHeight 2 = -1 :=
  (Octahedron.surface.links 2).heightIndex_eq_neg_one_of_saddleApproximation
    (Octahedron.closed_links 2) reversedApproxHeight reversedApproxHeight_injective mixedForm mixedNegative
    (-3) (by decide +kernel) quadraticCorner (by rfl) quadraticRadius (by decide +kernel) reversedApproxReading

/-- Perturb a common negative quadratic reading by distinct small offsets at the equatorial vertices. -/
private def approxMaximumHeight (vertex : Fin 6) : Rational :=
  if vertex.val = 0 then 0 else if vertex.val = 1 then -10 else -3 + (vertex.val : Rational) / 16

/-- The perturbed maximum heights are strict on all original vertices. -/
private theorem approxMaximumHeight_injective : Function.Injective approxMaximumHeight := by
  change ∀ first last : Fin 6, approxMaximumHeight first = approxMaximumHeight last → first = last
  decide +kernel

/-- Test the definite approximation on every actual link occurrence of the first original pole. -/
example : Octahedron.owner.heightIndex approxMaximumHeight 0 = 1 := by
  let form : Gram Rational := Gram.ofCoefficients 1 0 1
  let direction : Corner Octahedron.owner → Purelib.Geometry.Plane.Point Rational := fun _ => ⟨1, 0⟩
  apply (Octahedron.surface.links 0).heightIndex_eq_one_of_definiteApproximation
    (Octahedron.closed_links 0) approxMaximumHeight approxMaximumHeight_injective form (by decide +kernel)
    (-3) (by decide +kernel) direction
  · intro corner _
    change (⟨1, 0⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩
    decide +kernel
  · let corners := (Octahedron.orders 0).corners
    let pays := fun corner : Corner Octahedron.owner =>
      ratAbs (approxMaximumHeight corner.next.vertex - approxMaximumHeight 0 - (-3) *
        form.quadrance (direction corner)) < ratAbs ((-3) * form.quadrance (direction corner))
    have paid : ∀ index : Fin corners.length, pays (corners.get index) := by decide +kernel
    intro corner member
    change pays corner
    obtain ⟨index, bound, same⟩ := Purelib.Data.List.Membership.getElem_of_mem member
    exact same ▸ paid ⟨index, bound⟩

end TestPurelib.Topology.Surface.Octahedron
