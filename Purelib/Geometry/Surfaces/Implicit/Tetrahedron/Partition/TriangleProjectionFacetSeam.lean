module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionFacet
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
import Purelib.Tactic.Ring

/-! # The original projection step on a checked common tetrahedron facet -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.TriangleTransfer.FacetFailure

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat mkDivMod_divNat_modNat modNat)
open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index TriangleLocation vertices vertices_mkDivMod)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition other : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {next : SectionVolume equation other} {proper : box.Proper}
  {sourceLeaf : Fin partition.leaves.length} {corners : Fin 3 → Fin 3 → Rational}
  {source : TriangleLocation partition sourceLeaf corners} {leaf : Fin other.leaves.length} {index : Fin 6}
  {direction : Fin 3 → Rational}
  {inspection : Inspection volume next proper source leaf index direction}

/-- Reindex a located point of the rejected facet into its actual checked target mate.

The omitted vertex has zero coefficient. Each remaining coefficient
uses the mate's original matching vertex and gives the same point.
-/
public def mateLocation (failure : FacetFailure inspection) (faces : CheckedFaces other)
    (mate : { cell : Index other // ∀ slot, failure.MateFacet faces cell slot }) {point : Fin 3 → Rational}
    (located : (other.leaves.get leaf).TetrahedronLocation point) (owner : located.index = index)
    (onFacet : located.barycentric.weight failure.facet = 0) :
    { result : (other.leaves.get (divNat mate.val)).TetrahedronLocation point // result.index = modNat mate.val } := by
  let order := (faces (Fin.mkDivMod leaf index) mate.val).order
  let barycentric := located.barycentric.reindex order.reverse
  have exactFirst (read : Vector3 Rational → Rational) :
      located.barycentric.affine (fun slot => read (vertices other mate.val (order.forward slot))) =
        located.barycentric.affine (fun slot => read ((other.leaves.get leaf).tetrahedronVertices index slot)) := by
    apply sumFin_congr
    intro slot
    change located.barycentric.weight slot * read (vertices other mate.val (order.forward slot)) =
      located.barycentric.weight slot * read ((other.leaves.get leaf).tetrahedronVertices index slot)
    by_cases omitted : slot = failure.facet
    · rw [omitted, onFacet, zero_mul, zero_mul]
    · have same := failure.mate_vertex_eq faces mate.val mate.property slot omitted
      have first := congrFun (vertices_mkDivMod other leaf index) slot
      exact congrArg (fun value => located.barycentric.weight slot * read value) (first.symm.trans same).symm
  have samePosition :
      barycentric.position (vertices other mate.val) =
        located.barycentric.position ((other.leaves.get leaf).tetrahedronVertices index) :=
    (located.barycentric.position_restore order _).trans
      (Vector3.ext (exactFirst Vector3.t) (exactFirst Vector3.r) (exactFirst Vector3.s))
  refine ⟨⟨modNat mate.val, barycentric, ?_⟩, rfl⟩
  have readTarget : vertices other mate.val =
      (other.leaves.get (divNat mate.val)).tetrahedronVertices (modNat mate.val) :=
    (congrArg (vertices other) (mkDivMod_divNat_modNat mate.val)).symm.trans
      (vertices_mkDivMod other (divNat mate.val) (modNat mate.val))
  rw [← readTarget]
  exact samePosition.trans ((congrArg (fun cell => located.barycentric.position
    ((other.leaves.get leaf).tetrahedronVertices cell)) owner.symm).trans located.readback)

/-- The same rational step is an exact projection in the transverse checked facet mate.

The first projection must be located in its original tetrahedron and
have zero pulled-back facet level. Its actual first affine zero agrees
with the mate at the shared spatial point, retaining the source point
and direction without changing the clock.
-/
public def mateProjection (failure : FacetFailure inspection) (faces : CheckedFaces other)
    (mate : { cell : Index other // ∀ slot, failure.MateFacet faces cell slot })
    (point : Fin 3 → Rational) (step : AffineProjectionStep next leaf index point direction)
    (located : (other.leaves.get leaf).TetrahedronLocation (pointOnLine point direction step.val))
    (owner : located.index = index) (zero : next.affineValue ⟨leaf, located⟩ = 0)
    (onFacet : failure.plane.normal.dot ⟨point 0, point 1, point 2⟩ + failure.plane.constant = 0)
    (transverse : next.affineDirectionalSlope (divNat mate.val) (modNat mate.val) direction ≠ 0) :
    (mateStep : AffineProjectionStep next (divNat mate.val) (modNat mate.val) point direction) ×
      { mateLocation : (other.leaves.get (divNat mate.val)).TetrahedronLocation
        (pointOnLine point direction mateStep.val) //
        mateLocation.index = modNat mate.val ∧ next.affineValue ⟨divNat mate.val, mateLocation⟩ = 0 ∧
          mateStep.val = step.val } := by
  let originalBox := other.leaves.get leaf
  have boxProper := other.leaf_proper proper (List.getElem_mem leaf.isLt)
  have facet : located.barycentric.weight failure.facet = 0 := by
    rw [← originalBox.tetrahedronWeights_of_location boxProper located failure.facet, owner]
    rw [failure.plane_eq] at onFacet
    exact (next.projectedFacetPlane_read leaf index failure.facet point direction step).symm.trans onFacet
  let carried := failure.mateLocation faces mate located owner facet
  have sameZero : next.affineValue ⟨divNat mate.val, carried.val⟩ = 0 :=
    (next.affineValue_agrees faces proper ⟨divNat mate.val, carried.val⟩ ⟨leaf, located⟩).trans zero
  have extended : next.affineExtension (divNat mate.val) (modNat mate.val) (pointOnLine point direction step.val) = 0 :=
    (congrArg (fun cell => next.affineExtension (divNat mate.val) cell
      (pointOnLine point direction step.val)) carried.property.symm).trans
      ((next.affineExtension_eq_value proper (divNat mate.val) carried.val).trans sameZero)
  let value := next.affineExtension (divNat mate.val) (modNat mate.val) point
  let slope := next.affineDirectionalSlope (divNat mate.val) (modNat mate.val) direction
  have along := next.affineExtension_direction (divNat mate.val) (modNat mate.val) point direction step.val
  rw [extended] at along
  have negate : -value = 0 - value := by ring1
  have moved : -value = step.val * slope := negate.trans along
  have step_eq : step.val = -value / slope :=
    mul_left_cancel_of_nonzero transverse (calc
      slope * step.val = step.val * slope := mul_comm _ _
      _ = -value := moved.symm
      _ = (-value / slope) * slope := (div_mul_cancel_of_ne _ _ transverse).symm
      _ = slope * (-value / slope) := mul_comm _ _)
  exact ⟨⟨step.val, transverse, step_eq⟩, carried.val, carried.property, sameZero, rfl⟩

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.TriangleTransfer.FacetFailure
