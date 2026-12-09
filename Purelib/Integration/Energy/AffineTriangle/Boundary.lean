module

public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-! # Signed triangle energy along an oppositely oriented boundary -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical add_im)
open Purelib.Topology.Polygon
open Stokes (PrimitivePoint OrientedEdge Triangulation)

/-- Translating all three primitive values preserves the exact signed wedge. -/
public theorem translated_wedge (center a b c : PrimitivePoint) :
    Stokes.triangleWedgeArea (a.sub center) (b.sub center) (c.sub center) = Stokes.triangleWedgeArea a b c := by
  simp only [Stokes.triangleWedgeArea, PrimitivePoint.sub]
  ring1

/-- A centered edge wedge is the oriented triangle wedge with that center. -/
private theorem centered_edge (center finish start : PrimitivePoint) :
    Stokes.edgeArea (finish.sub center) (start.sub center) = Stokes.triangleWedgeArea finish start center := by
  simp only [Stokes.edgeArea, Stokes.triangleWedgeArea, PrimitivePoint.sub]
  ring1

/-- Reading a reversed edge list in reverse order preserves the sum of its oriented readings. -/
private theorem reverse_order {vertices : Nat} (points : Fin vertices → PrimitivePoint)
    (edges : List (OrientedEdge vertices)) :
    Stokes.edgeListArea points edges.reverse = Stokes.edgeListArea points edges := by
  induction edges with
  | nil => rfl
  | cons edge tail previous =>
    rw [List.Reverse.reverse_cons, Stokes.edgeListArea_append, previous]
    change Stokes.edgeListArea points tail + (Stokes.edgeArea (points edge.start) (points edge.finish) + 0) =
      Stokes.edgeArea (points edge.start) (points edge.finish) + Stokes.edgeListArea points tail
    ring1

/-- The indexed oriented-edge area is the original list area over the same ordered word. -/
private theorem area_ofFn {vertices count : Nat} (points : Fin vertices → PrimitivePoint)
    (edges : Fin count → OrientedEdge vertices) :
    Stokes.edgeListArea points (List.ofFn edges) =
      sumFin (fun position => Stokes.edgeArea (points (edges position).start) (points (edges position).finish)) := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [List.OfFn.Basic.ofFn_succ, sumFin_succ]
    exact congrArg (_ + ·) (previous _)

/-- The actual face energies read the same oriented boundary energy around a common center.

The displayed boundary goes in the opposite direction to the given edge
word. Exact finite Stokes pays its original faces using the oppositely
oriented edge wedges, with the same translation on every vertex.
-/
public theorem triangleEnergy_sum_eq_reversed_boundary {vertices faces count : Nat}
    (mesh : Triangulation vertices faces) (points : Fin vertices → PrimitivePoint) (center : PrimitivePoint)
    (edges : Fin count → OrientedEdge vertices)
    (boundary : mesh.boundary = (List.ofFn edges).reverse.map OrientedEdge.reverse) :
    sumFin (fun position => triangleEnergy points (mesh.faces position)) =
      sumFin (fun position => primitiveTriangleEnergy (points (edges position).finish)
        (points (edges position).start) center) := by
  let translated := fun index => (points index).sub center
  let wedge := fun position =>
    Stokes.triangleWedgeArea (points (mesh.faces position).first) (points (mesh.faces position).second)
      (points (mesh.faces position).third)
  let edgeWedge := fun position =>
    Stokes.triangleWedgeArea (points (edges position).finish) (points (edges position).start) center
  have triangleSum : sumFin wedge = Stokes.triangleWedgeSum translated mesh.faces :=
    sumFin_congr (fun _ => (translated_wedge center _ _ _).symm)
  have edgeSum : Stokes.edgeListArea translated mesh.boundary = sumFin edgeWedge := by
    rw [boundary, List.Reverse.map_reverse, reverse_order, List.OfFn.Basic.map_ofFn, area_ofFn]
    exact sumFin_congr (fun _ => centered_edge center _ _)
  have payment := triangleSum.trans ((mesh.wedgeSum_eq_boundaryArea translated).trans edgeSum)
  let read := fun value : Canonical => value.im / 4
  have readZero : read 0 = 0 := by decide
  have readAdd (first last : Canonical) : read (first + last) = read first + read last := by
    dsimp only [read]
    simp only [add_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact (map_sumFin read readZero readAdd wedge).symm.trans
    ((congrArg read payment).trans (map_sumFin read readZero readAdd edgeWedge))

/-- Read the energy under an exact embedding of the original triangle vertices. -/
public theorem triangleEnergy_map_eq {source target : Nat}
    (original : Fin source → PrimitivePoint) (points : Fin target → PrimitivePoint)
    (map : Fin source → Fin target) (reads : ∀ vertex, original vertex = points (map vertex))
    (triangle : Stokes.OrientedTriangle source) :
    triangleEnergy original triangle =
      triangleEnergy points (Purelib.Topology.Surface.Sewing.VertexSewing.OrientedTriangle.map map triangle) := by
  change primitiveTriangleEnergy (original triangle.first) (original triangle.second) (original triangle.third) =
    primitiveTriangleEnergy (points (map triangle.first)) (points (map triangle.second)) (points (map triangle.third))
  rw [reads triangle.first, reads triangle.second, reads triangle.third]

end Purelib.Integration.Energy.AffineTriangle
