module

public import Purelib.Integration.Path.Dyadic.RadialTriangles
public import Purelib.Curves.Hyperelliptic.Topology.TriangulatedPartition.Boundary
public import Purelib.Geometry.Rational.Affine
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.Ring

/-! # Cancel the paired radial sides of a refined affine fan -/

namespace Purelib.Integration.Path.Dyadic.RadialTriangles.Parameters

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_sub)
open Purelib.Data.Fin.Cyclic.Successor (bijection cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeSum edgeArea edgeArea_self)

/-- The same sampled horizontal side has the same finite reading at every depth. -/
private theorem horizontal_congr (value other : Canonical → PrimitivePoint) (height otherHeight : Rational)
    (same : ∀ clock, value ⟨clock, height⟩ = other ⟨clock, otherHeight⟩)
    (depth : Nat) (lower upper : Rational) :
    horizontalBoundary value depth lower upper height =
      horizontalBoundary other depth lower upper otherHeight := by
  induction depth generalizing lower upper with
  | zero =>
    change edgeArea (value ⟨lower, height⟩) (value ⟨upper, height⟩) =
      edgeArea (other ⟨lower, otherHeight⟩) (other ⟨upper, otherHeight⟩)
    rw [same lower, same upper]
  | succ depth ih =>
    unfold horizontalBoundary
    rw [ih, ih]

/-- The collapsed apex contributes zero on every finite vertical subdivision. -/
private theorem vertical_const (value : Canonical → PrimitivePoint) (constant : PrimitivePoint)
    (height : Rational) (same : ∀ clock, value ⟨height, clock⟩ = constant)
    (depth : Nat) (lower upper : Rational) :
    verticalBoundary value depth lower upper height = 0 := by
  induction depth generalizing lower upper with
  | zero =>
    change edgeArea (value ⟨height, lower⟩) (value ⟨height, upper⟩) = 0
    rw [same lower, same upper]
    exact edgeArea_self constant
  | succ depth ih =>
    unfold verticalBoundary
    rw [ih, ih, zero_add]

/-- The actual radial-and-rim dyadic mesh has only the signed rim total after summing all sectors.

Each sector uses the same retained dyadic square mesh and the affine
triangle from the apex to the successor and current rim points. These are
the disk's two original rim corners in attachment order. The two equal
radial profiles of neighboring sectors cancel at that same depth.
-/
public theorem fanWedgeSum_eq_rim {count depth : Nat} (parameters : RadialTriangles.Parameters depth)
    (apex : Canonical) (points : Fin count → Canonical) (positive : 0 < count)
    (value : Canonical → PrimitivePoint) :
    let sector (index : Fin count) (clock : Canonical) :=
      value (Affine.Triangle.point apex (points (cyclicSuccessor positive index)) (points index) clock.re clock.im)
    let mesh := parameters.mesh.mesh
    sumFin (fun index =>
      triangleWedgeSum (fun vertex => sector index (mesh.coordinate vertex)) mesh.triangulation.faces) =
      sumFin (fun index => verticalBoundary (sector index) depth 0 1 1) := by
  intro sector mesh
  let ray (index : Fin count) :=
    horizontalBoundary (fun clock => value (Affine.line apex (points index - apex) clock.re)) depth 0 1 0
  let arc (index : Fin count) := verticalBoundary (sector index) depth 0 1 1
  have sectorBoundary (index : Fin count) :
      triangleWedgeSum (fun vertex => sector index (mesh.coordinate vertex)) mesh.triangulation.faces =
        ray (cyclicSuccessor positive index) + arc index - ray index := by
    have stokes := (mesh.wedgeSum_eq_boundaryArea (fun vertex => sector index (mesh.coordinate vertex))).trans
      (TriangulatedPartition.boundaryArea_eq_rectangleBoundary parameters.mesh (sector index))
    have rectangleRead := stokes.trans (congrArg (rectangleBoundary (sector index) depth) parameters.parent_eq)
    have firstRead : horizontalBoundary (sector index) depth 0 1 0 = ray (cyclicSuccessor positive index) :=
      horizontal_congr (sector index)
        (fun clock => value (Affine.line apex (points (cyclicSuccessor positive index) - apex) clock.re))
        0 0 (fun clock => congrArg value (congrArg (fun point => Affine.line apex (point - apex) clock)
          (Affine.line_zero _ _))) depth 0 1
    have lastRead : horizontalBoundary (sector index) depth 0 1 1 = ray index := by
      apply (horizontal_congr (sector index)
        (fun clock => value (Affine.line apex (points index - apex) clock.re)) 1 0 ?_ depth 0 1)
      intro clock
      exact congrArg value (Affine.Triangle.point_last _ _ _ clock)
    have collapsed : verticalBoundary (sector index) depth 0 1 0 = 0 :=
      vertical_const (sector index) (value apex) 0 (fun _ => congrArg value (Affine.line_zero _ _)) depth 0 1
    change _ = horizontalBoundary (sector index) depth 0 1 0 +
      verticalBoundary (sector index) depth 0 1 1 - horizontalBoundary (sector index) depth 0 1 1 -
        verticalBoundary (sector index) depth 0 1 0 at rectangleRead
    rw [firstRead, lastRead, collapsed, Purelib.Data.Gaussian.Basic.sub_zero] at rectangleRead
    exact rectangleRead
  have rays : sumFin (fun index => ray (cyclicSuccessor positive index)) = sumFin ray :=
    (bijection positive).sum_forward ray
  refine (sumFin_congr sectorBoundary).trans ?_
  rw [sumFin_sub, sumFin_add, rays]
  ring1

end Purelib.Integration.Path.Dyadic.RadialTriangles.Parameters
