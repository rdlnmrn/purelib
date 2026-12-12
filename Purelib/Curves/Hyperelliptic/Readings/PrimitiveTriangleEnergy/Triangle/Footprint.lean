module

public import Purelib.Roots.Power.Mesh.Refinement.LeafBoxes
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Uniform
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.Data.List.Membership

/-! # The actual paid triangle's exact signed footprint on its native fine boxes -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.ClippedTriangle
open Fan (Overlaps)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}

/-- Read the center and the two cached vertices of the actual prepared positive triangle. -/
@[expose] public def coordinateTriangle (saved : PreparedTriangle primitive center radius epsilon reading) :
    CoordinateTriangle :=
  ⟨center, saved.values.east, saved.values.north⟩

/-- The original paid region clipped at each actual retained native descendant box. -/
@[expose] public def DescendantFootprint (saved : PreparedTriangle primitive center radius epsilon reading)
    (coarse : Mesh coarseBudget) (fine : Mesh fineBudget) (extra : Nat)
    (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length) : Type 1 :=
  (targets : {indices : List (Fin fine.leaves.length) //
      indices = coarse.descendantLeaves fine extra depthRead parent}) ×
    Overlaps [()] targets.val (fun _ => [saved.coordinateTriangle])
      (fun index => (fine.leaves[index.val]'index.isLt).1.val)

/-- Materialize the paid region's clipping once per original fine occurrence in its saved parent leaf. -/
public def prepareDescendantFootprint (saved : PreparedTriangle primitive center radius epsilon reading)
    (coarse : Mesh coarseBudget) (fine : Mesh fineBudget) (extra : Nat)
    (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length) :
    DescendantFootprint saved coarse fine extra depthRead parent :=
  let targets := coarse.descendantLeaves fine extra depthRead parent
  let region := [saved.coordinateTriangle]
  ⟨⟨targets, rfl⟩, Overlaps.build [()] targets
    (fun _ => region) (fun index => (fine.leaves[index.val]'index.isLt).1.val)⟩

namespace DescendantFootprint

variable {saved : PreparedTriangle primitive center radius epsilon reading}
  {coarse : Mesh coarseBudget} {fine : Mesh fineBudget} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra} {parent : Fin coarse.leaves.length}

/-- Read the original clipped signed area from its retained occurrence bank. -/
@[expose] public def weight (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) : Rational :=
  Overlaps.weight (sources := [()]) (targets := footprint.1.val)
    (sourceFaces := fun _ => [saved.coordinateTriangle])
    (targetBox := fun index => (fine.leaves[index.val]'index.isLt).1.val) footprint.2 0 index

end DescendantFootprint

/-- The signed native clips recover the exact positive coordinate area of the original paid triangle.

The actual cached triangle supplies the three rational vertices. Its
retained local box lies in the chosen original leaf. Each cut reads the
box of an actual bounded descendant, which need not contain the paid
triangle as a native face.
-/
public theorem descendantFootprint_area
    (saved : PreparedTriangle primitive center radius epsilon reading)
    (coarse : Mesh coarseBudget) (fine : Mesh fineBudget) (extra : Nat)
    (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length)
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : box = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
    (within : ∀ point, box.Contains point → (coarse.leaves[parent.val]'parent.isLt).1.val.Contains point) :
    let area := sumFin footprint.weight
    area = saved.step ^ 2 / 2 ∧ 0 < area := by
  let root := (coarse.leaves[parent.val]'parent.isLt).1.val
  let triangle := saved.coordinateTriangle
  have tolerancePositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have stepBounds := triangleStep_bounds radiusPositive primitive.remainderBound_nonnegative tolerancePositive
  have stepPositive : 0 < saved.step := stepBounds.1.trans_eq saved.1.property.symm
  have stepLe : saved.step ≤ radius := saved.1.property.trans_le stepBounds.2.1
  have corners := Triangle.Right.inside center radiusPositive.le stepPositive.le stepLe
  have first : box.Contains triangle.first :=
    (congrArg (fun shape : Box => shape.Contains center) boxRead).mpr corners.1
  have second : box.Contains triangle.second :=
    (congrArg box.Contains saved.values.east_eq).mpr
      ((congrArg (fun shape : Box => shape.Contains (Triangle.Right.east center saved.step)) boxRead).mpr corners.2.1)
  have third : box.Contains triangle.third :=
    (congrArg box.Contains saved.values.north_eq).mpr
      ((congrArg (fun shape : Box => shape.Contains (Triangle.Right.north center saved.step)) boxRead).mpr corners.2.2)
  have covered (face : CoordinateTriangle) (holds : face ∈ [triangle]) :
      root.Contains face.first ∧ root.Contains face.second ∧ root.Contains face.third := by
    have same := List.Membership.mem_singleton.mp holds
    subst face
    exact ⟨within _ first, within _ second, within _ third⟩
  let native (index : Fin fine.leaves.length) := (fine.leaves[index.val]'index.isLt).1.val
  have targets := (congrArg (List.map native) footprint.1.property).trans
    (coarse.descendantLeafBoxes_eq fine extra depthRead parent)
  have area := Overlaps.source_area_native (sources := [()]) (nativeTargets := footprint.1.val)
    (sourceFaces := fun _ => [triangle]) (readBox := native) footprint.2 root extra targets 0 covered
  have determinant := (congrArg₂ (Triangle.determinant center)
    saved.values.east_eq saved.values.north_eq).trans (Triangle.Right.determinant center saved.step)
  have exactArea : sumFin footprint.weight = saved.step ^ 2 / 2 := by
    calc
      _ = CoordinateFan.areaSum [triangle] := area
      _ = coordinateTriangleArea triangle.first triangle.second triangle.third := add_zero _
      _ = _ := congrArg (fun value : Rational => value / 2) determinant
  exact ⟨exactArea,
    (Field.div_pos_direct (Arithmetic.pow_pos_direct stepPositive 2) (by decide)).trans_eq exactArea.symm⟩

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle
