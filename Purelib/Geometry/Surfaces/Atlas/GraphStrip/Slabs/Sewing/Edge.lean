module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
-- Read the same chart-side clock body to identify the original retained rational map.
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Rational curves of original sewn edge occurrences -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im mul_re mul_im sub_re sub_im)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (displacement transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Integration.Partition (Interval)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational}
  (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)

/-- The affine unit clock of the original directed edge in its own chart. -/
@[expose] def edgeClock : RationalMap :=
  let first := layout.sourcePoint corner
  let last := layout.sourcePoint corner.next
  RationalMap.Affine.ofMatrix ⟨last.x - first.x, 0, last.y - first.y, 0⟩ first

/-- The affine clock has the same parameter reading as the original occurrence. -/
theorem edgeClock_eval (time : Rational) :
    (edgeClock layout corner).eval ⟨time, 0⟩ = layout.edgeParameter corner time := by
  let first := layout.sourcePoint corner
  let last := layout.sourcePoint corner.next
  unfold edgeClock edgeParameter
  rw [RationalMap.Affine.eval]
  apply Point.ext
  · rw [Point.Affine.affineCombination_x]
    change ((last.x - first.x) * time + 0 * 0) + first.x = (1 - time) * first.x + time * last.x
    ring1
  · rw [Point.Affine.affineCombination_y]
    change ((last.y - first.y) * time + 0 * 0) + first.y = (1 - time) * first.y + time * last.y
    ring1

/-- The original directed edge is evaluated in the rational map of its owning strip chart. -/
@[expose] def edgeMap : RationalMap :=
  (strips (layout.source corner.face).1).forward.compose (edgeClock layout corner)

/-- The edge's affine source clock transports the original chart denominator at the same tag. -/
theorem edgeMap_denominator (time : Rational) (component : Fin 2) :
    (environment (layout.edgeMap corner) component).denominator.eval (environment (⟨time, 0⟩ : Point Rational)) =
      (environment (strips (layout.source corner.face).1).forward component).denominator.eval
        (environment (layout.edgeParameter corner time)) := by
  let clock := edgeClock layout corner
  let native : Point Rational := ⟨time, 0⟩
  have unit (index : Fin 2) : (environment clock index).denominator.eval (environment native) = 1 := by
    have original : (environment clock index).denominator = Sparse.constant 1 :=
      RationalMap.Affine.coordinate_denominator _ _ index
    rw [original, Sparse.eval_constant]
  unfold edgeMap
  rw [RationalMap.coordinate_compose, RationalFunction.compose_denominator_of_unit_coordinates _ _ _ unit]
  apply Sparse.eval_congr
  intro index
  exact ((clock.coordinate_eval native index).symm).trans
    (congrArg (fun point => environment point index) (edgeClock_eval layout corner time))

/-- The original edge map is defined on the closed unit clock. -/
theorem edgeMap_defined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (layout.edgeMap corner).Defined ⟨time, 0⟩ := by
  have inner : (edgeClock layout corner).Defined ⟨time, 0⟩ := RationalMap.Affine.defined _ _ _
  have outer := layout.edgeParameter_defined corner time lower upper
  exact RationalMap.compose_defined _ _ _ inner ((edgeClock_eval layout corner time).symm ▸ outer)

/-- The map reads the exact physical curve of the original directed occurrence. -/
theorem edgeMap_eval (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (layout.edgeMap corner).eval ⟨time, 0⟩ = layout.edgePoint corner time := by
  have inner : (edgeClock layout corner).Defined ⟨time, 0⟩ := RationalMap.Affine.defined _ _ _
  have outer := layout.edgeParameter_defined corner time lower upper
  have composed := RationalMap.compose_eval _ _ _ inner ((edgeClock_eval layout corner time).symm ▸ outer)
  unfold edgeMap
  rw [composed, edgeClock_eval]
  rfl

/-- Restrict the original directed edge map to its actual horizontal unit clock. -/
@[expose] def edgeLine : RationalMap.Horizontal (layout.edgeMap corner) 0 :=
  RationalMap.Horizontal.ofMap (layout.edgeMap corner) 0

/-- The quotient curve keeps the original edge position throughout its closed clock. -/
theorem edgeLine_point (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (layout.edgeLine corner).curve.point time =
      (⟨(layout.edgePoint corner time).x, (layout.edgePoint corner time).y⟩ : Canonical) :=
  ((layout.edgeLine corner).point time (layout.edgeMap_defined corner time lower upper)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (layout.edgeMap_eval corner time lower upper))

set_option genInjectivity false in
/-- The original quotient edge and its retained first and second derivatives. -/
structure EdgeJet where
  /-- The actual curve read by both derivatives. -/
  curve : RationalCurve
  /-- The quotient curve restricts the original edge occurrence. -/
  curve_eq : curve = (layout.edgeLine corner).curve
  /-- The formal first derivative of the same original curve. -/
  first : curve.Differential
  /-- The formal derivative of the original tangent curve. -/
  second : first.tangentCurve.Differential

/-- Prepare an edge's original quotient and both derivatives once. -/
def edgeJet : EdgeJet layout corner :=
  let curve := (layout.edgeLine corner).curve
  let first := RationalCurve.Differential.ofCurve curve
  ⟨curve, rfl, first, .ofCurve first.tangentCurve⟩

/-- The retained curve reads the original directed physical edge at the same time. -/
theorem EdgeJet.point (jet : EdgeJet layout corner) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    jet.curve.point time =
      (⟨(layout.edgePoint corner time).x, (layout.edgePoint corner time).y⟩ : Canonical) := by
  rw [jet.curve_eq]
  exact layout.edgeLine_point corner time lower upper

section

variable {layout}

/-- The original edge quotient has its genuine denominator on the closed unit clock. -/
theorem EdgeJet.defined {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : jet.curve.denominatorAt time ≠ 0 := by
  rw [jet.curve_eq]
  exact (layout.edgeLine corner).defined time (layout.edgeMap_defined corner time lower upper)

end

attribute [local irreducible] GraphStrip.forward in
/-- The actual quotient tangent is its original chart Jacobian applied to its signed source displacement.

The two endpoints and the original affine parameter are retained even for
a diagonal or a vertical original occurrence.
-/
theorem EdgeJet.tangent_transform (jet : EdgeJet layout corner)
    (expressions : RationalMap.Expressions (strips (layout.source corner.face).1).forward)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let derivative := Matrix.RationalFunctions.eval (environment (layout.edgeParameter corner time))
      expressions.jacobian
    (⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ : Point Rational) =
      transform derivative (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.next)) := by
  rcases jet with ⟨curve, original, differential, acceleration⟩
  cases original
  let clock := edgeClock layout corner
  let source := RationalMap.Horizontal.ofMap clock 0
  let sourceDifferential := RationalCurve.Differential.ofCurve source.curve
  let innerExpressions := RationalMap.Expressions.ofMap clock
  let first := layout.sourcePoint corner
  let last := layout.sourcePoint corner.next
  let matrix : Matrix Rational := ⟨last.x - first.x, 0, last.y - first.y, 0⟩
  have inside : clock.Defined ⟨time, 0⟩ := RationalMap.Affine.defined matrix first _
  have outer := layout.edgeParameter_defined corner time lower upper
  have mapped := edgeClock_eval layout corner time
  have reads := RationalMap.Horizontal.tangent_compose (composite := layout.edgeMap corner) rfl
    source (layout.edgeLine corner) sourceDifferential differential expressions innerExpressions
    (RationalMap.Expressions.ofMap (layout.edgeMap corner)) time inside (mapped.symm ▸ outer)
  let point : Point Rational := ⟨time, 0⟩
  have nativeTangent := source.tangent sourceDifferential innerExpressions time inside
  have affine := RationalMap.Affine.jacobian matrix first (map := clock) rfl innerExpressions point
  rw [innerExpressions.jacobian_eq] at affine
  have horizontal := congrArg (fun value : Matrix Rational => value.a) affine
  have vertical := congrArg (fun value : Matrix Rational => value.c) affine
  change ((innerExpressions.first.get 0).get 0).eval (environment point) = matrix.a at horizontal
  change ((innerExpressions.first.get 0).get 1).eval (environment point) = matrix.c at vertical
  have realTangent := congrArg (fun value : Canonical => value.re) nativeTangent
  have imagTangent := congrArg (fun value : Canonical => value.im) nativeTangent
  have velocity : (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ :
      Point Rational) = displacement first last := by
    apply Point.ext
    · change (sourceDifferential.tangent time).re = matrix.a
      exact realTangent.trans horizontal
    · change (sourceDifferential.tangent time).im = matrix.c
      exact imagTangent.trans vertical
  let derivative := fun parameter : Point Rational =>
    Matrix.RationalFunctions.eval (environment parameter) expressions.jacobian
  have moved := congrArg (transform (derivative (clock.eval point))) velocity
  have same := congrArg (fun parameter : Point Rational =>
    transform (derivative parameter) (displacement first last)) mapped
  exact reads.trans (moved.trans same)

/-- The original global directed occurrence of a positively oriented cell side. -/
def cellSide (bank : Fin bankCount) (cell : (layout.banks bank).Cell) (side : Boundary.Index) :
    Corner layout.triangulation :=
  let localSide := (layout.banks bank).sideCorner cell side
  layout.corner ⟨bank, localSide.face⟩ localSide.position

/-- The cell side's inherited original bank is the one used to construct its chart. -/
theorem cellSide_bank (bank : Fin bankCount) (cell : (layout.banks bank).Cell) (side : Boundary.Index) :
    (layout.source (layout.cellSide bank cell side).face).1 = bank :=
  congrArg Sigma.fst (layout.source_corner ⟨bank, ((layout.banks bank).sideCorner cell side).face⟩
    ((layout.banks bank).sideCorner cell side).position)

/-- The original cell side has the actual signed endpoints of its own parameter box. -/
private theorem parameterSide_endpoints {strip : GraphStrip} {cuts : List Rational}
    (slabs : Slabs strip cuts) (cell : slabs.Cell) (side : Boundary.Index) :
    let child := slabs.stripAt cell
    let localSide := slabs.sideCorner cell side
    let first := Corners.sideStart child.box side
    let last := Corners.sideFinish child.box side
    (parameterVertex slabs localSide.vertex = ⟨first.re, first.im⟩) ∧
      (parameterVertex slabs localSide.next.vertex = ⟨last.re, last.im⟩) := by
  let child := slabs.stripAt cell
  let localSide := slabs.sideCorner cell side
  let quad := slabs.quadrilateral cell
  have firstEdge := congrArg (fun edge => edge.start) (slabs.sideCorner_edge cell side)
  have lastEdge := congrArg (fun edge => edge.finish) (slabs.sideCorner_edge cell side)
  change localSide.vertex = (quad.boundaryEdge side).start at firstEdge
  change localSide.next.vertex = (quad.boundaryEdge side).finish at lastEdge
  dsimp only
  rw [firstEdge, lastEdge]
  have bottomLeft : parameterVertex slabs quad.first = ⟨child.horizontal.lower, 0⟩ := by
    change parameterVertex slabs (slabs.lowerVertex cell.castSucc) = _
    rw [parameterVertex_lower, Interval.Chain.endpoint_start]
    rfl
  have bottomRight : parameterVertex slabs quad.second = ⟨child.horizontal.upper, 0⟩ := by
    change parameterVertex slabs (slabs.lowerVertex cell.succ) = _
    rw [parameterVertex_lower, slabs.chain.endpoint_finish]
    rfl
  have topRight : parameterVertex slabs quad.third = ⟨child.horizontal.upper, 1⟩ := by
    change parameterVertex slabs (slabs.upperVertex cell.succ) = _
    rw [parameterVertex_upper, slabs.chain.endpoint_finish]
    rfl
  have topLeft : parameterVertex slabs quad.fourth = ⟨child.horizontal.lower, 1⟩ := by
    change parameterVertex slabs (slabs.upperVertex cell.castSucc) = _
    rw [parameterVertex_upper, Interval.Chain.endpoint_start]
    rfl
  have allSides : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases allSides side with rfl | rfl | rfl | rfl
  · exact ⟨bottomLeft, bottomRight⟩
  · exact ⟨bottomRight, topRight⟩
  · exact ⟨topRight, topLeft⟩
  · exact ⟨topLeft, bottomLeft⟩

/-- The sewn side and the original cell strip use the same rational map on the same unit clock. -/
theorem edgeMap_eq_cellSide (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (side : Boundary.Index) :
    layout.edgeMap (layout.cellSide bank cell side) = Boundary.image ((layout.banks bank).stripAt cell) side := by
  let child := (layout.banks bank).stripAt cell
  let localSide := (layout.banks bank).sideCorner cell side
  let first := Corners.sideStart child.box side
  let last := Corners.sideFinish child.box side
  let original : FaceOccurrence layout.banks := ⟨bank, localSide.face⟩
  have endpoints := parameterSide_endpoints (layout.banks bank) cell side
  have sourceFirst : layout.sourcePoint (layout.cellSide bank cell side) = ⟨first.re, first.im⟩ :=
    (layout.sourcePoint_corner original localSide.position).trans endpoints.1
  have sourceLast : layout.sourcePoint (layout.cellSide bank cell side).next = ⟨last.re, last.im⟩ := by
    change layout.sourcePoint (layout.corner original localSide.position).next = _
    rw [layout.corner_next]
    exact (layout.sourcePoint_corner original localSide.next.position).trans endpoints.2
  have same : child.forward = (strips bank).forward := GraphStrip.forward_eq_of_ordinates rfl rfl
  unfold edgeMap Boundary.image
  rw [layout.cellSide_bank bank cell side, ← same]
  apply congrArg child.forward.compose
  unfold edgeClock Boundary.clock Boundary.displacement
  rw [sourceFirst, sourceLast]
  rfl

/-- The actual sewn cell-side curve is the directed original strip boundary curve at the same clock. -/
theorem edgePoint_cellSide (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (side : Boundary.Index) (time : Rational) :
    let child := (layout.banks bank).stripAt cell
    layout.edgePoint (layout.cellSide bank cell side) time =
      child.forward.eval (Boundary.parameter child side time) := by
  let child := (layout.banks bank).stripAt cell
  let localSide := (layout.banks bank).sideCorner cell side
  let first := Corners.sideStart child.box side
  let last := Corners.sideFinish child.box side
  let original : FaceOccurrence layout.banks := ⟨bank, localSide.face⟩
  have endpoints := parameterSide_endpoints (layout.banks bank) cell side
  have sourceFirst : layout.sourcePoint (layout.cellSide bank cell side) = ⟨first.re, first.im⟩ :=
    (layout.sourcePoint_corner original localSide.position).trans endpoints.1
  have sourceLast : layout.sourcePoint (layout.cellSide bank cell side).next = ⟨last.re, last.im⟩ := by
    change layout.sourcePoint (layout.corner original localSide.position).next = _
    rw [layout.corner_next]
    exact (layout.sourcePoint_corner original localSide.next.position).trans endpoints.2
  have source : layout.edgeParameter (layout.cellSide bank cell side) time = Boundary.parameter child side time := by
    unfold edgeParameter
    rw [sourceFirst, sourceLast]
    have read := Boundary.parameter_eq child side time
    have firstCoordinate : (Boundary.parameter child side time).x =
        (Purelib.Geometry.Rational.Affine.line first (last - first) time).re := congrArg Canonical.re read
    have secondCoordinate : (Boundary.parameter child side time).y =
        (Purelib.Geometry.Rational.Affine.line first (last - first) time).im := congrArg Canonical.im read
    apply Point.ext
    · rw [Point.Affine.affineCombination_x, firstCoordinate]
      change (1 - time) * first.re + time * last.re = _
      dsimp only [Purelib.Geometry.Rational.Affine.line, add_re,
        mul_re, sub_re]
      rw [Purelib.Data.Gaussian.Cast.ofCoordinate_re, Purelib.Data.Gaussian.Cast.ofCoordinate_im]
      ring1
    · rw [Point.Affine.affineCombination_y, secondCoordinate]
      change (1 - time) * first.im + time * last.im = _
      dsimp only [Purelib.Geometry.Rational.Affine.line, add_im,
        mul_im, sub_im]
      rw [Purelib.Data.Gaussian.Cast.ofCoordinate_re, Purelib.Data.Gaussian.Cast.ofCoordinate_im]
      ring1
  have same : child.forward = (strips bank).forward := GraphStrip.forward_eq_of_ordinates rfl rfl
  change layout.edgePoint (layout.cellSide bank cell side) time =
    child.forward.eval (Boundary.parameter child side time)
  unfold edgePoint
  rw [layout.cellSide_bank bank cell side, source, same]

/-- The same retained edge curve and the native strip side read the original cell at the same time. -/
theorem EdgeJet.point_eq_cellSide (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (side : Boundary.Index) (jet : EdgeJet layout (layout.cellSide bank cell side))
    (native : Boundary.Side ((layout.banks bank).stripAt cell) side)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    jet.curve.point time = native.curve.point time := by
  have regular := (layout.banks bank).regularAt (layout.regular bank) cell
  rw [EdgeJet.point layout (layout.cellSide bank cell side) jet time lower upper,
    layout.edgePoint_cellSide bank cell side time]
  exact (native.eval regular time lower upper).symm

/-- The retained original side tangent agrees with the native strip derivative at the same clock.

The position identity holds on the whole nondegenerate unit interval, and
both original quotient denominators remain nonzero there.
-/
theorem EdgeJet.tangent_eq_cellSide (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (side : Boundary.Index) (jet : EdgeJet layout (layout.cellSide bank cell side))
    (native : Boundary.Side ((layout.banks bank).stripAt cell) side)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    jet.first.tangent time = native.differential.tangent time := by
  have regular := (layout.banks bank).regularAt (layout.regular bank) cell
  exact RationalCurve.Differential.tangent_eq_of_interval native.differential jet.first
    0 1 (by decide +kernel) (fun parameter start finish =>
      ⟨native.defined regular parameter start finish, jet.defined parameter start finish,
        EdgeJet.point_eq_cellSide layout bank cell side jet native parameter start finish⟩)
    time (native.defined regular time lower upper) (jet.defined time lower upper)

/-- The exact original directed diagonal occurrences of a single generated cell.

The first triangle leaves its third corner for its first, and the second
triangle traverses the reverse diagonal from its first corner.
-/
def cellDiagonal (bank : Fin bankCount) (cell : (layout.banks bank).Cell) (reversed : Bool) :
    Corner layout.triangulation :=
  match reversed with
  | false => layout.corner ⟨bank, cell.castAdd _⟩ 2
  | true => layout.corner ⟨bank, cell.natAdd _⟩ 0

/-- The directed diagonal is the first triangle's last original corner. -/
theorem cellDiagonal_false (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    layout.cellDiagonal bank cell false = layout.corner ⟨bank, cell.castAdd _⟩ 2 := (rfl)

/-- The reverse diagonal is the second triangle's first original corner. -/
theorem cellDiagonal_true (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    layout.cellDiagonal bank cell true = layout.corner ⟨bank, cell.natAdd _⟩ 0 := (rfl)

/-- The original four directed cell sides select their exact global face positions in boundary order. -/
theorem cellSides_eq (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    (List.ofFn fun side => layout.cellSide bank cell side) =
      [layout.corner ⟨bank, cell.castAdd _⟩ 0, layout.corner ⟨bank, cell.castAdd _⟩ 1,
        layout.corner ⟨bank, cell.natAdd _⟩ 1, layout.corner ⟨bank, cell.natAdd _⟩ 2] := by
  let lift (localSide : Corner (layout.banks bank).triangulation) :=
    layout.corner ⟨bank, localSide.face⟩ localSide.position
  have sides := congrArg (List.map lift) ((layout.banks bank).sideCorners_eq cell)
  rw [OfFn.Basic.map_ofFn] at sides
  exact sides

/-- The two actual cell diagonals read the original strip map in opposite directions.

Both occurrences lie in the same original chart. The local reversed
endpoints give a reversed affine parameter segment before applying that
chart, without relying on how a global repeated edge label was paired.
-/
theorem edgePoint_cellDiagonal_reverse (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (time : Rational) :
    layout.edgePoint (layout.cellDiagonal bank cell true) time =
      layout.edgePoint (layout.cellDiagonal bank cell false) (1 - time) := by
  let slabs := layout.banks bank
  let first : FaceOccurrence layout.banks := ⟨bank, cell.castAdd _⟩
  let last : FaceOccurrence layout.banks := ⟨bank, cell.natAdd _⟩
  let a : Corner slabs.triangulation := ⟨cell.castAdd _, 2⟩
  let b : Corner slabs.triangulation := ⟨cell.natAdd _, 0⟩
  have opposite : b.edge = a.edge.reverse := slabs.diagonal_edges_reverse cell
  have start : b.vertex = a.next.vertex := congrArg Stokes.OrientedEdge.start opposite
  have finish : b.next.vertex = a.vertex := congrArg Stokes.OrientedEdge.finish opposite
  have firstPoint : layout.sourcePoint (layout.corner last 0) =
      layout.sourcePoint (layout.corner first 2).next := by
    rw [layout.corner_next, layout.sourcePoint_corner, layout.sourcePoint_corner]
    exact congrArg (parameterVertex slabs) start
  have lastPoint : layout.sourcePoint (layout.corner last 0).next =
      layout.sourcePoint (layout.corner first 2) := by
    rw [layout.corner_next, layout.sourcePoint_corner, layout.sourcePoint_corner]
    exact congrArg (parameterVertex slabs) finish
  have sourceFirst := congrArg Sigma.fst (layout.source_corner first 2)
  have sourceLast := congrArg Sigma.fst (layout.source_corner last 0)
  change layout.edgePoint (layout.corner last 0) time = layout.edgePoint (layout.corner first 2) (1 - time)
  unfold edgePoint edgeParameter
  rw [sourceFirst, sourceLast, firstPoint, lastPoint]
  apply congrArg (strips bank).forward.eval
  apply Point.ext
  · simp only [Point.Affine.affineCombination_x]
    ring1
  · simp only [Point.Affine.affineCombination_y]
    ring1

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
