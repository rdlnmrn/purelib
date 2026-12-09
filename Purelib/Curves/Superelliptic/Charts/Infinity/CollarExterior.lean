module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.Mesh
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.QuotientFreeOmega

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {boundary : Boundary curve sheet}

/-- Read the actual annular face exposing the corresponding outer-square side. -/
@[expose] public def outerFace (index : Fin 4) : Fin 8 :=
  ⟨2 * index.val, by have bounded := index.isLt; omega0⟩

/-- Read the actual directed exterior occurrence of the supplied collar. -/
@[expose] public def outerEdge (collar : Collar boundary) (index : Fin 4) : Stokes.OrientedEdge 8 :=
  collar.geometry.faceEdge (outerFace index) 0

/-- The retained outer side goes from its original corner to its original cyclic successor. -/
public theorem outerEdge_vertices (collar : Collar boundary) (index : Fin 4) :
    collar.outerEdge index =
      ⟨Box.Square.Collar.outerIndex index,
        Box.Square.Collar.outerIndex (cyclicSuccessor (by decide) index)⟩ ∧
    collar.outerEdge index =
      VertexSewing.OrientedEdge.map Box.Square.Collar.outerIndex (Box.Square.edge index) := by
  by_cases bottom : index.val = 0
  · have same : index = 0 := Fin.ext bottom
    subst index
    exact ⟨rfl, rfl⟩
  by_cases right : index.val = 1
  · have same : index = 1 := Fin.ext right
    subst index
    exact ⟨rfl, rfl⟩
  by_cases top : index.val = 2
  · have same : index = 2 := Fin.ext top
    subst index
    exact ⟨rfl, rfl⟩
  have same : index = 3 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  exact ⟨rfl, rfl⟩

/-- Each actual collar-edge clock is the same original outer square side's directed parameter. -/
public theorem outerEdge_point (collar : Collar boundary) (index : Fin 4) (time : Rational) :
    collar.geometry.edgePoint (collar.outerEdge index) time =
      Box.Square.edgePoint collar.outerBoundary.radius index time := by
  have edge := (collar.outerEdge_vertices index).2
  exact (congrArg (fun occurrence => collar.geometry.edgePoint occurrence time) edge).trans
    (congrArg₂ (fun first last => Affine.line first (last - first) time)
      (collar.vertex_outer (Box.Square.edge index).start) (collar.vertex_outer (Box.Square.edge index).finish))

/-- The retained cap-ray selector locates the actual outer side on the same ray and clock.

The original cap selection supplies its ordered edge, clock and positive
factor. Rescaling that edge to the collar's outer radius uses all three
values without a second side selection, including at corner ties.
-/
public theorem outerEdge_point_exterior (collar : Collar boundary) {point : Gaussian.Basic.Canonical}
    (selected : Box.Square.ExteriorSelection boundary.radius point) :
    collar.geometry.edgePoint (collar.outerEdge selected.1) selected.2.val.2 =
      Gaussian.Scale.scale ((collar.outerBoundary.radius / boundary.radius) * selected.2.val.1) point := by
  let time := selected.2.val.2
  let ratio := collar.outerBoundary.radius / boundary.radius
  have radiusRead : ratio * boundary.radius = collar.outerBoundary.radius :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ boundary.radius_positive.ne'
  exact (collar.outerEdge_point selected.1 time).trans
    ((congrArg (fun radius => Box.Square.edgePoint radius selected.1 time) radiusRead).symm.trans
      (selected.edgePoint_scale ratio))

/-- Every unit clock on the actual filled collar edge stays on its retained outer parameter square. -/
public theorem outerEdge_onBoundary (collar : Collar boundary) (index : Fin 4) {time : Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary collar.outerBoundary.box (collar.geometry.edgePoint (collar.outerEdge index) time) :=
  Eq.mpr (congrArg (Box.Boundary.OnBoxBoundary collar.outerBoundary.box) (collar.outerEdge_point index time))
    (Box.Square.edgePoint_onBoundary collar.outerBoundary.radius_positive.le index inside)

/-- The filled collar boundary consists of its four original exterior face occurrences in order. -/
public theorem outerEdge_boundary (collar : Collar boundary) :
    collar.filledMesh.boundary =
      [collar.outerEdge 0, collar.outerEdge 1, collar.outerEdge 2, collar.outerEdge 3] := by
  exact collar.filledMesh_boundary

/-- Reversing the filled boundary reverses both its original side order and each actual edge. -/
public theorem outerEdge_reverse_boundary (collar : Collar boundary) :
    collar.filledMesh.boundary.reverse.map Stokes.OrientedEdge.reverse =
      [(collar.outerEdge 3).reverse, (collar.outerEdge 2).reverse,
        (collar.outerEdge 1).reverse, (collar.outerEdge 0).reverse] := by
  rw [collar.outerEdge_boundary]
  rfl

/-- Read the geometric input of the actual outer annular face occurrence. -/
@[expose] public def outerEdgeInput (collar : Collar boundary) (index : Fin 4) (time : Rational) :
    GeometricApproximation :=
  collar.edgeInput (outerFace index) 0 time

/-- The reversed outer edge at the opposite clock is the same whole incoming program. -/
public theorem outerEdgeInput_reverse (collar : Collar boundary) (index : Fin 4) (time : Rational) :
    GeometricApproximation.exact (collar.geometry.edgePoint (collar.outerEdge index).reverse (1 - time)) =
      collar.outerEdgeInput index time :=
  congrArg GeometricApproximation.exact (collar.geometry.edgePoint_reverse (collar.outerEdge index) time)

/-- Read the original face-edge preparation with its original strip and bank. -/
public abbrev OuterEdgePreparation (collar : Collar boundary) (index : Fin 4) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :=
  EdgePreparation collar (outerFace index) 0 time inside

/-- Prepare the same two affine image programs on one actual outer edge of the filled collar. -/
public def prepareOuterEdge (collar : Collar boundary) (index : Fin 4) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : OuterEdgePreparation collar index time inside :=
  collar.prepareEdge (outerFace index) 0 time inside

/-- The original outer-edge base samples use the reciprocal of its exact primitive parameter power.

This reads the actual outer boundary's original denominator at the same
point as the retained face program. The directed nonlinear image is
therefore available at every supplied clock.
-/
public theorem outerEdge_base_sample (collar : Collar boundary) (index : Fin 4) (time : Rational)
    {inside : 0 ≤ time ∧ time ≤ 1} (prepared : OuterEdgePreparation collar index time inside) (stage : Nat) :
    (progressiveBaseSamples curve (collar.outerEdgeInput index time) prepared.apart).sample stage =
      1 / (collar.geometry.edgePoint (collar.outerEdge index) time ^ curve.infinityBasePower) :=
  (collar.outerBoundary.base_sample (collar.outerEdgeInput index time) prepared.apart stage).trans
    (congrArg (fun value => 1 / value)
      (collar.outerBoundary.denominator_eval (collar.geometry.edgePoint (collar.outerEdge index) time)))

/-- Consecutive outer occurrences share their exact original incoming program at the cyclic corner. -/
public theorem outerEdgeInput_join (collar : Collar boundary) (index : Fin 4) :
    collar.outerEdgeInput index 1 =
      collar.outerEdgeInput (cyclicSuccessor (by decide) index) 0 := by
  apply congrArg GeometricApproximation.exact
  have last := congrArg Stokes.OrientedEdge.finish (collar.outerEdge_vertices index).1
  have next := congrArg Stokes.OrientedEdge.start
    (collar.outerEdge_vertices (cyclicSuccessor (by decide) index)).1
  let edge := collar.outerEdge index
  let following := collar.outerEdge (cyclicSuccessor (by decide) index)
  change collar.geometry.edgePoint edge 1 = collar.geometry.edgePoint following 0
  exact (Affine.line_one (collar.vertex edge.start) (collar.vertex edge.finish)).trans
    ((congrArg collar.vertex (last.trans next.symm)).trans
      (Affine.line_zero (collar.vertex following.start)
        (collar.vertex following.finish - collar.vertex following.start)).symm)

/-- Equal whole input programs give an operational comparison of the same original sampled stream. -/
private def equivalentInputs {first second : GeometricApproximation} (same : first = second) :
    Equivalent first.toApproximation second.toApproximation := by
  cases same
  exact Equivalent.refl _

/-- Compare both cached affine images at the actual shared corner of consecutive outer occurrences. -/
public def outerEdgeImages_join (collar : Collar boundary) (index : Fin 4)
    (first : OuterEdgePreparation collar index 1 (by constructor <;> decide))
    (second : OuterEdgePreparation collar (cyclicSuccessor (by decide) index) 0 (by constructor <;> decide)) :
    NamedEquivalent first.base.name second.base.name × NamedEquivalent first.value.name second.value.name :=
  first.respects second (equivalentInputs (collar.outerEdgeInput_join index))

/-- Read the positive-real radial connector joining the actual inner and outer right-side midpoints. -/
@[expose] public def anchorRadialInput (collar : Collar boundary) (time : Rational) : GeometricApproximation :=
  let first := (collar.capEdgeInput 1 (1 / 2)).sample 0
  let last := (collar.outerEdgeInput 1 (1 / 2)).sample 0
  GeometricApproximation.exact (Affine.line first (last - first) time)

/-- The connector starts at the exact original cap-anchor input. -/
public theorem anchorRadialInput_start (collar : Collar boundary) :
    collar.anchorRadialInput 0 = collar.capEdgeInput 1 (1 / 2) :=
  congrArg GeometricApproximation.exact
    (Affine.line_zero ((collar.capEdgeInput 1 (1 / 2)).sample 0)
      ((collar.outerEdgeInput 1 (1 / 2)).sample 0 - (collar.capEdgeInput 1 (1 / 2)).sample 0))

/-- The connector finishes at the exact original outer-right midpoint input. -/
public theorem anchorRadialInput_finish (collar : Collar boundary) :
    collar.anchorRadialInput 1 = collar.outerEdgeInput 1 (1 / 2) :=
  congrArg GeometricApproximation.exact
    (Affine.line_one ((collar.capEdgeInput 1 (1 / 2)).sample 0) ((collar.outerEdgeInput 1 (1 / 2)).sample 0))

/-- Every clock of the anchored connector stays inside the same retained right-hand strip. -/
public theorem anchorRadial_inside (collar : Collar boundary) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    (collar.box 1).Contains ((collar.anchorRadialInput time).sample stage) := by
  have first : (collar.box 1).Contains ((collar.capEdgeInput 1 (1 / 2)).sample 0) :=
    collar.capEdge_inside 1 (by constructor <;> decide) 0
  have last : (collar.box 1).Contains ((collar.outerEdgeInput 1 (1 / 2)).sample 0) :=
    collar.geometry.faceEdge_point_inside (outerFace 1) 0 (by constructor <;> decide)
  exact Box.contains_line first last inside

/-- Read the original right-strip preparation at the anchored connector. -/
public abbrev AnchorRadialPreparation (collar : Collar boundary) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :=
  Prepared collar 1 (collar.anchorRadialInput time) (collar.anchorRadial_inside time inside)

/-- Prepare both affine image programs of the anchored radial connector in the original bank. -/
public def prepareAnchorRadial (collar : Collar boundary) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : AnchorRadialPreparation collar time inside :=
  collar.prepare 1 (collar.anchorRadialInput time) (collar.anchorRadial_inside time inside)

/-- Compare the supplied original cap-anchor programs with the supplied connector's start programs. -/
public def anchorRadialImages_start (collar : Collar boundary)
    (anchor : collar.CapSeamPreparation 1 (1 / 2) (by constructor <;> decide))
    (radial : AnchorRadialPreparation collar 0 (by constructor <;> decide)) :
    NamedEquivalent anchor.1.base.name radial.base.name × NamedEquivalent anchor.1.value.name radial.value.name :=
  anchor.1.respects radial (equivalentInputs collar.anchorRadialInput_start.symm)

/-- Compare the supplied connector's final programs with the original outer-edge midpoint programs. -/
public def anchorRadialImages_finish (collar : Collar boundary)
    (radial : AnchorRadialPreparation collar 1 (by constructor <;> decide))
    (outer : OuterEdgePreparation collar 1 (1 / 2) (by constructor <;> decide)) :
    NamedEquivalent radial.base.name outer.base.name × NamedEquivalent radial.value.name outer.value.name :=
  radial.respects outer (equivalentInputs collar.anchorRadialInput_finish)

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
