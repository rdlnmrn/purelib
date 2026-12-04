module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCut
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillMate
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Topology.Surface.Triangulation.Subdivision
-- The source sign proof reads the very same original directed port of the parent sweep.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Gluing
import Purelib.Data.Fin.Check

/-! # The triangulated Euler operation of the retained pivot wall

The new boundary sample follows the actual contact wall through its
original root bracket. The subdivision tracks finite incidence, while
the face checks certify the corresponding rational geometry.
-/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Data.Rat.Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle OrientedEdge Triangulation)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Fin (Check)

variable {model : Sparse Rational 2} {source} {cell lowCell highCell : ClipCell model source}
variable {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable (cut : parent.PivotCut low high)

/-- The indicator of the actual one-kept-corner shape of a retained child. -/
private def cutsOffCorner {leaf : ClipCell model source} {steps : Nat} : ContactPiece leaf steps → Bool
  | .sweep .. => false
  | .turn observed => observed.turn.keptCorner

/-- The retained corner at one end of the original kept-side interval. -/
private def keptEnd {leaf : ClipCell model source} {steps : Nat}
    (piece : ContactPiece leaf steps) (exit : Bool) : Canonical :=
  let port := piece.port exit
  let span := piece.portKeptSpan exit
  port.point (if port.rising then span.lower else span.upper)

/-- The exact span of the wall in the first child's retained kept-side data. -/
public def keptSpan : Bounds := cut.first.2.portKeptSpan true

/-- The actual old transverse side on which the retained cut wall starts. -/
public def wallBase : Canonical := keptEnd cut.first.2 true

/-- The original retained parent disk points in the order with the cut-off corner at index three.

The three other vertices are the remaining original endpoint and the
two retained corners on the parent's transverse sides.
-/
public def parentVertex (index : Fin 4) : Canonical :=
  let old := parent.sweepOccurrence
  let first := ContactWord.tag false old
  let last := ContactWord.tag true old
  let left := keptEnd old.2 false
  let right := keptEnd old.2 true
  let early := cutsOffCorner cut.first.2
  if index.val = 0 then if early then left else first
  else if index.val = 1 then if early then last else right
  else if index.val = 2 then if early then right else left
  else if early then first else last

/-- The original first split edge is the first incoming boundary edge of the retained corner. -/
private def firstSlot : Fin Quadrilateral.disk.boundary.length := ⟨2, by decide +kernel⟩

/-- The original second split edge is its adjacent outgoing boundary edge. -/
private def lastSlot : Fin Quadrilateral.disk.boundary.length := ⟨3, by decide +kernel⟩

/-- Insert the first actual joint on the original parent boundary. -/
private def middle : Triangulation 5 3 :=
  EdgeSplit.ofBoundary Quadrilateral.surface.incidence firstSlot

/-- The actual checked incidence after the first original boundary split. -/
private def middleGluing : Gluing middle :=
  EdgeSplit.gluing Quadrilateral.surface.incidence firstSlot

/-- The first split retains the original checked boundary-edge owners. -/
private theorem middleChecked : Incidence middleGluing :=
  EdgeSplit.incidence Quadrilateral.surface.incidence firstSlot

/-- The adjacent outgoing edge retains its own original bounded occurrence after the first split. -/
private def nextSlot : Fin middle.boundary.length :=
  EdgeSplit.oldBoundaryIndex Quadrilateral.surface.incidence firstSlot lastSlot
    (by decide +kernel : lastSlot ≠ firstSlot)

/-- The two boundary splits connect the exact original wall endpoint and root representative. -/
public def wallTriangulation : Triangulation 6 4 := EdgeSplit.ofBoundary middleChecked nextSlot

/-- The actual side-occurrence map after both original boundary splits. -/
public def wallGluing : Gluing wallTriangulation := EdgeSplit.gluing middleChecked nextSlot

/-- Both child sides of the new wall occur in the checked generated incidence. -/
public theorem wallIncidence : Incidence wallGluing := EdgeSplit.incidence middleChecked nextSlot

/-- The two retained split names are one operation on the original quadrilateral disk. -/
public def wallSubdivision : Subdivision Quadrilateral.disk wallTriangulation :=
  .splitBoundary (.splitBoundary .retain Quadrilateral.surface.incidence firstSlot) middleChecked nextSlot

/-- The physical coordinates of all vertices in the generated cut triangulation.

The first four vertices keep their original coordinates. The last two
are the actual kept endpoint and root tag of the shared pivot wall.
Their order reflects which native boundary side is encountered first.
-/
public def wallVertex (index : Fin 6) : Canonical :=
  let early := cutsOffCorner cut.first.2
  if original : index.val < 4 then cut.parentVertex ⟨index.val, original⟩
  else if index.val = 4 then if early then cut.wallBase else cut.joint
  else if early then cut.joint else cut.wallBase

/-- The two actual oriented occurrences of the newly retained wall. -/
public def wallSlot (reverse : Bool) : Slot wallTriangulation :=
  EdgeSplit.radialSlot middleChecked nextSlot reverse

/-- The new paired wall has the two genuine appended endpoints on both orientations. -/
public theorem wallSlot_edges :
    (wallSlot false).edge = (⟨5, 4⟩ : OrientedEdge 6) ∧ (wallSlot true).edge = ⟨4, 5⟩ := by
  exact ⟨rfl, rfl⟩

/-- The paired wall connects the single small triangle to one retained triangle of the other child. -/
public theorem wallSlot_faces :
    (wallIncidence.corner (wallSlot false)).face.val = 0 ∧
      (wallIncidence.corner (wallSlot true)).face.val = 1 := ⟨rfl, rfl⟩

/-- The two boundary splits add one genuine paired wall and retain the small child face. -/
public theorem wall_cells :
    wallTriangulation.faces 0 = (⟨3, 5, 4⟩ : OrientedTriangle 6) ∧
      wallTriangulation.boundary.length = 6 ∧ wallTriangulation.internalEdges.length = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- The six exterior edges are the four old sides with their two actual splits retained. -/
public theorem wall_boundary :
    wallTriangulation.boundary = [⟨3, 5⟩, ⟨5, 1⟩, ⟨0, 4⟩, ⟨4, 3⟩, ⟨1, 2⟩, ⟨2, 0⟩] := by
  rfl

/-- The small child is the single corner triangle; every other realized face is in the other child. -/
public def faceBox (face : Fin 4) : Box :=
  let early := cutsOffCorner cut.first.2
  if face.val = 0 then if early then cut.first.1.sample.box else cut.last.1.sample.box
  else if early then cut.last.1.sample.box else cut.first.1.sample.box

/-- The retained wall begins strictly inside its actual old kept transverse side. -/
public def BaseOnParent : Prop :=
  let piece := parent.sweepOccurrence.2
  let exit := !cutsOffCorner cut.first.2
  let port := piece.port exit
  let part := piece.portKeptSpan exit
  let clock := rootMidpoint (axisSpan axis cell.sample.box)
  part.lower < clock ∧ clock < part.upper ∧ cut.wallBase = port.point clock ∧
    ((port.rising = true ∧ clock < port.bracket.interval.lower) ∨
      (port.rising = false ∧ port.bracket.interval.upper < clock))

/-- The clipped wall is the same nondegenerate original retained interval on both children. -/
public def WallReady : Prop :=
  cutsOffCorner cut.first.2 ≠ cutsOffCorner cut.last.2 ∧
    cut.keptSpan = cut.last.2.portKeptSpan false ∧ 0 < cut.keptSpan.width ∧ cut.BaseOnParent

/-- All tested wall comparisons use the same retained original child data. -/
private def checkWall : Decidable cut.WallReady := by
  unfold WallReady BaseOnParent
  dsimp only
  infer_instance

/-- Write the signed doubled area of one realized triangle in its original parameter coordinates. -/
private def doubleArea {vertices : Nat} (vertex : Fin vertices → Canonical)
    (face : OrientedTriangle vertices) : Rational :=
  let a := vertex face.first
  let b := vertex face.second
  let c := vertex face.third
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- The before and after face test keeps original geometry and strict positive orientation. -/
public def Realizes {vertices : Nat} (box : Box) (vertex : Fin vertices → Canonical)
    (face : OrientedTriangle vertices) : Prop :=
  box.Contains (vertex face.first) ∧ box.Contains (vertex face.second) ∧ box.Contains (vertex face.third) ∧
    0 < doubleArea vertex face

/-- Face realization is checked by exact containment and signed area comparisons. -/
private def decideRealizes {vertices : Nat} (box : Box) (vertex : Fin vertices → Canonical)
    (face : OrientedTriangle vertices) : Decidable (Realizes box vertex face) := by
  unfold Realizes Box.Contains
  infer_instance

set_option genInjectivity false in
/-- The actual kept parent and both kept children realize the same Euler subdivision with matched wall. -/
public structure KeptWall where
  /-- Both actual incidence occurrences use the same full kept-side span. -/
  wall : cut.WallReady
  /-- The original coarse parent triangulation is realized by its actual four kept vertices. -/
  original : ∀ face : Fin 2, Realizes cell.sample.box cut.parentVertex (Quadrilateral.disk.faces face)
  /-- Every new face is positively oriented and contained in its actual original child. -/
  refined : ∀ face : Fin 4, Realizes (cut.faceBox face) cut.wallVertex (wallTriangulation.faces face)

set_option genInjectivity false in
/-- Retain the failed original wall or realized-face comparison if the finite construction cannot certify it. -/
public inductive KeptWallCheck
  | ready (geometry : cut.KeptWall)
  | wallUnresolved (failed : ¬ cut.WallReady)
  | parentFaceUnresolved (wall : cut.WallReady) (face : Fin 2)
      (failed : ¬ Realizes cell.sample.box cut.parentVertex (Quadrilateral.disk.faces face))
  | childFaceUnresolved (wall : cut.WallReady)
      (original : ∀ face : Fin 2, Realizes cell.sample.box cut.parentVertex (Quadrilateral.disk.faces face))
      (face : Fin 4) (failed : ¬ Realizes (cut.faceBox face) cut.wallVertex (wallTriangulation.faces face))

/-- Check that the actual original wall span, cut vertices and original faces realize the incidence operation. -/
public def checkKeptWall : cut.KeptWallCheck :=
  letI := cut.checkWall
  if wall : cut.WallReady then
    letI _original (face : Fin 2) := decideRealizes cell.sample.box cut.parentVertex (Quadrilateral.disk.faces face)
    letI _target (face : Fin 4) := decideRealizes (cut.faceBox face) cut.wallVertex (wallTriangulation.faces face)
    match Check.check
        (fun face : Fin 2 => Realizes cell.sample.box cut.parentVertex (Quadrilateral.disk.faces face)) with
    | .invalid face failed => .parentFaceUnresolved wall face failed
    | .valid coarse =>
      match Check.check
          (fun face : Fin 4 => Realizes (cut.faceBox face) cut.wallVertex (wallTriangulation.faces face)) with
      | .invalid face failed => .childFaceUnresolved wall coarse face failed
      | .valid fine => .ready ⟨wall, coarse, fine⟩
  else .wallUnresolved wall

namespace KeptWall

variable {cut} (geometry : cut.KeptWall)

include geometry in
/-- The full actual retained wall spans agree, including their original midpoint marker. -/
public theorem span_eq : cut.keptSpan = cut.last.2.portKeptSpan false := geometry.wall.2.1

include geometry in
/-- The exact original pivot wall is strictly interior to the selected old kept transverse side. -/
public theorem base_on_parent : cut.BaseOnParent := geometry.wall.2.2.2

include geometry in
/-- The retained endpoint has strictly negative original clipping value on the actual old side.

The selected endpoint stays clear of the original root enclosure. Strict
monotonicity of the same retained sweep gives the original polynomial
sign without evaluating at the point again or choosing an exact root.
-/
public theorem base_negative : clipValue model cut.wallBase < 0 := by
  let side := parent.directedSide (!cutsOffCorner cut.first.2)
  let span := axisSpan axis cell.sample.box
  let clock := rootMidpoint span
  let root := parent.sideBracket side
  have place : cut.wallBase = fiberPoint axis (parent.sideClock side) clock :=
    geometry.base_on_parent.2.2.1
  have clear : (parent.sweep.rising = true ∧ clock < root.interval.lower) ∨
      (parent.sweep.rising = false ∧ root.interval.upper < clock) := geometry.base_on_parent.2.2.2
  have within := parent.sideBracket_refines side
  have actual : span.Contains clock := ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  rw [place]
  cases clear with
  | inl lower =>
    have first : span.Contains root.interval.lower := ⟨within.1, root.interval.valid.trans within.2⟩
    have before := parent.sweep.strict_mono (parent.sideClock_inside side) actual first lower.2
    have signed : fiberValue model axis parent.sweep.rising (parent.sideClock side) clock < 0 :=
      before.trans_le (root.lower_eq ▸ root.below)
    rw [lower.1] at signed
    exact signed
  | inr upper =>
    have last : span.Contains root.interval.upper := ⟨within.1.trans root.interval.valid, within.2⟩
    have after := parent.sweep.strict_mono (parent.sideClock_inside side) last actual upper.2
    have signed : 0 < fiberValue model axis parent.sweep.rising (parent.sideClock side) clock :=
      (root.upper_eq ▸ root.above).trans_lt after
    rw [upper.1] at signed
    change 0 < -clipValue model (fiberPoint axis (parent.sideClock side) clock) at signed
    have original := Arithmetic.neg_lt_neg_direct signed
    rw [neg_neg, neg_zero] at original
    exact original

/-- The new edge joins both original drawn wall endpoints in either orientation. -/
public theorem edge_points (_geometry : cut.KeptWall) :
    let edge := (wallSlot false).edge
    (cut.wallVertex edge.start = cut.joint ∧ cut.wallVertex edge.finish = cut.wallBase) ∨
      (cut.wallVertex edge.start = cut.wallBase ∧ cut.wallVertex edge.finish = cut.joint) := by
  rw [wallSlot_edges.1]
  dsimp only [wallVertex]
  cases cutsOffCorner cut.first.2
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- The independent Euler count is preserved by the two certified boundary splits at this wall. -/
public theorem euler_eq (_geometry : cut.KeptWall) :
    wallTriangulation.eulerCharacteristic = Quadrilateral.disk.eulerCharacteristic :=
  wallSubdivision.euler_eq

end KeptWall
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut
