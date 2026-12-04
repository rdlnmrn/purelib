module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.DiscoverSharedWalls
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Topology.BranchedCover.Double.Attachment

/-! # Checked affine polygons of a closed contact word with shared original seams -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor cyclicPredecessor_successor cyclicSuccessor_predecessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Implicit.Graph (contactSharedPoint_halfPlane)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original model} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : SharedCycle order)

/-- The representative on the original outgoing wall of the indexed arc. -/
@[expose] public def exitTag (slot : Fin order.length) (steps : Nat) : Canonical :=
  ((cycle.arc slot).2.port true).point (cycle.parameter slot steps)

/-- Read the common incoming parameter from the original predecessor's retained seam. -/
public def entryParameter (slot : Fin order.length) (steps : Nat) : Rational :=
  cycle.parameter (cyclicPredecessor cycle.nonempty slot) steps

/-- The matching representative lies on the actual indexed incoming wall. -/
@[expose] public def entryTag (slot : Fin order.length) (steps : Nat) : Canonical :=
  ((cycle.arc slot).2.port false).point (cycle.entryParameter slot steps)

/-- Each chord uses the actual arc's own original entrance and exit brackets. -/
public theorem chord_in_brackets (slot : Fin order.length) (steps : Nat) :
    ((cycle.arc slot).2.port false).bracket.interval.Contains (cycle.entryParameter slot steps) ∧
      ((cycle.arc slot).2.port true).bracket.interval.Contains (cycle.parameter slot steps) := by
  have before := (cycle.parameter_in_brackets (cyclicPredecessor cycle.nonempty slot) steps).2
  change ((cycle.arc (cyclicSucc cycle.nonempty (cyclicPredecessor cycle.nonempty slot))).2.port false).bracket.interval
    |>.Contains (cycle.entryParameter slot steps) at before
  have same : cyclicSucc cycle.nonempty (cyclicPredecessor cycle.nonempty slot) = slot :=
    cyclicSuccessor_predecessor cycle.nonempty slot
  rw [same] at before
  exact ⟨before, (cycle.parameter_in_brackets slot steps).1⟩

/-- The shared incoming point remains in the actual original leaf. -/
public theorem entryTag_inside (slot : Fin order.length) (steps : Nat) :
    (cycle.arc slot).1.sample.box.Contains (cycle.entryTag slot steps) :=
  (cycle.arc slot).2.port_point_inside false (cycle.chord_in_brackets slot steps).1

/-- The shared outgoing point remains in the actual original leaf. -/
public theorem exitTag_inside (slot : Fin order.length) (steps : Nat) :
    (cycle.arc slot).1.sample.box.Contains (cycle.exitTag slot steps) :=
  (cycle.arc slot).2.port_point_inside true (cycle.chord_in_brackets slot steps).2

/-- The outgoing point and next incoming point agree on the same physical wall. -/
public theorem exit_eq_next_entry (slot : Fin order.length) (steps : Nat) :
    cycle.exitTag slot steps = cycle.entryTag (cyclicSucc cycle.nonempty slot) steps := by
  unfold exitTag entryTag entryParameter
  have same : cyclicPredecessor cycle.nonempty (cyclicSucc cycle.nonempty slot) = slot :=
    cyclicPredecessor_successor cycle.nonempty slot
  rw [same]
  exact cycle.seam_point_eq slot steps

/-- The midpoint polygon and the original level tangent have the same strict directed half-plane at every shared join.

The actual common root parameter may come from independently refined
unequal intervals on either side. The two chord velocities are the
original predecessor and successor velocities of the shared polygon word.
-/
public theorem cornerHalfPlane (slot : Fin order.length) (steps : Nat) :
    let next := cyclicSucc cycle.nonempty slot
    let port := (cycle.arc slot).2.port true
    let across (ray : Canonical) := orientedValue port.upper (port.axis.other.read ray)
    0 < across (cycle.exitTag slot steps - cycle.entryTag slot steps) ∧
      0 < across (clipTangent model (cycle.exitTag slot steps)) ∧
      0 < across (cycle.exitTag next steps - cycle.entryTag next steps) := by
  let next := cyclicSucc cycle.nonempty slot
  let previous := cyclicPredecessor cycle.nonempty slot
  have strict := (cycle.parameter_strict previous steps).2
  change (axisSpan ((cycle.arc (cyclicSucc cycle.nonempty previous)).2.port false).axis
      (cycle.arc (cyclicSucc cycle.nonempty previous)).1.sample.box).lower < cycle.entryParameter slot steps ∧
    cycle.entryParameter slot steps < (axisSpan ((cycle.arc (cyclicSucc cycle.nonempty previous)).2.port false).axis
      (cycle.arc (cyclicSucc cycle.nonempty previous)).1.sample.box).upper at strict
  have selected : cyclicSucc cycle.nonempty previous = slot := cyclicSuccessor_predecessor cycle.nonempty slot
  rw [selected] at strict
  have enters : cycle.entryParameter next steps = cycle.parameter slot steps := by
    unfold entryParameter
    exact congrArg (fun index => cycle.parameter index steps) (cyclicPredecessor_successor cycle.nonempty slot)
  dsimp only
  unfold entryTag exitTag
  rw [enters]
  exact contactSharedPoint_halfPlane (cycle.arc slot).2 (cycle.arc next).2
    (cycle.entryParameter slot steps) (cycle.parameter slot steps) (cycle.parameter next steps)
    (cycle.seam slot).aligned.1 (cycle.seam slot).aligned.2.2.1
    (cycle.seam_point_eq slot steps) (cycle.parameter_in_brackets slot steps).1
    strict (cycle.parameter_strict slot steps).1 (cycle.parameter_strict next steps).1

/-- The shared polygon retains one entry vertex per actual original arc in cyclic order. -/
@[expose] public def polygonLoop (steps : Nat) : List (Point Rational) :=
  List.ofFn fun slot : Fin order.length =>
    let tag := cycle.entryTag slot steps
    ⟨tag.re, tag.im⟩

/-- The original root rectangle in the positive direction of its Cartesian boundary. -/
@[expose] public def exteriorRectangle (box : Box) : List (Point Rational) :=
  [⟨box.xLower, box.yLower⟩, ⟨box.xUpper, box.yLower⟩,
    ⟨box.xUpper, box.yUpper⟩, ⟨box.xLower, box.yUpper⟩]

/-- Use the original root rectangle as exterior component when the tested trim keeps that boundary. -/
@[expose] public def polygonLoops (steps : Nat) (withRoot : Bool) : List (List (Point Rational)) :=
  if withRoot then [exteriorRectangle root, cycle.polygonLoop steps] else [cycle.polygonLoop steps]

/-- Check the exact shared polygon using the established affine region and incidence reader. -/
public def preparePolygon (steps : Nat) (withRoot : Bool) : Region.Preparation (cycle.polygonLoops steps withRoot) :=
  Region.prepare (cycle.polygonLoops steps withRoot)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle
