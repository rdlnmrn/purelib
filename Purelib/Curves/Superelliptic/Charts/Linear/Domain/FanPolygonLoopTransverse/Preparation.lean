module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoop
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Contact
public import Purelib.Data.Fin.Check
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original sectors and signed junctions of a transverse reciprocal polygon

An ordered cyclic vertex word assigns one original fan sector to each
outgoing affine edge. Each raw vertex is checked in its two true incident
sectors. Their affine restrictions and original clockwise or
counterclockwise junction clocks are prepared once.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Cyclic.Predecessor
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockProgram lineClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {count : Nat}

set_option genInjectivity false in
/-- A nonempty ordered raw polygon with the original requested fan side of each outgoing affine edge. -/
structure Polygon (count : Nat) where
  /-- Original cyclic vertices, including any repeated occurrence. -/ vertex : Fin (count + 1) → Canonical
  /-- Original outgoing side label at the same bounded position. -/ side : Fin (count + 1) → Fin 4

constructive_injectivity Polygon

namespace Polygon

/-- The next original cyclic vertex in the supplied polygon. -/
abbrev next (index : Fin (count + 1)) : Fin (count + 1) :=
  cyclicSuccessor (Nat.succ_pos count) index

/-- The preceding original cyclic vertex of the same supplied polygon. -/
abbrev previous (index : Fin (count + 1)) : Fin (count + 1) :=
  cyclicPredecessor (Nat.succ_pos count) index

/-- The preceding original edge finishes at the same indexed physical vertex. -/
theorem next_previous (index : Fin (count + 1)) : next (previous index) = index :=
  cyclicSuccessor_predecessor (Nat.succ_pos count) index

/-- The following original vertex has this same preceding original edge. -/
theorem previous_next (index : Fin (count + 1)) : previous (next index) = index :=
  cyclicPredecessor_successor (Nat.succ_pos count) index

/-- Each original vertex must belong to the physical domain and the two distinct incident sectors. -/
@[expose] def Admitted (saved : LinearCharts curve degree) (polygon : Polygon count) (index : Fin (count + 1)) : Prop :=
  (domain saved).Contains (polygon.vertex index) ∧ polygon.vertex index ≠ 0 ∧
    ReciprocalSector (polygon.side (previous index)) (polygon.vertex index) ∧
    ReciprocalSector (polygon.side index) (polygon.vertex index) ∧
    polygon.side (previous index) ≠ polygon.side index

/-- Check the actual original vertex positions, reporting a bounded offending occurrence when there is one. -/
def check (saved : LinearCharts curve degree) (polygon : Polygon count) : Check (polygon.Admitted saved) := by
  letI : DecidablePred (polygon.Admitted saved) := fun index => by
    unfold Admitted ReciprocalSector Box.Square.Bounds
    infer_instance
  exact Check.check (polygon.Admitted saved)

/-- The complete directed affine path of one original edge, at its own native unit time. -/
@[expose] def source (polygon : Polygon count) (index : Fin (count + 1)) (time : UnitParameter) : Canonical :=
  Affine.line (polygon.vertex index) (polygon.vertex (next index) - polygon.vertex index) time.val

set_option genInjectivity false in
/-- Each original whole directed piece has its actual source path and its own fixed numeric endpoints. -/
structure Trajectory (polygon : Polygon count) where
  /-- The original physical program of each edge or joined chart run. -/
  source : Fin (count + 1) → UnitParameter → Canonical
  /-- The original first physical point of the indexed program. -/
  starts : ∀ index, source index ⟨0, by decide, by decide⟩ = polygon.vertex index
  /-- The original last physical point of the indexed program. -/
  finishes : ∀ index, source index ⟨1, by decide, by decide⟩ = polygon.vertex (next index)

constructive_injectivity Trajectory

/-- The original affine polygon gives the corresponding exact directed trajectory. -/
@[expose] def affineTrajectory (polygon : Polygon count) : Trajectory polygon :=
  ⟨polygon.source, fun _ => Affine.line_zero _ _, fun _ => Affine.line_one _ _⟩

namespace Trajectory

variable {polygon : Polygon count}

/-- One actual original edge retains its complete native program in the original fan sector. -/
abbrev Edge (saved : LinearCharts curve degree) (trajectory : Trajectory polygon) (index : Fin (count + 1)) :=
  ClockProgram saved (polygon.side index) (trajectory.source index)

/-- A supplied edge program's outgoing location uses its same native pair at the first point. -/
def startLocation (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (index : Fin (count + 1)) (edge : trajectory.Edge saved index) : saved.FanLocation (polygon.vertex index) :=
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  ⟨polygon.side index, ⟨edge.1 zero, (edge.2.property zero).trans (trajectory.starts index)⟩⟩

/-- A supplied preceding edge program's incoming location uses its same finishing pair at this vertex. -/
def finishLocation (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (index : Fin (count + 1)) (edge : trajectory.Edge saved (previous index)) :
    saved.FanLocation (polygon.vertex index) :=
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  ⟨polygon.side (previous index), ⟨edge.1 one, (edge.2.property one).trans
    ((trajectory.finishes (previous index)).trans (congrArg polygon.vertex (next_previous index)))⟩⟩

/-- A starting location retains both the supplied original side index and its actual cached clock pair. -/
theorem startLocation_read (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (index : Fin (count + 1)) (edge : trajectory.Edge saved index) :
    (trajectory.startLocation saved index edge).1 = polygon.side index ∧
      (trajectory.startLocation saved index edge).2.val = edge.1 ⟨0, by decide, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- A finishing location retains both the original preceding side and its actual cached clock pair. -/
theorem finishLocation_read (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (index : Fin (count + 1)) (edge : trajectory.Edge saved (previous index)) :
    (trajectory.finishLocation saved index edge).1 = polygon.side (previous index) ∧
      (trajectory.finishLocation saved index edge).2.val = edge.1 ⟨1, by decide, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- The original signed join of the two retained program endpoints at an actual cyclic vertex. -/
abbrev Junction (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (edges : DependentVector (trajectory.Edge saved)) (index : Fin (count + 1)) :=
  FanLocation.SignedContact (trajectory.finishLocation saved index (edges.get (previous index)))
    (trajectory.startLocation saved index (edges.get index))

/-- Prepare the actual signed contact between the two adjacent retained edge programs. -/
def prepareJunction (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (edges : DependentVector (trajectory.Edge saved)) (index : Fin (count + 1))
    (nonzero : polygon.vertex index ≠ 0)
    (differentSides : polygon.side (previous index) ≠ polygon.side index) : trajectory.Junction saved edges index := by
  let incoming := trajectory.finishLocation saved index (edges.get (previous index))
  let outgoing := trajectory.startLocation saved index (edges.get index)
  have distinct : incoming.1 ≠ outgoing.1 := fun equal =>
    differentSides ((trajectory.finishLocation_read saved index _).1.symm.trans
      (equal.trans (trajectory.startLocation_read saved index _).1))
  exact FanLocation.contact saved incoming outgoing nonzero distinct

/-- The prepared data retains one original program per edge and one exact signed join per original vertex. -/
abbrev Prepared (saved : LinearCharts curve degree) (trajectory : Trajectory polygon) :=
  (edges : DependentVector (trajectory.Edge saved)) × DependentVector (trajectory.Junction saved edges)

end Trajectory

/-- The checked straight polygon retains its original affine programs and exact signed contact bank. -/
abbrev Prepared (saved : LinearCharts curve degree) (polygon : Polygon count) :=
  polygon.affineTrajectory.Prepared saved

/-- The ordinary polygon keeps each original affine edge as its actual program. -/
abbrev Edge (saved : LinearCharts curve degree) (polygon : Polygon count) (index : Fin (count + 1)) :=
  polygon.affineTrajectory.Edge saved index

/-- Prepare a certified affine edge within its actual original sector, using sector convexity on the whole segment. -/
def prepareEdge (saved : LinearCharts curve degree) (polygon : Polygon count)
    (checked : ∀ index, polygon.Admitted saved index) (index : Fin (count + 1)) : polygon.Edge saved index := by
  have first := checked index
  have last := checked (next index)
  have lastSector : ReciprocalSector (polygon.side index) (polygon.vertex (next index)) :=
    (congrArg polygon.side (previous_next index)) ▸ last.2.2.1
  exact lineClockPath saved (polygon.vertex index) (polygon.vertex (next index)) (polygon.side index)
    first.1 last.1 (ReciprocalSector.contains_line _ _ _ first.2.2.2.1 lastSector)

/-- Materialize the original affine edge and junction banks of an admitted polygon. -/
def prepareAdmitted (saved : LinearCharts curve degree) (polygon : Polygon count)
    (checked : ∀ index, polygon.Admitted saved index) : polygon.Prepared saved :=
  let edges := DependentVector.ofFn (polygon.prepareEdge saved checked)
  ⟨edges, DependentVector.ofFn (fun index =>
    polygon.affineTrajectory.prepareJunction saved edges index (checked index).2.1 (checked index).2.2.2.2)⟩

/-- Retain the original edge and contact tables after checking the actual cyclic geometry. -/
def prepare (saved : LinearCharts curve degree) (polygon : Polygon count) :
    PSum (polygon.Prepared saved) ((index : Fin (count + 1)) × {_failure : Unit // ¬ polygon.Admitted saved index}) :=
  match polygon.check saved with
  | .valid checked => .inl (polygon.prepareAdmitted saved checked)
  | .invalid index failure => .inr ⟨index, ⟨(), failure⟩⟩

end Polygon

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse
