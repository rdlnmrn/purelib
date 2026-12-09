module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoopTransverse.Preparation
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath.TransverseLoop
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Path
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingRetraction

/-!
# The native closed cycle of an original transverse reciprocal polygon

The original cyclic junction bank fixes the two signed endpoint
occurrences of every whole edge. The terminal occurrence wraps to the
same initial contact, and the path reads every original source edge in
order with its actual reciprocal coordinate.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Polygon.Trajectory

open Purelib.Data.List (Path)
open Purelib.Data.List.OfFn.Basic (ofFn_congr)
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {count : Nat} {saved : LinearCharts curve degree} {polygon : Polygon count} {trajectory : Trajectory polygon}

/-- The extra terminal position reads the original first finite index. -/
private def cycleIndex (position : Fin (count + 2)) : Fin (count + 1) :=
  if inside : position.val < count + 1 then ⟨position.val, inside⟩ else 0

/-- Read an original bounded cyclic contact and repeat only its initial position at the terminal index. -/
def contactAt (prepared : trajectory.Prepared saved) (position : Fin (count + 2)) : ChartPath.Contact :=
  (prepared.2.get (cycleIndex position)).1

/-- Each ordinary starting position reads its actual original signed contact. -/
theorem contactAt_castSucc (prepared : trajectory.Prepared saved) (index : Fin (count + 1)) :
    contactAt prepared index.castSucc = (prepared.2.get index).1 := by
  apply congrArg (fun position => (prepared.2.get position).1)
  unfold cycleIndex
  change (if inside : index.val < count + 1 then ⟨index.val, inside⟩ else 0) = index
  rw [dite_eq_left index.isLt]

/-- Each ordinary finishing position reads the actual cyclic successor contact, including the closing wrap. -/
theorem contactAt_succ (prepared : trajectory.Prepared saved) (index : Fin (count + 1)) :
    contactAt prepared index.succ = (prepared.2.get (next index)).1 :=
  congrArg (fun position => (prepared.2.get position).1) (show cycleIndex index.succ = next index from rfl)

/-- The terminal position repeats the same actual first retained contact. -/
theorem contactAt_last (prepared : trajectory.Prepared saved) :
    contactAt prepared (Fin.last (count + 1)) = contactAt prepared 0 := by
  apply congrArg (fun position => (prepared.2.get position).1)
  unfold cycleIndex
  change (if inside : count + 1 < count + 1 then (⟨count + 1, inside⟩ : Fin (count + 1)) else 0) =
    (if inside : 0 < count + 1 then (⟨0, inside⟩ : Fin (count + 1)) else 0)
  rw [dite_eq_right (Nat.lt_irrefl (count + 1)), dite_eq_left (Nat.succ_pos count)]
  exact Fin.ext (Nat.zero_mod _)

/-- A whole edge reads the exact two original endpoint signs and its actual affine reciprocal point. -/
def edgeReading (prepared : trajectory.Prepared saved) (index : Fin (count + 1)) (time : UnitParameter) :
    Bool × Bool × GaussianLine :=
  let first := prepared.2.get index
  let last := prepared.2.get (next index)
  (!first.2.val, last.2.val, ⟨1, trajectory.source index time⟩)

/-- Realize one retained whole affine edge between the actual two signed junction slots. -/
def preparePiece (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (prepared : trajectory.Prepared saved) (index : Fin (count + 1)) :
    {piece : ChartPath.Piece saved (contactAt prepared index.castSucc) (contactAt prepared index.succ) //
      ∀ time : UnitParameter, ApexPath.signedReading time piece = edgeReading prepared index time} := by
  let program := prepared.1.get index
  let first := prepared.2.get index
  let last := prepared.2.get (next index)
  let entering := !first.2.val
  let leaving := last.2.val
  have atStart := contactAt_castSucc prepared index
  have atFinish := contactAt_succ prepared index
  have startFace : (Sphere.pairOccurrence (contactAt prepared index.castSucc).1 entering).1 =
      Sphere.infinityIndex (polygon.side index) :=
    (congrArg (fun contact : ChartPath.Contact => (Sphere.pairOccurrence contact.1 entering).1) atStart).trans
      (first.2.property.2.1.trans (congrArg Sphere.infinityIndex (trajectory.startLocation_read saved index program).1))
  have sideRead : (trajectory.finishLocation saved (next index) (prepared.1.get (previous (next index)))).1 =
      polygon.side index :=
    (trajectory.finishLocation_read saved (next index) _).1.trans (congrArg polygon.side (previous_next index))
  have finishFace : (Sphere.pairOccurrence (contactAt prepared index.succ).1 leaving).1 =
      Sphere.infinityIndex (polygon.side index) :=
    (congrArg (fun contact : ChartPath.Contact => (Sphere.pairOccurrence contact.1 leaving).1) atFinish).trans
      (last.2.property.1.trans (congrArg Sphere.infinityIndex sideRead))
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  have startClocks : program.1 zero =
      pairClocks (contactAt prepared index.castSucc).1 entering (contactAt prepared index.castSucc).2 := by
    rewrite [atStart]
    exact (trajectory.startLocation_read saved index program).2.symm.trans first.2.property.2.2.2.symm
  have finishRead : (trajectory.finishLocation saved (next index) (prepared.1.get (previous (next index)))).2.val =
      program.1 one :=
    (trajectory.finishLocation_read saved (next index) _).2.trans
      (congrArg (fun i => (prepared.1.get i).1 one) (previous_next index))
  have finishClocks : program.1 one =
      pairClocks (contactAt prepared index.succ).1 leaving (contactAt prepared index.succ).2 := by
    rewrite [atFinish]
    exact finishRead.symm.trans last.2.property.2.2.1.symm
  let piece := ApexPath.prepareFanPiece saved (polygon.side index) program (contactAt prepared index.castSucc)
    (contactAt prepared index.succ) entering leaving startFace finishFace startClocks finishClocks
  refine ⟨piece.val, fun time => ?_⟩
  rw [ApexPath.signedReading_eq]
  exact Prod.ext piece.property.1 (Prod.ext piece.property.2.1 (piece.property.2.2 time))

/-- The closed path retains exactly the original cyclic contact word and ordered physical edge readings. -/
abbrev Cycle (prepared : trajectory.Prepared saved) :=
  {path : ChartPath.NativePath saved (contactAt prepared 0)
      (List.ofFn fun index : Fin (count + 1) => contactAt prepared index.succ) //
    path.terminal = contactAt prepared 0 ∧ ∀ time : UnitParameter,
      path.readSteps (ApexPath.signedReading time) =
        List.ofFn (fun index : Fin (count + 1) => edgeReading prepared index time)}

/-- Build the actual native cycle directly from the checked original program and junction banks. -/
def nativeCycle (saved : LinearCharts curve degree) (trajectory : Trajectory polygon)
    (prepared : trajectory.Prepared saved) :
    Cycle prepared := by
  let steps := fun index => trajectory.preparePiece saved prepared index
  let path := Path.ofFn (Included := fun _ => True) (contactAt prepared) (fun index => (steps index).val) True.intro
  exact ⟨path, (Path.ofFn_terminal _ _ _).trans (contactAt_last prepared), fun time =>
    (Path.ofFn_readSteps _ _ _ (ApexPath.signedReading time)).trans
      (ofFn_congr fun index => (steps index).property time)⟩

/-- Fill the actual signed word of this same retained closed polygon. -/
def fillCycle (saved : LinearCharts curve degree) {prepared : trajectory.Prepared saved}
    (cycle : Cycle prepared) : WordRoute saved.face [] (ChartPath.word saved cycle.val) :=
  ChartPath.fillClosed saved cycle.val cycle.property.1

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Polygon.Trajectory

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Polygon

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {count : Nat} {saved : LinearCharts curve degree} {polygon : Polygon count}

/-- The closed native path of the original straight polygon follows that exact affine trajectory. -/
abbrev Cycle (prepared : polygon.Prepared saved) :=
  Trajectory.Cycle (trajectory := polygon.affineTrajectory) prepared

/-- Realize the original directed affine polygon via the same native cycle builder. -/
def nativeCycle (saved : LinearCharts curve degree) (polygon : Polygon count) (prepared : polygon.Prepared saved) :
    Cycle prepared :=
  polygon.affineTrajectory.nativeCycle saved prepared

/-- Prepare an actual raw cyclic polygon as its native closed chart path or report its failing original slot. -/
def prepareCycle (saved : LinearCharts curve degree) (polygon : Polygon count) :
    PSum ((prepared : polygon.Prepared saved) × Cycle prepared)
      ((index : Fin (count + 1)) × {_failure : Unit // ¬ polygon.Admitted saved index}) :=
  match polygon.prepare saved with
  | .inl retained => .inl ⟨retained, polygon.nativeCycle saved retained⟩
  | .inr failure => .inr failure

/-- Fill the actual signed word of this same retained closed affine polygon. -/
def fillCycle (saved : LinearCharts curve degree) {polygon : Polygon count} {prepared : polygon.Prepared saved}
    (cycle : Cycle prepared) : WordRoute saved.face [] (ChartPath.word saved cycle.val) :=
  Trajectory.fillCycle saved cycle

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Polygon
