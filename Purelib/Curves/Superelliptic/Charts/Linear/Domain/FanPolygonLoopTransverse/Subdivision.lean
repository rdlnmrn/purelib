module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoop.Transverse
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.Subdivision
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# The original cyclic path through two-cell reciprocal edges

The first and second children of each straight edge keep their original
global time restrictions. Across an original vertex the second child
of the preceding edge joins the first child of the next edge in their
same original fan face. Each true interior cut retains the same signed
contact between two such joined paths.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Subdivision

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockProgram)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical} {prepared : Prepared saved first last}

/-- The retained first child uses the original side of its actual first interval. -/
abbrev leftSide (split : Subdivision saved prepared) : Fin 4 := side first last split.cells.left.val

/-- The retained second child uses the original side of its actual second interval. -/
abbrev rightSide (split : Subdivision saved prepared) : Fin 4 := side first last split.cells.right.val

/-- The first child reads the original affine source at its supplied restaged time. -/
def leftSource (split : Subdivision saved prepared) (time : UnitParameter) : Canonical :=
  Affine.line first (last - first) (split.cells.left.sourceTime time).val

/-- The second child reads the original affine source at its supplied restaged time. -/
def rightSource (split : Subdivision saved prepared) (time : UnitParameter) : Canonical :=
  Affine.line first (last - first) (split.cells.right.sourceTime time).val

/-- The first child retains the supplied original segment's first endpoint. -/
theorem leftSource_zero (split : Subdivision saved prepared) :
    split.leftSource ⟨0, by decide, by decide⟩ = first :=
  (split.cells.left.points_eq _).symm.trans ((Affine.line_zero _ _).trans split.cells.firstPoint)

/-- The first child's ending point is the actual original cut point. -/
theorem leftSource_one (split : Subdivision saved prepared) :
    split.leftSource ⟨1, by decide, by decide⟩ = split.cells.left.lastPoint :=
  (split.cells.left.points_eq _).symm.trans (Affine.line_one _ _)

/-- The second child's starting point is the same actual original cut point. -/
theorem rightSource_zero (split : Subdivision saved prepared) :
    split.rightSource ⟨0, by decide, by decide⟩ = split.cells.left.lastPoint :=
  (congrArg (fun time : UnitParameter => Affine.line first (last - first) time.val)
    split.cells.common_time.symm).trans split.leftSource_one

/-- The second child retains the supplied original segment's last endpoint. -/
theorem rightSource_one (split : Subdivision saved prepared) :
    split.rightSource ⟨1, by decide, by decide⟩ = last :=
  (split.cells.right.points_eq _).symm.trans ((Affine.line_one _ _).trans split.cells.lastPoint)

/-- Adopt the same first child clocks with their readback in the original whole-segment time. -/
def leftProgram (split : Subdivision saved prepared) : ClockProgram saved split.leftSide split.leftSource :=
  ⟨split.left.1, ⟨split.left.2.val, fun time => (split.left.2.property time).trans (split.cells.left.points_eq time)⟩⟩

/-- Adopt the same second child clocks with their readback in the original whole-segment time. -/
def rightProgram (split : Subdivision saved prepared) : ClockProgram saved split.rightSide split.rightSource :=
  ⟨split.right.1, ⟨split.right.2.val, fun time => (split.right.2.property time).trans
    (split.cells.right.points_eq time)⟩⟩

/-- Both adopted child programs retain their same actual native clock rows. -/
theorem programs_clocks (split : Subdivision saved prepared) :
    split.leftProgram.1 = split.left.1 ∧ split.rightProgram.1 = split.right.1 :=
  ⟨rfl, rfl⟩

/-- The actual cut contact has the original child's outgoing and incoming side signs. -/
theorem contact_sides (split : Subdivision saved prepared) :
    (Sphere.pairOccurrence split.contact.1.1 split.contact.2.val).1 = Sphere.infinityIndex split.leftSide ∧
      (Sphere.pairOccurrence split.contact.1.1 (!split.contact.2.val)).1 = Sphere.infinityIndex split.rightSide :=
  ⟨split.contact.2.property.1.trans (congrArg Sphere.infinityIndex
      (split.cells.left.endpoint_sides saved split.left).2),
    split.contact.2.property.2.1.trans (congrArg Sphere.infinityIndex
      (Cell.nextLocation_read saved split.cells.left split.cells.right split.cells.shared split.right).1)⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Subdivision

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Polygon (next previous next_previous previous_next)
open ReciprocalSector (ClockProgram)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {count : Nat} {vertices : Fin (count + 1) → Canonical}

/-- The bank retains one actual two-child subdivision at every original oriented cyclic edge. -/
abbrev SubdivisionBank (saved : LinearCharts curve degree) (vertices : Fin (count + 1) → Canonical) :=
  DependentVector fun index =>
    (prepared : FanSegment.Prepared saved (vertices index) (vertices (next index))) ×
      FanSegment.Prepared.Subdivision saved prepared

namespace SubdivisionBank

/-- The output vertex at each index is the actual cut on its original preceding straight edge. -/
@[expose] def polygon (bank : SubdivisionBank saved vertices) : Polygon count :=
  ⟨fun index => (bank.get (previous index)).2.cells.left.lastPoint, fun index => (bank.get index).2.leftSide⟩

/-- The corresponding joined physical trajectory keeps both original directed restrictions at each original vertex. -/
@[expose] def trajectory (bank : SubdivisionBank saved vertices) : bank.polygon.Trajectory := by
  let source := fun index => ClockProgram.joinedSource (vertices index)
    (bank.get (previous index)).2.rightSource (bank.get index).2.leftSource
  refine ⟨source, fun index => ?_, fun index => ?_⟩
  · exact (ClockProgram.joinedSource_zero _ _ _).trans (bank.get (previous index)).2.rightSource_zero
  · exact (ClockProgram.joinedSource_one _ _ _).trans ((bank.get index).2.leftSource_one.trans
      (congrArg (fun slot => (bank.get slot).2.cells.left.lastPoint) (previous_next index)).symm)

/-- Both actual child paths lie in the same original fan sector at each original intervening vertex. -/
abbrev Compatible (bank : SubdivisionBank saved vertices) : Prop :=
  ∀ index, (bank.get (previous index)).2.rightSide = (bank.get index).2.leftSide

/-- A joined program keeps the exact two cut-end clocks of its actual original child paths. -/
abbrev Run (bank : SubdivisionBank saved vertices) (index : Fin (count + 1)) :=
  {program : bank.trajectory.Edge saved index //
    program.1 ⟨0, by decide, by decide⟩ = (bank.get (previous index)).2.right.1 ⟨0, by decide, by decide⟩ ∧
      program.1 ⟨1, by decide, by decide⟩ = (bank.get index).2.left.1 ⟨1, by decide, by decide⟩}

/-- Moving only the same fan side index preserves the two actual native clocks. -/
private theorem side_cast_clocks {first last : Fin 4} {source : UnitParameter → Canonical}
    (equal : first = last) (program : ClockProgram saved first source) :
    ((congrArg (fun side => ClockProgram saved side source) equal).mp program).1 = program.1 := by
  cases equal
  rfl

/-- Join the actual preceding and following original children in the same fan face. -/
def prepareRun (saved : LinearCharts curve degree) (bank : SubdivisionBank saved vertices)
    (index : Fin (count + 1)) (compatible : bank.Compatible) : bank.Run index := by
  let first := (bank.get (previous index)).2
  let last := (bank.get index).2
  let right := first.rightProgram
  let left := last.leftProgram
  let matching := compatible index
  let matchRight := (congrArg (fun side => ClockProgram saved side first.rightSource) matching).mp right
  have firstEnd : first.rightSource ⟨1, by decide, by decide⟩ = vertices index :=
    first.rightSource_one.trans (congrArg vertices (next_previous index))
  let joined := ClockProgram.join saved last.leftSide (vertices index) matchRight left firstEnd last.leftSource_zero
  have reads : matchRight.1 = first.right.1 :=
    (side_cast_clocks matching right).trans first.programs_clocks.2
  exact ⟨joined.val, joined.property.1.trans (congrFun reads _),
    joined.property.2.trans (congrFun last.programs_clocks.1 _)⟩

/-- Transport the original cut contact to the same actual endpoint clocks of the joined programs. -/
def retainContact (saved : LinearCharts curve degree) (bank : SubdivisionBank saved vertices)
    (compatible : bank.Compatible) (runs : DependentVector bank.Run)
    (edges : DependentVector (bank.trajectory.Edge saved))
    (read : ∀ index, edges.get index = (runs.get index).val) (index : Fin (count + 1)) :
    bank.trajectory.Junction saved edges index := by
  let old := (bank.get (previous index)).2
  let incoming := bank.trajectory.finishLocation saved index (edges.get (previous index))
  let outgoing := bank.trajectory.startLocation saved index (edges.get index)
  have beforeFace : incoming.1 = old.leftSide :=
    (bank.trajectory.finishLocation_read saved index _).1
  have afterFace : outgoing.1 = old.rightSide :=
    ((bank.trajectory.startLocation_read saved index _).1).trans (compatible index).symm
  have beforeClocks : incoming.2.val = old.left.1 ⟨1, by decide, by decide⟩ :=
    ((bank.trajectory.finishLocation_read saved index _).2).trans
      ((congrArg (fun program => program.1 ⟨1, by decide, by decide⟩) (read (previous index))).trans
        (runs.get (previous index)).property.2)
  have afterClocks : outgoing.2.val = old.right.1 ⟨0, by decide, by decide⟩ :=
    ((bank.trajectory.startLocation_read saved index _).2).trans
      ((congrArg (fun program => program.1 ⟨0, by decide, by decide⟩) (read index)).trans
        (runs.get index).property.1)
  exact ⟨old.contact.1, ⟨old.contact.2.val,
    old.contact_sides.1.trans (congrArg Sphere.infinityIndex beforeFace.symm),
    old.contact_sides.2.trans (congrArg Sphere.infinityIndex afterFace.symm),
    old.contact_clocks.1.trans beforeClocks.symm, old.contact_clocks.2.trans afterClocks.symm⟩⟩

/-- Retain one joined program per chart run and the exact original cut contact values and signs in cyclic order. -/
def prepare (saved : LinearCharts curve degree) (bank : SubdivisionBank saved vertices)
    (compatible : bank.Compatible) :
    {prepared : bank.trajectory.Prepared saved // ∀ index,
      ((prepared.2.get index).1, (prepared.2.get index).2.val) =
        ((bank.get (previous index)).2.contact.1, (bank.get (previous index)).2.contact.2.val)} := by
  let runs := DependentVector.ofFn (fun index => bank.prepareRun saved index compatible)
  let actual := fun (index : Fin (count + 1)) (run : bank.Run index) (_ : run = runs.get index) => run.val
  let edges := runs.map actual
  have read (index : Fin (count + 1)) : edges.get index = (runs.get index).val :=
    DependentVector.map_get runs actual index
  let contact := bank.retainContact saved compatible runs edges read
  let joints := DependentVector.ofFn contact
  refine ⟨⟨edges, joints⟩, fun index => ?_⟩
  have entry := DependentVector.ofFn_get contact index
  exact congrArg (fun junction => (junction.1, junction.2.val)) entry

/-- Build the actual closed native path from the joined original programs and the same exact cyclic cut contacts. -/
def nativeCycle (saved : LinearCharts curve degree) (bank : SubdivisionBank saved vertices)
    (compatible : bank.Compatible) :
    (prepared : bank.trajectory.Prepared saved) × bank.trajectory.Cycle prepared :=
  let prepared := (bank.prepare saved compatible).val
  ⟨prepared, bank.trajectory.nativeCycle saved prepared⟩

end SubdivisionBank

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse
