module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring

/-! # Slide the junction of two original charts along their retained contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Interval.ConvexCombination
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

/-- The moving junction follows the original signed clock toward its first endpoint. -/
public def slideClock (initial amount : Rational) (initialUnit : 0 ≤ initial ∧ initial ≤ 1)
    (unit : 0 ≤ amount ∧ amount ≤ 1) : {time : Rational // 0 ≤ time ∧ time ≤ 1} :=
  ⟨initial + amount * (0 - initial), coordinate_between initialUnit (by decide) unit⟩

/-- Before the slide the junction has its originally supplied clock. -/
public theorem slideClock_zero (initial : Rational) (initialUnit : 0 ≤ initial ∧ initial ≤ 1) :
    (slideClock initial 0 initialUnit (by decide)).val = initial := by
  change initial + 0 * (0 - initial) = initial
  ring1

/-- After the slide the junction is at the original signed first endpoint. -/
public theorem slideClock_one (initial : Rational) (initialUnit : 0 ≤ initial ∧ initial ≤ 1) :
    (slideClock initial 1 initialUnit (by decide)).val = 0 := by
  change initial + 1 * (0 - initial) = 0
  ring1

/-- The two successive restrictions of the actual signed clock at a retained junction.

The first reads the interval from zero to the junction. The second
reads from the same junction to one. Both use the first chart's
signed clock, before reflection to the second chart.
-/
public def slidePieceClock (junction : Rational) (junctionUnit : 0 ≤ junction ∧ junction ≤ 1)
    (last : Bool) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    {clock : Rational // 0 ≤ clock ∧ clock ≤ 1} :=
  if last then ⟨junction + time * (1 - junction), coordinate_between junctionUnit (by decide) unit⟩
  else ⟨0 + time * (junction - 0), coordinate_between (by decide) junctionUnit unit⟩

/-- The first chart's terminal subclock is the actual moving junction. -/
public theorem slidePieceClock_first_finish (junction : Rational) (junctionUnit : 0 ≤ junction ∧ junction ≤ 1) :
    (slidePieceClock junction junctionUnit false 1 (by decide)).val = junction := by
  change 0 + 1 * (junction - 0) = junction
  ring1

/-- The second chart's initial subclock is the same junction before reversal. -/
public theorem slidePieceClock_last_start (junction : Rational) (junctionUnit : 0 ≤ junction ∧ junction ≤ 1) :
    (slidePieceClock junction junctionUnit true 0 (by decide)).val = junction := by
  change junction + 0 * (1 - junction) = junction
  ring1

/-- The signed restrictions retain every original edge time, including a collapsed first or last piece.

The returned local time is computed in the exact selected interval. At
their common junction the choice uses the first restriction.
-/
public def locateSlidePiece (junction : Rational) (junctionUnit : 0 ≤ junction ∧ junction ≤ 1)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    {piece : Bool × {value : Rational // 0 ≤ value ∧ value ≤ 1} //
      (slidePieceClock junction junctionUnit piece.1 piece.2.val piece.2.property).val = time} := by
  by_cases first : time ≤ junction
  · have inside := (between_endpoints_iff 0 junction time).mpr (.inl ⟨unit.1, first⟩)
    let parameter := segmentParameter 0 junction time
    exact ⟨(false, ⟨parameter, segmentParameter_bounds 0 junction time inside⟩),
      segmentParameter_interpolates 0 junction time inside⟩
  · have after := (Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct first).le
    have inside := (between_endpoints_iff junction 1 time).mpr (.inl ⟨after, unit.2⟩)
    let parameter := segmentParameter junction 1 time
    exact ⟨(true, ⟨parameter, segmentParameter_bounds junction 1 time inside⟩),
      segmentParameter_interpolates junction 1 time inside⟩

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
  {retained : Coordinates sewing leafCoordinates} {index : Fin sewing.candidates.length}

/-- Prepare the actual shared moving endpoint of the two chart pieces.

The canonical first and second native faces use the original incoming
and transported sheets and opposite signed clocks. The one retained
query pair supplies the geometric transition at the moving junction.
-/
public def prepareSlideJunction (contact : ContactAt sewing leafCoordinates retained index)
    (sheet : Fin degree.value) (initial amount : Rational) (initialUnit : 0 ≤ initial ∧ initial ≤ 1)
    (unit : 0 ≤ amount ∧ amount ≤ 1) :
    let junction := slideClock initial amount initialUnit unit
    contact.QueryPair sheet junction.val junction.property :=
  let junction := slideClock initial amount initialUnit unit
  preparePoint cells refined exteriors sewing leafCoordinates retained index contact sheet
    junction.val junction.property

/-- Each signed subclock reads its literal affine piece of the retained contact.

The window endpoints remain on the same signed whole-side trace.
The two restrictions therefore have the same joined point and cover
the original directed segment in its original order.
-/
public theorem slidePiece_point (contact : ContactAt sewing leafCoordinates retained index)
    (sheet : Fin degree.value) (junction : Rational) (junctionUnit : 0 ≤ junction ∧ junction ≤ 1)
    (last : Bool) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (actual : contact.QueryPair sheet (slidePieceClock junction junctionUnit last time unit).val
      (slidePieceClock junction junctionUnit last time unit).property) :
    let point := Affine.line contact.origin contact.direction
    let first := if last then point junction else point 0
    let finish := if last then point 1 else point junction
    actual.firstQuery.input.sample 0 = Affine.line first (finish - first) time := by
  let read := contact.point_read sheet actual
  cases last
  · exact read.trans (Affine.line_interpolate contact.origin contact.direction 0 junction time).symm
  · exact read.trans (Affine.line_interpolate contact.origin contact.direction junction 1 time).symm

open Vertices.Meshes (Incidence)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

/-- Both original chart readings follow the signed occurrences of the same retained contact.

The first occurrence uses the incoming sheet and the second uses the
actual transported sheet. Their ambient edge projections read the whole
physical junction at complementary native clocks.
-/
public theorem slideSourcePoint (contact : ContactAt sewing leafCoordinates retained index)
    (assembly : Incidence meshes) (sheet : Fin degree.value)
    {time : Rational} {unit : 0 ≤ time ∧ time ≤ 1} (actual : contact.QueryPair sheet time unit) :
    let source := contact.sourceContact assembly sheet
    let first := source.left.project assembly.triangulation.faces
    let last := source.right.project assembly.triangulation.faces
    actual.firstQuery.input.sample 0 = Affine.line (vertices.coordinate first.start)
      (vertices.coordinate first.finish - vertices.coordinate first.start) time ∧
    actual.lastQuery.input.sample 0 = Affine.line (vertices.coordinate last.start)
      (vertices.coordinate last.finish - vertices.coordinate last.start) (1 - time) := by
  let source := contact.sourceContact assembly sheet
  let first := source.left.project assembly.triangulation.faces
  let read (edge : OrientedEdge vertices.count) (clock : Rational) :=
    Affine.line (vertices.coordinate edge.start) (vertices.coordinate edge.finish - vertices.coordinate edge.start)
      clock
  have key := contact.firstSource_key assembly sheet
  have lineRead : read first time = Affine.line contact.origin contact.direction time :=
    congrArg (fun pair => Affine.line pair.1 (pair.2 - pair.1) time) key
  have firstRead : actual.firstQuery.input.sample 0 = read first time :=
    (contact.point_read sheet actual).trans lineRead.symm
  have reverseRead := (congrArg (fun edge => read edge (1 - time)) source.opposite).trans
    (Affine.Segment.line_reverse (vertices.coordinate first.start) (vertices.coordinate first.finish) time)
  exact ⟨firstRead, actual.input_point_eq.symm.trans (firstRead.trans reverseRead.symm)⟩

/-- The two actual endpoint pairs cancel the common affine displacement in opposite chart orientations.

Each endpoint keeps both independent native queries. Their stored input
comparisons identify the two displayed affine points, giving exact
cancellation for the physically reversed contact increment.
-/
public theorem slideDisplacement_cancel (contact : ContactAt sewing leafCoordinates retained index)
    (sheet : Fin degree.value) {first last : Rational}
    {firstUnit : 0 ≤ first ∧ first ≤ 1} {lastUnit : 0 ≤ last ∧ last ≤ 1}
    (before : contact.QueryPair sheet first firstUnit) (after : contact.QueryPair sheet last lastUnit) :
    (after.firstQuery.input.sample 0 - before.firstQuery.input.sample 0) +
      (before.lastQuery.input.sample 0 - after.lastQuery.input.sample 0) = 0 := by
  have start := before.input_point_eq
  have finish := after.input_point_eq
  exact (congrArg (fun second => (after.firstQuery.input.sample 0 - before.firstQuery.input.sample 0) + second)
    (congrArg₂ (· - ·) start.symm finish.symm)).trans (by ring1)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
