module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.List.Minimum

/-!
# Fixed source-box clearance for the original packet rows

The original coordinate bank supplies one source box per original row.
One finite table uses those saved boxes and the retained overlap count;
its positive minimum is independent of every later spatial depth.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.List.Minimum.Maximality
  (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)

/-- The complete finite-box materializer is specialized before its original count is transported. -/
private def BoxBuilders (count : Nat) : Type 1 :=
  (Fin count → Box) → DependentVector (fun _ : Fin count => Box)

/-- A transported complete materializer retains every supplied original source box. -/
private theorem boxes_get_count {count originalCount : Nat} (same : count = originalCount)
    (reading : Fin originalCount → Box) (index : Fin originalCount) :
    ((Eq.ndrec (motive := BoxBuilders)
      (fun entries : Fin count → Box => DependentVector.ofFn entries) same) reading).get index = reading index := by
  cases same
  exact DependentVector.ofFn_get reading index

/-- The complete ordered-pair enumerator consumes its original scalar reading as a value. -/
private def PairWords (count : Nat) : Type :=
  (Fin count → Fin count → Fraction.Rational) → List Fraction.Rational

/-- Enumerate the original square finite table without computing its count inside an entry callback. -/
private def pairWord (count : Nat) : PairWords count :=
  fun reading => (List.ofFn fun first : Fin count => first).flatMap fun first =>
    List.ofFn fun last : Fin count => reading first last

/-- Transporting the complete pair enumerator preserves the same original bounded pair word. -/
private theorem pairWord_count {count originalCount : Nat} (same : count = originalCount)
    (reading : Fin originalCount → Fin originalCount → Fraction.Rational) :
    (Eq.ndrec (motive := PairWords) (pairWord count) same) reading =
      (List.ofFn fun first : Fin originalCount => first).flatMap fun first =>
        List.ofFn fun last : Fin originalCount => reading first last := by
  cases same
  rfl

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterPath.Separation

/-- A positive uniform squared-distance floor for distinct original sheets over the same source occurrence.

Both bounded labels retain their original cycle, occurrence, coordinate
bank and sheet. The lower bound concerns every point of those fixed boxes,
so it is independent of later sample stages and dyadic subdivisions.
-/
@[expose] def SheetClearance (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary) : Type :=
  {bound : Fraction.Rational // 0 < bound ∧
    ∀ (first last : Fin cycle.edges.length),
      (cycle.source first).position = (cycle.source last).position →
      (cycle.source first).sheet ≠ (cycle.source last).sheet →
      ∀ (firstPoint lastPoint : Canonical),
        (Occurrence.Coordinates.sourceBox (boundary.occurrence (cycle.source first).position)
          (coordinates.get (cycle.source first).position) (cycle.source first).sheet).Contains firstPoint →
        (Occurrence.Coordinates.sourceBox (boundary.occurrence (cycle.source last).position)
          (coordinates.get (cycle.source last).position) (cycle.source last).sheet).Contains lastPoint →
        bound ≤ Gaussian.Norm.Basic.normSq (firstPoint - lastPoint)}

/-- Compute one fixed sheet-clearance summary from the same original coordinate bank and overlap count.

Every original source box is read once into the existing dependent vector.
The original box-gap procedure and boundary-pair weight produce the ordered
pair word, whose single positive-minimum fold supplies the retained bound.
No sampling plan, path, inverse bank or coordinate program is constructed.
-/
def prepareSheets (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (coordinates : HoleBoundary.Coordinates boundary) : SheetClearance cycle coordinates := by
  let readBox (index : Fin cycle.edges.length) : Box :=
    let source := cycle.source index
    let occurrence := boundary.occurrence source.position
    let coordinate := coordinates.get source.position
    Occurrence.Coordinates.sourceBox occurrence coordinate source.sheet
  let build : BoxBuilders overlaps.count := fun reading => DependentVector.ofFn reading
  let boxes := (Eq.ndrec (motive := BoxBuilders) build overlaps.count_eq) readBox
  have boxRead (index : Fin cycle.edges.length) : boxes.get index = readBox index :=
    boxes_get_count overlaps.count_eq readBox index
  let reading (first last : Fin cycle.edges.length) : Fraction.Rational :=
    HoleBoundary.Separation.weight (Box.separationCertificate? (boxes.get first) (boxes.get last))
  let enumerate := Eq.ndrec (motive := PairWords) (pairWord overlaps.count) overlaps.count_eq
  let values := enumerate reading
  have valuesEq : values =
      (List.ofFn fun first : Fin cycle.edges.length => first).flatMap fun first =>
        List.ofFn fun last : Fin cycle.edges.length => reading first last :=
    pairWord_count overlaps.count_eq reading
  have valuesPositive : ∀ value ∈ values, 0 < value := by
    intro value member
    rewrite [valuesEq] at member
    obtain ⟨first, _included, member⟩ := List.Flatten.mem_flatMap.mp member
    obtain ⟨last, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact same ▸ HoleBoundary.Separation.weight_positive
      (Box.separationCertificate? (boxes.get first) (boxes.get last))
  let bound := positiveMinimum values
  refine ⟨bound, positiveMinimum_pos values valuesPositive, ?_⟩
  intro first last samePosition differentSheet firstPoint lastPoint firstInside lastInside
  have pairMember : reading first last ∈ values := by
    rewrite [valuesEq]
    exact List.Flatten.mem_flatMap.mpr ⟨first, List.OfFn.Basic.mem_ofFn.mpr ⟨first, rfl⟩,
      List.OfFn.Basic.mem_ofFn.mpr ⟨last, rfl⟩⟩
  have boundLe : bound ≤ reading first last := positiveMinimum_le_of_mem pairMember
  have lastBoxEq : readBox last =
      Occurrence.Coordinates.sourceBox (boundary.occurrence (cycle.source first).position)
        (coordinates.get (cycle.source first).position) (cycle.source last).sheet :=
    congrArg (fun position : Fin boundary.keys.length =>
      Occurrence.Coordinates.sourceBox (boundary.occurrence position) (coordinates.get position)
        (cycle.source last).sheet) samePosition.symm
  have originalSeparated : (readBox first).Separated (readBox last) := by
    rewrite [lastBoxEq]
    exact Occurrence.Coordinates.sourceBox_separated _ _ differentSheet
  have separated : (boxes.get first).Separated (boxes.get last) := by
    rewrite [boxRead first, boxRead last]
    exact originalSeparated
  have firstBoxInside : (boxes.get first).Contains firstPoint := by
    rewrite [boxRead first]
    exact firstInside
  have lastBoxInside : (boxes.get last).Contains lastPoint := by
    rewrite [boxRead last]
    exact lastInside
  cases found : Box.separationCertificate? (boxes.get first) (boxes.get last) with
  | none => exact False.elim (Box.separationCertificate?_ne_none separated found)
  | some certificate =>
      change bound ≤ HoleBoundary.Separation.weight
        (Box.separationCertificate? (boxes.get first) (boxes.get last)) at boundLe
      rewrite [found] at boundLe
      exact boundLe.trans (certificate.lower firstBoxInside lastBoxInside)

namespace SheetClearance

/-- Distinct retained sheets give the fixed lower bound throughout both original joined segments. -/
theorem joined_distance_lower (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (clearance : SheetClearance cycle coordinates) (overlaps : BranchOverlaps cycle start capSquare)
    (coordinatesEq : coordinates = overlaps.coordinates)
    (path : ParameterPath overlaps requested) (polygon : path.Polygon)
    {first last : ParameterPath.Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (samePosition : (cycle.source first.1.1).position = (cycle.source last.1.1).position)
    (differentSheet : (cycle.source first.1.1).sheet ≠ (cycle.source last.1.1).sheet)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearance.val ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime -
        Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) := by
  have firstBox := path.first.sheetBox_eq first.1.1
  have lastBox := path.first.sheetBox_eq last.1.1
  rewrite [← coordinatesEq] at firstBox lastBox
  exact clearance.property.2 first.1.1 last.1.1 samePosition differentSheet _ _
    (firstBox ▸ polygon.joinedReadings_inside_sheetBox firstMember firstUnit)
    (lastBox ▸ polygon.joinedReadings_inside_sheetBox lastMember lastUnit)

/-- A nonmatching incoming sheet stays uniformly apart from the actual predecessor's first outgoing segment.

The same paid direction preparation keeps the complete outgoing segment
inside its original predecessor's source box. Original occurrence and
sheet labels then consume the retained fixed clearance without another
box-gap search or endpoint preparation.
-/
theorem joined_predecessor_distance_lower (cycle : lifted.Cycle base)
    (coordinates : HoleBoundary.Coordinates boundary) (clearance : SheetClearance cycle coordinates)
    (overlaps : BranchOverlaps cycle start capSquare) (coordinatesEq : coordinates = overlaps.coordinates)
    {sampling : ParameterSampling overlaps requested} (prepared : sampling.DirectionPreparation)
    (path : ParameterPath overlaps requested) (pathEq : path = prepared.refineSeams.path) (polygon : path.Polygon)
    {first last : ParameterPath.Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {position : Fin path.chords.length} (positionEq : last.1.2 = some position) (initial : position.val = 0)
    (predecessor : Fin cycle.edges.length) (rowEq : last.1.1 = overlaps.next predecessor)
    (samePosition : (cycle.source first.1.1).position = (cycle.source predecessor).position)
    (different : first.1.1 ≠ predecessor)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearance.val ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime -
        Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) := by
  have differentSheet : (cycle.source first.1.1).sheet ≠ (cycle.source predecessor).sheet := by
    intro sameSheet
    exact different (cycle.source_index_eq samePosition sameSheet)
  have firstBox := path.first.sheetBox_eq first.1.1
  have lastBox := path.last.sheetBox_eq predecessor
  rewrite [← coordinatesEq] at firstBox lastBox
  exact clearance.property.2 first.1.1 predecessor samePosition differentSheet _ _
    (firstBox ▸ polygon.joinedReadings_inside_sheetBox firstMember firstUnit)
    (lastBox ▸ polygon.joinedReadings_first_inside_predecessor prepared path pathEq
      lastMember positionEq initial predecessor rowEq lastUnit)

end SheetClearance

end ParameterPath.Separation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
