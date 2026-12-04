module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Target
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Contact
public import Purelib.Topology.Surface.Triangulation.Link
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin

/-! # Original incidence of geometric contacts between common children assigned to one right face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.FaceChildren

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

namespace Contact

variable {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
  {positions : Fin vertices → Vector3 Rational} {stage : AffineCut.Stage owner positions}
  {left right : CoordinateTriangle} {line : Canonical × Canonical}
  {first last : Fin stage.faceCount} {query : Point Rational}

/-- A geometric contact agrees with the original common-stage incidence of its actual child occurrences. -/
@[expose] public def Matches (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount) :
    BoundaryContact left right line → Prop
  | .empty .. | .spans _ _ (.disjoint _) => True
  | .spans _ _ (.corner _ _ a b _ _ _ _) =>
    (Corner.mk first a : Corner stage.owner).vertex = (Corner.mk last b : Corner stage.owner).vertex
  | .spans a b (.side ..) =>
    stage.incidence.mate ⟨first, a.start⟩ = some ⟨last, b.start⟩
  | _ => False

set_option genInjectivity false in
/-- The exact obstruction encountered while matching a projected boundary contact to common-stage incidence. -/
public inductive Obstruction where
  /-- All three original corners of one image are on the separating line. -/
  | degenerate
  /-- The single shared point is away from an endpoint of at least one span. -/
  | junction
  /-- A positive-length overlap is missing a full opposite directed side pair. -/
  | overlap
  /-- The matching projected corners have different original vertex labels. -/
  | vertex
  /-- The full reversed sides belong to different original face-edge occurrences than the checked mates. -/
  | mate

/-- Each obstruction refers to the actual geometric report and the exact original stage indices. -/
@[expose] public def Obstruction.Evidence (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount) :
    Obstruction → BoundaryContact left right line → Prop
  | .degenerate, .degenerate .. => True
  | .junction, .spans _ _ (.junction ..) => True
  | .overlap, .spans _ _ (.unpaired ..) => True
  | .vertex, .spans _ _ (.corner _ _ a b _ _ _ _) =>
    (Corner.mk first a : Corner stage.owner).vertex ≠ (Corner.mk last b : Corner stage.owner).vertex
  | .mate, .spans a b (.side ..) =>
    stage.incidence.mate ⟨first, a.start⟩ ≠ some ⟨last, b.start⟩
  | _, _ => False

set_option genInjectivity false in
/-- A retained geometric result either matches the actual stage or carries its exact obstruction. -/
public inductive Decision (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount)
    (actual : BoundaryContact left right line) where
  /-- Both retained face occurrences have the required original simplex incidence. -/
  | accepted (agreement : Matches stage first last actual)
  /-- The proposed geometric contact failed with the displayed original evidence. -/
  | rejected (issue : Obstruction) (proved : issue.Evidence stage first last actual)

set_option genInjectivity false in
/-- The actual geometric contact and its result against the original common-stage incidence. -/
public structure Inspection (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount)
    (left right : CoordinateTriangle) (line : Canonical × Canonical) where
  /-- The exact retained separator computation, including its complete original interval on failure. -/
  actual : BoundaryContact left right line
  /-- Agreement with the original stage or a typed obstruction for this same result. -/
  decision : Decision stage first last actual

/-- Use the real stage labels and mates to check the retained exact geometric result. -/
private def decideContact (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount) :
    (actual : BoundaryContact left right line) → Decision stage first last actual
  | .empty .. | .spans _ _ (.disjoint _) => .accepted True.intro
  | .degenerate .. => .rejected .degenerate True.intro
  | .spans _ _ (.junction ..) => .rejected .junction True.intro
  | .spans _ _ (.unpaired ..) => .rejected .overlap True.intro
  | .spans _ _ (.corner _ _ a b _ _ _ _) =>
    if same : (Corner.mk first a : Corner stage.owner).vertex = (Corner.mk last b : Corner stage.owner).vertex then
      .accepted same
    else .rejected .vertex same
  | .spans a b (.side ..) =>
    if same : stage.incidence.mate ⟨first, a.start⟩ = some ⟨last, b.start⟩ then .accepted same
    else .rejected .mate same

set_option genInjectivity false in
/-- A common closed projected point is on an original shared vertex or an original paired side.

The two cyclic positions or directed endpoints belong to the exact
common-stage occurrences. The side case retains the original closed
coordinate interval and supporting line of the point.
-/
public inductive SharedSimplex (stage : AffineCut.Stage owner positions) (first last : Fin stage.faceCount)
    (left right : CoordinateTriangle) (line : Canonical × Canonical) (query : Point Rational) : Prop where
  /-- Both named original corners use the same original vertex and read exactly this point. -/
  | vertex (a b : Fin 3)
      (same : (Corner.mk first a : Corner stage.owner).vertex = (Corner.mk last b : Corner stage.owner).vertex)
      (firstPoint : query = point (coordinateCorner left a)) (lastPoint : query = point (coordinateCorner right b))
  /-- Both named original sides are checked mates, with the common point on their entire projected side. -/
  | side (a : LineSpan left line) (b : LineSpan right line) (reversed : LineSpan.ReverseSides a b)
      (mate : stage.incidence.mate ⟨first, a.start⟩ = some ⟨last, b.start⟩)
      (onLine : edgeSide line query = 0) (inside : a.range.Contains (lineCoordinate line query))

/-- Every common closed query of an accepted pair has the corresponding original common-stage incidence. -/
public theorem sharedSimplex (separates : SeparatingEdge left right line)
    (actual : BoundaryContact left right line) (accepted : Matches stage first last actual)
    (a : ContactRow left query) (b : ContactRow right query) :
    SharedSimplex stage first last left right line query := by
  cases actual with
  | empty onFirst off => exact (separates.noContact_of_empty onFirst off a b).elim
  | degenerate _ _ => exact False.elim accepted
  | spans leftSpan rightSpan contact =>
    cases contact with
    | disjoint noOverlap => exact (separates.noContact_of_disjoint leftSpan rightSpan noOverlap a b).elim
    | corner common singleton firstSlot lastSlot firstEnd lastEnd firstRead same =>
      have firstPoint := leftSpan.singleton_point_eq rightSpan separates common singleton
        firstSlot firstEnd firstRead a b
      exact .vertex firstSlot lastSlot accepted firstPoint (firstPoint.trans (congrArg point same))
    | side common strict reversed =>
      have both := leftSpan.sharedProjection rightSpan separates a b
      exact .side leftSpan rightSpan reversed accepted (separates.closed_contact a b).1 both.1
    | junction _ _ _ _ => exact False.elim accepted
    | unpaired _ _ _ => exact False.elim accepted

end Contact

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {face : Fin next.flat.faceCount}

/-- The ordered projected triangles read the same actual child coordinates used by the original target cover. -/
public abbrev projected (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (child : Fin selection.val.length) : CoordinateTriangle := TargetFaceRows.triangle (selection.rows ready child)

/-- Read the original accepted coverage's separator from its retained pair at those exact child indices. -/
public def separator (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready))
    (first last : Fin selection.val.length) (distinct : first ≠ last) :
    {index : Fin (separatingCandidates (selection.projected ready first) (selection.projected ready last)).length //
      SeparatingEdge (selection.projected ready first) (selection.projected ready last)
        ((separatingCandidates (selection.projected ready first) (selection.projected ready last)).get index)} :=
  ((covered.coverage.pairs.get first).get last).lineIndex (covered.coverage.separated first last) distinct

/-- The contact observation is indexed by the selected original child and separator occurrences. -/
public abbrev ContactAt (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready))
    (first last : Fin selection.val.length) (distinct : first ≠ last) :=
  Contact.Inspection stage (selection.val.get first) (selection.val.get last)
    (selection.projected ready first) (selection.projected ready last)
    ((separatingCandidates (selection.projected ready first) (selection.projected ready last)).get
      (selection.separator ready covered first last distinct).val)

/-- Inspect a pair of actual children of one target face, retaining original stage indices on both outcomes. -/
public def inspectContact (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready))
    (first last : Fin selection.val.length) (distinct : first ≠ last) :
    selection.ContactAt ready covered first last distinct :=
  let line := selection.separator ready covered first last distinct
  let actual := line.property.inspectBoundary
  ⟨actual, Contact.decideContact stage (selection.val.get first) (selection.val.get last) actual⟩

set_option genInjectivity false in
/-- An ordered pair is the same child occurrence twice or has an actual original contact check. -/
public inductive PairContact (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready)) (first last : Fin selection.val.length) where
  /-- Both requested indices identify the same retained child occurrence. -/
  | same (equal : first = last)
  /-- The exact original distinct-pair outcome, including any unchanged geometry or incidence obstruction. -/
  | distinct (different : first ≠ last) (inspection : selection.ContactAt ready covered first last different)

variable {selection : bank.FaceChildren face} {ready : ∀ child, bank.Located child}
  {covered : TargetFaceRows.OrientedCoverage (selection.rows ready)}

namespace PairContact

/-- A repeated child is admitted, and a distinct pair must pass its same cached contact decision. -/
@[expose] public def Accepted {first last : Fin selection.val.length} :
    PairContact selection ready covered first last → Prop
  | .same _ => True
  | .distinct _ report =>
    match report.decision with
    | .accepted _ => True
    | .rejected _ _ => False

/-- Decide acceptance by inspecting the original retained outcome tag. -/
public instance {first last : Fin selection.val.length} (result : PairContact selection ready covered first last) :
    Decidable result.Accepted := by
  cases result with
  | same _ => exact isTrue True.intro
  | distinct _ report =>
    cases report with
    | mk actual decision =>
      cases decision
      · exact isTrue True.intro
      · exact isFalse id

end PairContact

/-- Store the checked report for each original ordered child pair in the retained finite table. -/
public abbrev ContactBank (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready)) :=
  DependentVector fun pair : Fin (selection.val.length * selection.val.length) =>
    PairContact selection ready covered (divNat pair) (modNat pair)

/-- Inspect all retained ordered pairs against the actual common stage and store each original outcome once. -/
public def inspectContacts (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (covered : TargetFaceRows.OrientedCoverage (selection.rows ready)) : selection.ContactBank ready covered :=
  DependentVector.ofFn fun pair =>
    if equal : divNat pair = modNat pair then .same equal
    else .distinct equal (selection.inspectContact ready covered (divNat pair) (modNat pair) equal)

/-- Check all cached original reports, retaining the first actual failed ordered pair when there is one. -/
public def ContactBank.verify (reports : selection.ContactBank ready covered) :
    Check (fun pair => (reports.get pair).Accepted) :=
  Check.check (fun pair => (reports.get pair).Accepted)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.FaceChildren
