module

public import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Positive
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Search
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk

/-! Every original ordinary-cell exterior is retained once. Bounded
occurrences cache their same actual signed moves, and exact geometric
pairing materializes each ordered shared seam and its endpoint comparisons.
The whole construction requests no caller-supplied seam certificates. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Geometry
open Purelib.Geometry.Rectangle.Partition
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

/-- The original closed indexed exterior of every same uniformly refined ordinary-cell move bank.

Each materialized row retains its original bounded face occurrence, selected
move spine, complete sheet paths and exact boundary incidence. The same
refinement and its cached move banks remain the parents of the whole family.
-/
@[expose] def Exteriors (refined : Refinement cells chosenDepth) : Type 2 :=
  DependentVector fun index => EdgeBank.Exterior (refined.moves index)

namespace Exteriors

variable {refined : Refinement cells chosenDepth}

/-- Construct each original cell's closed exterior once, retaining the supplied ambient through all budget adapters.

The complete exterior procedure is transported across the original ambient
identity. Its two depth maxima retain the same numerical preparation data
and cached mesh; no coefficient box or new root preparation is computed.
-/
def ofRefinement (refined : Refinement cells chosenDepth) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient) : Exteriors refined :=
  let atAmbient := fun (cell : ClearGrid.Cell curve.polynomial ambient)
    (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
    (budget : Region.Budget cell clearance degree) (firstFloor commonFloor : Nat)
    (mesh : Region.Budget.Mesh (budget.withDepthFloor firstFloor |>.withDepthFloor commonFloor))
    (moves : EdgeBank mesh) => EdgeBank.Exterior.ofBank moves
  let prepare := Eq.ndrec
    (motive := fun ambient => ∀ (cell : ClearGrid.Cell curve.polynomial ambient)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
      (budget : Region.Budget cell clearance degree) (firstFloor commonFloor : Nat)
      (mesh : Region.Budget.Mesh (budget.withDepthFloor firstFloor |>.withDepthFloor commonFloor))
      (moves : EdgeBank mesh), EdgeBank.Exterior moves)
    atAmbient ambient_eq
  DependentVector.ofFn fun index =>
    let original := cells.get index
    prepare (faces.regularAt index).cell (faces.regularAt index).clearance original.budget
      original.comparison.floor chosenDepth (refined.mesh index) (refined.moves index)

/-- Read the stored original exterior at its same bounded face occurrence. -/
@[expose] def get (exteriors : Exteriors refined) (index : Fin faces.regulars.length) :
    EdgeBank.Exterior (refined.moves index) := DependentVector.get exteriors index

/-- An original bounded exterior occurrence with its same cached signed move and exact lookup identity.

The face and position keep their original finite bounds. The cached payload
is the actual selected entry of that retained exterior, so geometric pairing
reads stored coordinates and inverse maps without repeating exterior lookup.
-/
@[expose] def Occurrence (exteriors : Exteriors refined) : Type 1 :=
  (face : Fin faces.regulars.length) ×
  (position : Fin (exteriors.get face).entries.length) ×
    {selected : EdgeBank.Entry (refined.mesh face).vertices × Bool //
      selected = (exteriors.get face).entryAt position}

namespace Occurrence

variable {exteriors : Exteriors refined}

/-- The retained original bounded ordinary-face occurrence. -/
@[expose] def face (occurrence : exteriors.Occurrence) := occurrence.1

/-- The original bounded position in that same retained exterior spine. -/
@[expose] def position (occurrence : exteriors.Occurrence) := occurrence.2.1

/-- The same cached original signed move, without a new lookup or transport. -/
@[expose] def entry (occurrence : exteriors.Occurrence) := occurrence.2.2.val

/-- The original directed coordinate pair of the same retained signed occurrence. -/
@[expose] def key (occurrence : exteriors.Occurrence) : PreparedBoxBoundary.Edge :=
  EdgeBank.signedKey occurrence.entry.1 occurrence.entry.2

/-- Cache the actual original entry at one supplied bounded face and exterior position. -/
@[expose] def ofIndex (exteriors : Exteriors refined) (face : Fin faces.regulars.length)
    (position : Fin (exteriors.get face).entries.length) : exteriors.Occurrence :=
  let selected := (exteriors.get face).entryAt position
  ⟨face, position, selected, rfl⟩

/-- Reconstructing a cached occurrence at its same original indices retains the identical occurrence. -/
theorem ofIndex_eq (occurrence : exteriors.Occurrence) :
    ofIndex exteriors occurrence.face occurrence.position = occurrence := by
  rcases occurrence with ⟨face, position, selected, same⟩
  cases same
  rfl

/-- Equal original face and exterior positions identify the same complete cached signed occurrence. -/
theorem eq_of_indices (first last : exteriors.Occurrence) (faceEqual : first.face = last.face)
    (positionEqual : first.position.val = last.position.val) : first = last := by
  rcases first with ⟨firstFace, firstPosition, firstEntry, firstEqual⟩
  rcases last with ⟨lastFace, lastPosition, lastEntry, lastEqual⟩
  cases faceEqual
  have positions : firstPosition = lastPosition := Fin.ext positionEqual
  cases positions
  cases firstEqual
  cases lastEqual
  rfl

/-- Decide complete occurrence identity by its retained original bounded face and exterior positions. -/
def decideEq (first last : exteriors.Occurrence) : Decidable (first = last) :=
  if faceEqual : first.face = last.face then
    if positionEqual : first.position.val = last.position.val then
      isTrue (eq_of_indices first last faceEqual positionEqual)
    else isFalse fun equal => positionEqual (congrArg (fun occurrence => occurrence.position.val) equal)
  else isFalse fun equal => faceEqual (congrArg face equal)

/-- Locate and retain the same original bounded signed occurrence of a displayed common-depth boundary edge. -/
def atKey (exteriors : Exteriors refined) (face : Fin faces.regulars.length)
    (edge : PreparedBoxBoundary.Edge)
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt face).cell.box) :
    {occurrence : exteriors.Occurrence // occurrence.face = face ∧ occurrence.key = edge} :=
  let original := Eq.ndrec (motive := fun depth =>
    edge ∈ PreparedBoxBoundary.boundaryEdges depth (faces.regularAt face).cell.box)
    member (refined.depth_eq face).symm
  let selected := (exteriors.get face).locateKey edge original
  let occurrence := ofIndex exteriors face selected.val
  ⟨occurrence, rfl, selected.property⟩

/-- The cached occurrence retains membership in its same original complete cell move bank. -/
theorem bank_member (occurrence : exteriors.Occurrence) :
    occurrence.entry.1 ∈ (refined.moves occurrence.face).entries :=
  Eq.ndrec (motive := fun selected => selected.1 ∈ (refined.moves occurrence.face).entries)
    ((exteriors.get occurrence.face).entryAt_mem occurrence.position) occurrence.2.2.property.symm

/-- Coordinate lookup reads the same original signed move matching retained by this exterior occurrence. -/
theorem matching_lookup (occurrence : exteriors.Occurrence) (sheet : Fin degree.value) :
    (EdgeBank.lookup occurrence.key.1 occurrence.key.2 (refined.moves occurrence.face).entries).forward sheet =
      (EdgeBank.signedMatching occurrence.entry.1 occurrence.entry.2).forward sheet := by
  unfold key
  cases reversed : occurrence.entry.2 with
  | false =>
      exact EdgeBank.lookup_agrees occurrence.entry.1 sheet _ occurrence.bank_member
  | true =>
      exact EdgeBank.lookup_reverse occurrence.entry.1 sheet _ occurrence.bank_member

/-- Every original source-sheet lift of a cached occurrence belongs to its same retained cell exterior. -/
theorem indexedEdge_mem (occurrence : exteriors.Occurrence) (sheet : Fin degree.value) :
    occurrence.entry.1.indexedEdge occurrence.entry.2 sheet ∈ (exteriors.get occurrence.face).edges :=
  Eq.ndrec (motive := fun selected =>
    selected.1.indexedEdge selected.2 sheet ∈ (exteriors.get occurrence.face).edges)
    ((exteriors.get occurrence.face).entryAt_indexed_mem occurrence.position sheet) occurrence.2.2.property.symm

/-- The original occurrence belongs to its same parent's geometric boundary at the retained common depth. -/
theorem boundary_member (occurrence : exteriors.Occurrence) :
    occurrence.key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt occurrence.face).cell.box := by
  have original := (exteriors.get occurrence.face).entryAt_boundary occurrence.position
  have cached := occurrence.2.2.property.symm ▸ original
  exact Eq.ndrec (motive := fun depth =>
    occurrence.key ∈ PreparedBoxBoundary.boundaryEdges depth (faces.regularAt occurrence.face).cell.box)
    cached (refined.depth_eq occurrence.face)

/-- Every original cached boundary occurrence has distinct actual geometric endpoints. -/
theorem nonloop (occurrence : exteriors.Occurrence) : occurrence.key.1 ≠ occurrence.key.2 :=
  PreparedBoxBoundary.boundaryEdges_nonloop chosenDepth (faces.regularAt occurrence.face).cell.box
    (faces.regularAt occurrence.face).cell.box_proper occurrence.boundary_member

/-- Oppositely directed original boundary occurrences belong to different retained ordinary faces. -/
theorem face_ne_of_opposite (first last : exteriors.Occurrence) (opposite : last.key = first.key.swap) :
    first.face ≠ last.face := by
  intro same
  have lastMember := last.boundary_member
  rewrite [← same] at lastMember
  exact PreparedBoxBoundary.boundaryEdges_noOpposite chosenDepth (faces.regularAt first.face).cell.box
    (faces.regularAt first.face).cell.box_proper lastMember first.boundary_member opposite

end Occurrence

/-- Materialize every original face and bounded exterior occurrence in its retained order.

Each occurrence reads and stores its actual selected move once. The complete
list preserves all original positions and repeated coordinate occurrences
across different cell banks; no coordinate-based deduplication occurs.
-/
def occurrences (exteriors : Exteriors refined) : List exteriors.Occurrence :=
  (List.ofFn fun index : Fin faces.regulars.length => index).flatMap fun face =>
    List.ofFn fun position => Occurrence.ofIndex exteriors face position

/-- Every bounded original cached occurrence is present in the complete materialized spine. -/
theorem occurrence_mem (exteriors : Exteriors refined) (occurrence : exteriors.Occurrence) :
    occurrence ∈ exteriors.occurrences := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨occurrence.face, OfFn.Basic.mem_ofFn.mpr ⟨occurrence.face, rfl⟩, ?_⟩
  exact OfFn.Basic.mem_ofFn.mpr ⟨occurrence.position, occurrence.ofIndex_eq⟩

/-- Two original exterior occurrences form a shared seam in increasing original face order. -/
@[expose] def Opposite (_exteriors : Exteriors refined) (first last : _exteriors.Occurrence) : Prop :=
  first.face.val < last.face.val ∧ last.key = first.key.swap

/-- Decide the geometric shared-edge condition from the two same cached occurrence payloads. -/
instance (exteriors : Exteriors refined) (first last : exteriors.Occurrence) :
    Decidable (exteriors.Opposite first last) :=
  inferInstanceAs (Decidable (first.face.val < last.face.val ∧ last.key = first.key.swap))

/-- One checked geometric shared seam retaining both original bounded occurrences and their signed keys. -/
@[expose] def Candidate (exteriors : Exteriors refined) : Type 1 :=
  {pair : exteriors.Occurrence × exteriors.Occurrence // exteriors.Opposite pair.1 pair.2}

/-- Retain an actual ordered geometric match, or discard precisely a pair failing that condition. -/
private def candidate? (exteriors : Exteriors refined) (first last : exteriors.Occurrence) :
    Option exteriors.Candidate :=
  if opposite : exteriors.Opposite first last then some ⟨⟨first, last⟩, opposite⟩ else none

/-- Pair the supplied retained original occurrence spine by its exact ordered opposite-edge condition. -/
def candidatesFrom (exteriors : Exteriors refined) (original : List exteriors.Occurrence) :
    List exteriors.Candidate :=
  original.flatMap fun first => original.filterMap (candidate? exteriors first)

/-- Compute every original shared ordinary-cell seam once in increasing face order.

The complete occurrence spine is materialized before pairing. Exact signed
coordinate comparison reads those same cached entries; endpoint root-frame
classifications are reserved for the retained successful geometric matches.
-/
def candidates (exteriors : Exteriors refined) : List exteriors.Candidate :=
  exteriors.candidatesFrom exteriors.occurrences

/-- Every geometrically opposite pair in increasing original face order occurs in the computed candidate list. -/
theorem candidate_mem (exteriors : Exteriors refined) (candidate : exteriors.Candidate) :
    candidate ∈ exteriors.candidates := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨candidate.val.1, exteriors.occurrence_mem candidate.val.1, ?_⟩
  apply FilterMap.mem_filterMap.mpr
  refine ⟨candidate.val.2, exteriors.occurrence_mem candidate.val.2, ?_⟩
  unfold candidate?
  rewrite [dite_eq_left candidate.property]
  rfl

namespace Candidate

variable {exteriors : Exteriors refined}

/-- The original first exterior occurrence of the checked geometric seam. -/
@[expose] def first (candidate : exteriors.Candidate) := candidate.val.1

/-- The original second exterior occurrence of the same checked geometric seam. -/
@[expose] def last (candidate : exteriors.Candidate) := candidate.val.2

/-- Decide candidate identity from both original occurrence positions, without comparing prepared root payloads. -/
def decideEq (first last : exteriors.Candidate) : Decidable (first = last) :=
  match Occurrence.decideEq first.first last.first with
  | .isFalse different => .isFalse fun equal => different (congrArg Candidate.first equal)
  | .isTrue firstEqual =>
      match Occurrence.decideEq first.last last.last with
      | .isFalse different => .isFalse fun equal => different (congrArg Candidate.last equal)
      | .isTrue lastEqual => .isTrue (Subtype.ext (Prod.ext firstEqual lastEqual))

/-- An increasing-face seam candidate retaining the two same original inputs in their actual orientation. -/
@[expose] def Pairing (first last : exteriors.Occurrence) : Type 1 :=
  {candidate : exteriors.Candidate //
    (candidate.first = first ∧ candidate.last = last) ∨
      (candidate.first = last ∧ candidate.last = first)}

/-- Order two same opposite original occurrences while retaining their exact input orientation.

The stored candidate uses increasing original face order. Its certificate
identifies both original inputs in that order or in its exact reversal;
neither signed entry nor endpoint comparison is reconstructed.
-/
def ofOpposite (first last : exteriors.Occurrence) (opposite : last.key = first.key.swap) :
    Pairing first last :=
  if increasing : first.face.val < last.face.val then
    ⟨⟨⟨first, last⟩, increasing, opposite⟩, .inl ⟨rfl, rfl⟩⟩
  else
    have different : last.face.val ≠ first.face.val := fun same =>
      first.face_ne_of_opposite last opposite (Fin.ext same.symm)
    have decreasing : last.face.val < first.face.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt increasing) different
    ⟨⟨⟨last, first⟩, decreasing, (congrArg Prod.swap opposite).symm⟩, .inr ⟨rfl, rfl⟩⟩

/-- The original cached move banks and exact source key index the seam's retained endpoint comparison. -/
@[expose] def Seam (candidate : exteriors.Candidate) : Type 1 :=
  EdgeBank.Seam (refined.moves candidate.first.face)
    (refined.moves candidate.last.face) candidate.first.key

/-- A stored comparison keeps both same original signed entry payloads at their retained occurrence positions. -/
@[expose] def RetainsEntries (candidate : exteriors.Candidate) (seam : candidate.Seam) : Prop :=
  (seam.first.1, seam.first.2.val) = candidate.first.entry ∧
    (seam.last.1, seam.last.2.val) = candidate.last.entry

/-- Construct the shared seam from its same cached occurrence payloads, without selecting either entry again.

The computed geometric match supplies the two opposite keys. Original move
bank memberships and cell budgets construct both endpoint classifications
and the actual cached sheet-map reversal law internally.
-/
def sew (candidate : exteriors.Candidate) : candidate.Seam :=
  let first : EdgeBank.SelectedEdge
      (refined.moves candidate.first.face).entries candidate.first.key :=
    ⟨candidate.first.entry.1, candidate.first.entry.2, candidate.first.bank_member, rfl⟩
  let last : EdgeBank.SelectedEdge
      (refined.moves candidate.last.face).entries candidate.first.key.swap :=
    ⟨candidate.last.entry.1, candidate.last.entry.2, candidate.last.bank_member, candidate.property.2⟩
  EdgeBank.Seam.ofEntries first last

/-- Preparing the original candidate retains both supplied original signed entry payloads exactly. -/
theorem sew_retainsEntries (candidate : exteriors.Candidate) : candidate.RetainsEntries candidate.sew := by
  unfold sew RetainsEntries
  exact EdgeBank.Seam.ofEntries_entries _ _

end Candidate

/-- The retained occurrence cache, complete geometric inventory and one original endpoint comparison per shared seam.

The complete occurrence cache and its computed candidate list are retained
together. Every stored comparison keeps both original cell banks, bounded
occurrences and cached moves through that candidate's original seam type.
-/
@[expose] def Sewing (exteriors : Exteriors refined) : Type 2 :=
  (original : {original : List exteriors.Occurrence // original = exteriors.occurrences}) ×
  (candidates : {candidates : List exteriors.Candidate // candidates = exteriors.candidatesFrom original.val}) ×
    DependentVector fun index =>
      {seam : (candidates.val[index.val]'index.isLt).Seam //
        (candidates.val[index.val]'index.isLt).RetainsEntries seam}

namespace Sewing

variable {exteriors : Exteriors refined}

/-- Materialize every computed geometric candidate's actual endpoint comparison once. -/
def ofExteriors (exteriors : Exteriors refined) : exteriors.Sewing :=
  let original := exteriors.occurrences
  let candidates := exteriors.candidatesFrom original
  let seams := DependentVector.ofFn fun index =>
    ⟨(candidates[index.val]'index.isLt).sew, (candidates[index.val]'index.isLt).sew_retainsEntries⟩
  ⟨⟨original, rfl⟩, ⟨candidates, rfl⟩, seams⟩

/-- Read the same retained complete occurrence cache, including sides left for branch or infinity attachment. -/
@[expose] def occurrences (sewing : exteriors.Sewing) : List exteriors.Occurrence := sewing.1.val

/-- Read the same stored complete geometric candidate inventory. -/
@[expose] def candidates (sewing : exteriors.Sewing) : List exteriors.Candidate := sewing.2.1.val

/-- Read the original geometric candidate at its retained bounded inventory position. -/
@[expose] def candidateAt (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length) :
    exteriors.Candidate := sewing.candidates[index.val]'index.isLt

/-- Read the materialized original endpoint comparison at its same candidate position. -/
@[expose] def get (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length) :
    (sewing.candidateAt index).Seam := (sewing.2.2.get index).val

/-- Every stored comparison retains both same original signed occurrence payloads without re-preparing either entry. -/
theorem get_retainsEntries (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length) :
    (sewing.candidateAt index).RetainsEntries (sewing.get index) := (sewing.2.2.get index).property

/-- Every first-side sheet edge of a stored seam belongs to its same original retained exterior. -/
theorem first_indexed_mem (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length)
    (sheet : Fin degree.value) :
    (sewing.get index).first.1.indexedEdge (sewing.get index).first.2.val sheet ∈
      (exteriors.get (sewing.candidateAt index).first.face).edges :=
  Eq.ndrec (motive := fun selected => selected.1.indexedEdge selected.2 sheet ∈
    (exteriors.get (sewing.candidateAt index).first.face).edges)
    ((sewing.candidateAt index).first.indexedEdge_mem sheet) (sewing.get_retainsEntries index).1.symm

/-- Every second-side sheet edge of a stored seam belongs to its same original retained exterior. -/
theorem last_indexed_mem (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length)
    (sheet : Fin degree.value) :
    (sewing.get index).last.1.indexedEdge (sewing.get index).last.2.val sheet ∈
      (exteriors.get (sewing.candidateAt index).last.face).edges :=
  Eq.ndrec (motive := fun selected => selected.1.indexedEdge selected.2 sheet ∈
    (exteriors.get (sewing.candidateAt index).last.face).edges)
    ((sewing.candidateAt index).last.indexedEdge_mem sheet) (sewing.get_retainsEntries index).2.symm

/-- Every original bounded exterior occurrence remains in the same retained complete cache. -/
theorem occurrence_complete (sewing : exteriors.Sewing) (occurrence : exteriors.Occurrence) :
    occurrence ∈ sewing.occurrences :=
  Eq.ndrec (motive := fun original => occurrence ∈ original)
    (exteriors.occurrence_mem occurrence) sewing.1.property.symm

/-- Locate the same original occurrence in the retained complete spine by its exact face and exterior positions. -/
def locateOccurrence (sewing : exteriors.Sewing) (occurrence : exteriors.Occurrence) :
    {index : Fin sewing.occurrences.length // sewing.occurrences[index.val]'index.isLt = occurrence} :=
  letI : DecidablePred (fun entry => entry = occurrence) := fun entry => Occurrence.decideEq entry occurrence
  Search.selectIndex (fun entry => entry = occurrence) sewing.occurrences
    ⟨occurrence, sewing.occurrence_complete occurrence, rfl⟩

/-- The stored geometric candidate list is the exact complete pairing of the retained original occurrence cache. -/
theorem candidates_eq (sewing : exteriors.Sewing) : sewing.candidates = exteriors.candidates :=
  sewing.2.1.property.trans (congrArg exteriors.candidatesFrom sewing.1.property)

/-- The stored geometric inventory contains every actual opposite occurrence pair in increasing face order. -/
theorem complete (sewing : exteriors.Sewing) (candidate : exteriors.Candidate) :
    candidate ∈ sewing.candidates :=
  Eq.ndrec (motive := fun candidates => candidate ∈ candidates)
    (exteriors.candidate_mem candidate) sewing.candidates_eq.symm

/-- An original bounded stored-candidate position with exact readback to the supplied geometric seam candidate. -/
@[expose] def Location (sewing : exteriors.Sewing) (candidate : exteriors.Candidate) : Type :=
  {index : Fin sewing.candidates.length // sewing.candidateAt index = candidate}

/-- Find the same original candidate in the retained complete inventory using only original occurrence indices. -/
def locate (sewing : exteriors.Sewing) (candidate : exteriors.Candidate) : sewing.Location candidate :=
  letI : DecidablePred (fun entry => entry = candidate) := fun entry => Candidate.decideEq entry candidate
  Search.selectIndex (fun entry => entry = candidate) sewing.candidates ⟨candidate, sewing.complete candidate, rfl⟩

/-- Read the already materialized endpoint comparison at its same original candidate position. -/
def Location.comparison {sewing : exteriors.Sewing} {candidate : exteriors.Candidate}
    (location : sewing.Location candidate) : candidate.Seam :=
  Eq.ndrec (motive := Candidate.Seam) (sewing.get location.val) location.property

/-- An actual opposite original occurrence and its oriented position in the same retained seam inventory.

The source occurrence and bounded target face remain the original parents.
The target keeps its actual signed entry and exterior position; the pairing
retains orientation, and the location selects the existing endpoint comparison.
-/
@[expose] def SharedSeam (sewing : exteriors.Sewing) (first : exteriors.Occurrence)
    (lastFace : Fin faces.regulars.length) : Type 1 :=
  (last : {last : exteriors.Occurrence // last.face = lastFace ∧ last.key = first.key.swap}) ×
  (paired : Candidate.Pairing first last.val) × sewing.Location paired.val

/-- Recover both original exterior occurrences and their stored comparison from actual target-boundary membership. -/
def sharedSeam (sewing : exteriors.Sewing) (first : exteriors.Occurrence)
    (lastFace : Fin faces.regulars.length)
    (member : first.key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt lastFace).cell.box) :
    sewing.SharedSeam first lastFace :=
  let last := Occurrence.atKey exteriors lastFace first.key.swap member
  let paired := Candidate.ofOpposite first last.val last.property.2
  ⟨last, paired, sewing.locate paired.val⟩

namespace SharedSeam

variable {sewing : exteriors.Sewing} {first : exteriors.Occurrence} {lastFace : Fin faces.regulars.length}

/-- Read the same original opposite signed occurrence, including its retained bounded exterior position. -/
@[expose] def last (seam : sewing.SharedSeam first lastFace) : exteriors.Occurrence := seam.1.val

/-- The opposite occurrence keeps the original bounded target face. -/
theorem last_face (seam : sewing.SharedSeam first lastFace) : seam.last.face = lastFace := seam.1.property.1

/-- The opposite occurrence retains the exact reversal of the same original source coordinate subedge. -/
theorem last_key (seam : sewing.SharedSeam first lastFace) : seam.last.key = first.key.swap := seam.1.property.2

/-- Read the retained increasing-face candidate and its exact original-input orientation certificate. -/
@[expose] def pairing (seam : sewing.SharedSeam first lastFace) : Candidate.Pairing first seam.last := seam.2.1

/-- Read the same bounded position of that candidate in the original materialized seam inventory. -/
@[expose] def location (seam : sewing.SharedSeam first lastFace) : sewing.Location seam.pairing.val := seam.2.2

/-- Read the already retained endpoint comparison of the same original oriented seam candidate. -/
def comparison (seam : sewing.SharedSeam first lastFace) : seam.pairing.val.Seam := seam.location.comparison

end SharedSeam

/-- Every retained shared seam's actual indexed edges sew oppositely at every original sheet.

The original geometric boundary membership supplies nondegeneracy internally.
The second starting sheet is read from that seam's stored target comparison;
no sheet agreement or distinct-endpoint certificate is supplied by the caller.
-/
theorem indexed_opposite (sewing : exteriors.Sewing) (index : Fin sewing.candidates.length)
    (sheet : Fin degree.value) : (sewing.get index).IndexedOpposite sheet :=
  (sewing.get index).indexed_opposite sheet (sewing.candidateAt index).first.nonloop

end Sewing

end Exteriors

/-- Construct all original closed cell exteriors and every shared ordinary-cell seam automatically.

The same retained refinement supplies every move bank and bounded face.
Exterior selection, geometric pairing and endpoint comparison are each
materialized in order, preserving those exact cached owners and payloads.
-/
def sewAll (refined : Refinement cells chosenDepth) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient) :
    Sigma.{2, 2} fun exteriors : Exteriors refined => exteriors.Sewing :=
  let exteriors := Exteriors.ofRefinement refined ambient ambient_eq
  ⟨exteriors, Exteriors.Sewing.ofExteriors exteriors⟩

end PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes

variable {degree : Nat.Positive.RootDegree}

/-- Construct every closed ordinary-cell exterior and shared seam from the same complete retained preparation.

The existing whole-bank owner supplies its stored meshes, move banks and
original ambient identity. All geometric matches and endpoint comparisons
are constructed internally while retaining every original occurrence.
-/
def sewAll (prepared : LiftedMeshes bank degree) :
    Sigma.{2, 2} fun exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors prepared.refined => exteriors.Sewing :=
  prepared.refined.sewAll prepared.ambient prepared.ambient_eq

end LiftedMeshes

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
