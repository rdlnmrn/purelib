module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Three

/-! # The actual coarse and refined boundary words over the same sphere trace -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior

open Purelib.Data.Fin (Check divNat existsDecidable)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

variable {box otherBox : Box} {input : SectionInput box} {otherInput : SectionInput otherBox}
  {prepared : Prepared input equation} {other : Prepared otherInput equation}
  {proposal : MeshProposal prepared.flat.source} {otherProposal : MeshProposal other.flat.source}

/-- A selected orientation of one actual original paired cell. -/
public abbrev Occurrence (mesh : SectionMesh proposal) := Fin mesh.owner.internalEdges.length × Bool

/-- Read this occurrence's original face corner from the retained incidence. -/
@[expose] public def corner (mesh : SectionMesh proposal) (selected : Occurrence mesh) : Corner mesh.owner :=
  mesh.manifold.incidence.corner (.interior selected.1 selected.2)

/-- Read both exact ambient endpoints of one actual original mesh vertex key. -/
@[expose] public def ambientEdge (_mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    Vector3 Rational × Vector3 Rational :=
  let positions := prepared.ambient.proposal.positions
  let key := (proposal.keys vertex).val
  (positions key.start, positions key.finish)

/-- An actual original mesh vertex carries the named bracket on its original ambient key. -/
@[expose] public def VertexCarries (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount)
    (anchor : Fin 4) : Prop :=
  Carries anchor (ambientEdge mesh vertex).1 (ambientEdge mesh vertex).2

/-- Decide the exact geometric carrier check on the displayed original vertex. -/
public instance (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) (anchor : Fin 4) :
    Decidable (VertexCarries mesh vertex anchor) := by
  unfold VertexCarries
  infer_instance

/-- The actual corner on the patch belongs to one of the displayed original partition leaves. -/
@[expose] public def InLeaves (mesh : SectionMesh proposal) (leaves : List Nat) (source : Corner mesh.owner) : Prop :=
  leaves.contains (divNat (prepared.flat.locate source.face).1).val = true

/-- Decide the actual original face-parent membership. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat) (source : Corner mesh.owner) :
    Decidable (InLeaves mesh leaves source) := by
  unfold InLeaves
  infer_instance

/-- An original oriented paired occurrence crosses the selected patch exterior on the displayed plane. -/
@[expose] public def OnExterior (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh) : Prop :=
  let source := corner mesh selected
  let mate := corner mesh (selected.1, !selected.2)
  let start := ambientEdge mesh source.edge.start
  let finish := ambientEdge mesh source.edge.finish
  InLeaves mesh leaves source ∧ ¬ InLeaves mesh leaves mate ∧
    start.1.s = -1 / 2 ∧ start.2.s = -1 / 2 ∧ finish.1.s = -1 / 2 ∧ finish.2.s = -1 / 2

/-- Decide that actual original exterior occurrence from its incidence and ambient coordinates. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh) :
    Decidable (OnExterior mesh leaves selected) := by
  unfold OnExterior
  infer_instance

/-- The two actual boundary vertices of this occurrence retain the adjacent bracket anchors. -/
@[expose] public def Placed (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh)
    (start finish : Fin 4) : Prop :=
  OnExterior mesh leaves selected ∧
    VertexCarries mesh (corner mesh selected).edge.start start ∧
    VertexCarries mesh (corner mesh selected).edge.finish finish

/-- Check the three display conditions on the original chosen edge. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh) (start finish : Fin 4) :
    Decidable (Placed mesh leaves selected start finish) := by
  unfold Placed
  infer_instance

variable {extra : Nat}

/-- All the actual exterior occurrences are listed in the source word. -/
@[expose] public def Covers (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (entry : Fin mesh.owner.internalEdges.length) : Prop :=
  ∀ direction : Bool, OnExterior mesh leaves (entry, direction) →
    ∃ position, (entries position).1 = entry ∧ (entries position).2 = direction

/-- Check both orientations of each original paired index. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat) (entries : Fin (extra + 1) → Occurrence mesh)
    (entry : Fin mesh.owner.internalEdges.length) : Decidable (Covers mesh leaves entries entry) := by
  unfold Covers
  letI (direction : Bool) :
      Decidable (∃ position, (entries position).1 = entry ∧ (entries position).2 = direction) :=
    existsDecidable (extra + 1) _
  infer_instance

set_option genInjectivity false in
/-- An ordered original polygonal boundary word placed on this common polynomial trace.

The exact ambient key bracket carriers, joined original vertex indices
and exhaustive original paired-side check stay with the supplied word.
-/
public structure Word (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (anchors : Fin (extra + 2) → Fin 4) where
  /-- Each actual original occurrence reads its two correct named anchors. -/
  placed : ∀ edge, Placed mesh leaves (entries edge) (anchors edge.castSucc) (anchors edge.succ)
  /-- The exact original mesh vertex indices join successive directed occurrences. -/
  joined : ∀ gap : Fin extra,
    (corner mesh (entries gap.castSucc)).edge.finish = (corner mesh (entries gap.succ)).edge.start
  /-- Every original oriented paired-side occurrence appears in the same retained word. -/
  covers : ∀ index, Covers mesh leaves entries index

set_option genInjectivity false in
/-- Check the actual original word or retain the exact failed original occurrence. -/
public inductive WordCheck (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (anchors : Fin (extra + 2) → Fin 4) where
  /-- One of the ordered entries failed its location or source-bracket test. -/
  | position (edge : Fin (extra + 1))
      (missing : ¬ Placed mesh leaves (entries edge) (anchors edge.castSucc) (anchors edge.succ))
  /-- The selected pair of consecutive entries fails original vertex joining. -/
  | join (gap : Fin extra)
      (missing : (corner mesh (entries gap.castSucc)).edge.finish ≠ (corner mesh (entries gap.succ)).edge.start)
  /-- The submitted word omitted an original boundary occurrence. -/
  | omitted (index : Fin mesh.owner.internalEdges.length) (missing : ¬ Covers mesh leaves entries index)
  /-- The ordered exact original word is accepted. -/
  | checked (saved : Word mesh leaves entries anchors)

/-- Check the complete original boundary incidence and its common original root anchors. -/
public def checkWord (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (anchors : Fin (extra + 2) → Fin 4) :
    WordCheck mesh leaves entries anchors :=
  match Check.check (fun edge => Placed mesh leaves (entries edge) (anchors edge.castSucc) (anchors edge.succ)) with
  | .invalid edge missing => .position edge missing
  | .valid placed =>
    match Check.check (fun gap : Fin extra =>
      (corner mesh (entries gap.castSucc)).edge.finish = (corner mesh (entries gap.succ)).edge.start) with
    | .invalid gap missing => .join gap missing
    | .valid joined =>
      match Check.check (Covers mesh leaves entries) with
      | .invalid index missing => .omitted index missing
      | .valid covers => .checked ⟨placed, joined, covers⟩

/-- The coarse occurrence follows the full trace from the first anchor to the last. -/
@[expose] public def outerAnchors : Fin 2 → Fin 4 := Fin.cases 0 (fun _ => 3)

set_option genInjectivity false in
/-- The same three original trace intervals refine the one coarse and three refined occurrences.

Each interval has the same pair of ordered bracket anchors on its two
readings. The coarse occurrence covers all three without requiring the
coarse linear approximations of those anchors to agree with the newer ones.
-/
public structure CommonWord (coarse : SectionMesh proposal) (refined : SectionMesh otherProposal)
    (coarseEntry : Fin 1 → Occurrence coarse) (refinedEntries : Fin 3 → Occurrence refined) where
  /-- The complete original patch boundary on this affected side. -/
  coarseWord : Word coarse [7] coarseEntry outerAnchors
  /-- The complete child patch boundary along subdivision of the same original side. -/
  refinedWord : Word refined [14, 15] refinedEntries id

/-- Each common interval retains its actual coarse source and the corresponding refined source. -/
public def CommonWord.sources {coarse : SectionMesh proposal} {refined : SectionMesh otherProposal}
    {coarseEntry : Fin 1 → Occurrence coarse} {refinedEntries : Fin 3 → Occurrence refined}
    (_saved : CommonWord coarse refined coarseEntry refinedEntries) (segment : Fin 3) :
    Occurrence coarse × Occurrence refined :=
  (coarseEntry 0, refinedEntries segment)

/-- Split the same original coarse occurrence at the two interior anchors of the common word.

The generated child occurrences follow the common anchors in order
zero through three. The original refined word already has one original
occurrence on each successive pair of anchors.
-/
public def CommonWord.refineCoarse {coarse : SectionMesh proposal} {refined : SectionMesh otherProposal}
    {coarseEntry : Fin 1 → Occurrence coarse} {refinedEntries : Fin 3 → Occurrence refined}
    (_saved : CommonWord coarse refined coarseEntry refinedEntries) :
    EdgeSplit.Interior.Three (owner := coarse.owner) (coarseEntry 0).1 (coarseEntry 0).2 :=
  EdgeSplit.Interior.three coarse.manifold.incidence (coarseEntry 0).1 (coarseEntry 0).2

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
