module

public import Purelib.Curves.Superelliptic.Topology.Cells.Components
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Fin.Bijection.Iteration

/-!
# Paths between the retained lifted polygon faces

Crossings retain the original lifted edges and their traversal direction.
The two cached lower bijections beside the first finite branch connect
every upper face. One more original crossing reaches each lower face.
These are combinatorial face paths; geometric chart contacts are separate.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Components

open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Vector
open Purelib.Topology.BranchedCover
open Purelib.Topology.Chain.PathBoundary

variable {sheets : Nat} {curve : Curve sheets}

public section

/-- An original lifted edge crossed from upper to lower, or from lower to upper. -/
abbrev Crossing (curve : Curve sheets) :=
  Sum (Attachment.Edge sheets (curve.polynomial.natDegree + 1))
    (Attachment.Edge sheets (curve.polynomial.natDegree + 1))

/-- Read the same original lifted edge independently of its crossing direction. -/
@[expose] def Crossing.edge : Crossing curve → Attachment.Edge sheets (curve.polynomial.natDegree + 1) :=
  Sum.elim id id

/-- Cross the same original edge in the opposite direction. -/
@[expose] def Crossing.reverse : Crossing curve → Crossing curve := Sum.swap

/-- The actual hemisphere face from which an original retained edge is crossed. -/
@[expose] def crossingStart (prepared : Components curve) (lowers : prepared.LowerBijections) :
    Crossing curve → Attachment.Face sheets :=
  Sum.elim (fun edge => ⟨.upper, edge.sheet⟩)
    (fun edge => ⟨.lower, (lowers.get edge.base).backward edge.sheet⟩)

/-- The actual hemisphere face reached by crossing the same retained edge. -/
@[expose] def crossingFinish (prepared : Components curve) (lowers : prepared.LowerBijections) :
    Crossing curve → Attachment.Face sheets :=
  Sum.elim (fun edge => ⟨.lower, (lowers.get edge.base).backward edge.sheet⟩)
    (fun edge => ⟨.upper, edge.sheet⟩)

/-- Reversing a crossing starts at its same original final face. -/
theorem crossingStart_reverse (prepared : Components curve) (lowers : prepared.LowerBijections)
    (crossing : Crossing curve) :
    prepared.crossingStart lowers crossing.reverse = prepared.crossingFinish lowers crossing := by
  cases crossing <;> rfl

/-- Reversing a crossing finishes at its same original initial face. -/
theorem crossingFinish_reverse (prepared : Components curve) (lowers : prepared.LowerBijections)
    (crossing : Crossing curve) :
    prepared.crossingFinish lowers crossing.reverse = prepared.crossingStart lowers crossing := by
  cases crossing <;> rfl

/-- Both faces of a crossing contain its same original edge occurrence.

The lower face is selected by the saved backward matching. Its stored
forward/backward law identifies the complete lifted edge, including its base.
-/
theorem crossing_occurrences (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) (crossing : Crossing curve) :
    (prepared.faceAttachment positions lowers (prepared.crossingStart lowers crossing)).edgeAt
        crossing.edge.base = crossing.edge ∧
      (prepared.faceAttachment positions lowers (prepared.crossingFinish lowers crossing)).edgeAt
        crossing.edge.base = crossing.edge := by
  cases crossing with
  | inl edge =>
      exact ⟨prepared.faceAttachment_edgeAt positions lowers ⟨.upper, edge.sheet⟩ edge.base,
        (prepared.faceAttachment_edgeAt positions lowers
          ⟨.lower, (lowers.get edge.base).backward edge.sheet⟩ edge.base).trans
            (congrArg (Attachment.Edge.mk edge.base) ((lowers.get edge.base).forward_backward edge.sheet))⟩
  | inr edge =>
      exact ⟨(prepared.faceAttachment_edgeAt positions lowers
        ⟨.lower, (lowers.get edge.base).backward edge.sheet⟩ edge.base).trans
          (congrArg (Attachment.Edge.mk edge.base) ((lowers.get edge.base).forward_backward edge.sheet)),
        prepared.faceAttachment_edgeAt positions lowers ⟨.upper, edge.sheet⟩ edge.base⟩

/-- The original first finite branch label, which exists for every retained positive degree. -/
private def firstBranch (curve : Curve sheets) : Fin curve.polynomial.natDegree :=
  ⟨0, curve.degreePositive⟩

/-- The original base-zero edge index with its retained successor bound. -/
private def initialBase (curve : Curve sheets) : Fin (curve.polynomial.natDegree + 1) :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- The actual two-crossing action through the saved lower faces beside the first finite branch. -/
private def stepAction (prepared : Components curve) (lowers : prepared.LowerBijections) :
    Bijection sheets sheets :=
  (lowers.get (firstBranch curve).succ).comp (lowers.get (initialBase curve)).reverse

/-- The two cached crossings have the same original first-branch link action. -/
private theorem stepAction_forward (prepared : Components curve) (lowers : prepared.LowerBijections)
    (sheet : Fin sheets) :
    (prepared.vertexLink lowers (.inl (firstBranch curve))).forward sheet =
      (stepAction prepared lowers).forward sheet := by
  have previous : Predecessor.cyclicPredecessor (Nat.zero_lt_succ curve.polynomial.natDegree)
      (firstBranch curve).succ = initialBase curve := by
    rw [Predecessor.cyclicPredecessor_of_ne_zero _ _ (Nat.succ_ne_zero 0)]
    exact Fin.ext rfl
  exact congrArg (fun base => (lowers.get (firstBranch curve).succ).forward
    ((lowers.get base).backward sheet)) previous

/-- The actual two-crossing action connects all retained upper sheet labels. -/
private theorem stepAction_cycle (prepared : Components curve) (lowers : prepared.LowerBijections) :
    Bijection.IsSingleCycle (stepAction prepared lowers) :=
  (prepared.vertexLink_isSingleCycle lowers (.inl (firstBranch curve))).of_same
    (stepAction_forward prepared lowers)

/-- Follow the two supplied cached edge matchings without constructing any new permutation powers. -/
private def crossingSteps (first last : Bijection sheets sheets)
    (firstBase lastBase : Fin (curve.polynomial.natDegree + 1)) : Nat → Fin sheets → List (Crossing curve)
  | 0, _ => []
  | count + 1, sheet =>
      let next := last.forward (first.backward sheet)
      .inl ⟨firstBase, sheet⟩ :: .inr ⟨lastBase, next⟩ ::
        crossingSteps first last firstBase lastBase count next

/-- Every two-crossing word has the exact faces determined by the same saved link iterate. -/
private theorem crossingSteps_path (prepared : Components curve) (lowers : prepared.LowerBijections) :
    ∀ (count : Nat) (sheet : Fin sheets),
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers)
        (crossingSteps (lowers.get (initialBase curve)) (lowers.get (firstBranch curve).succ)
          (initialBase curve) (firstBranch curve).succ count sheet)
        ⟨.upper, sheet⟩ ⟨.upper, Bijection.iterateForward (stepAction prepared lowers) count sheet⟩ := by
  intro count
  induction count with
  | zero => intro sheet; exact .nil _
  | succ count ih =>
      intro sheet
      let first := lowers.get (initialBase curve)
      let last := lowers.get (firstBranch curve).succ
      let next := last.forward (first.backward sheet)
      have middle : (prepared.crossingStart lowers (.inr ⟨(firstBranch curve).succ, next⟩)) =
          prepared.crossingFinish lowers (.inl ⟨initialBase curve, sheet⟩) :=
        congrArg (Attachment.Face.mk .lower) (last.backward_forward (first.backward sheet))
      have continued : PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers)
          (.inr ⟨(firstBranch curve).succ, next⟩ ::
            crossingSteps first last (initialBase curve) (firstBranch curve).succ count next)
          (prepared.crossingStart lowers (.inr ⟨(firstBranch curve).succ, next⟩))
          ⟨.upper, Bijection.iterateForward (stepAction prepared lowers) count next⟩ := .cons (ih next)
      have steps : Bijection.iterateForward (stepAction prepared lowers) count next =
          Bijection.iterateForward (stepAction prepared lowers) (count + 1) sheet :=
        (Bijection.iterateForward_add (stepAction prepared lowers) 1 count sheet).symm.trans
          (congrArg (fun number => Bijection.iterateForward (stepAction prepared lowers) number sheet)
            (Nat.add_comm 1 count))
      exact (PathEndpoints.cons (continued.castStart middle)).castFinish
        (congrArg (Attachment.Face.mk .upper) steps)

/-- The same displayed upper face anchors every constructed face path. -/
@[expose] def rootFace (curve : Curve sheets) : Attachment.Face sheets :=
  ⟨.upper, ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩⟩

/-- Construct an original crossing word from the retained root face to one upper face.

A bounded preimage search selects one step count of the actual single-cycle
link. The word consumes the two same saved lower matchings as value arguments.
-/
private def upperPath (prepared : Components curve) (lowers : prepared.LowerBijections) (sheet : Fin sheets) :
    {word : List (Crossing curve) //
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers) word
        (rootFace curve) ⟨.upper, sheet⟩} :=
  let action := stepAction prepared lowers
  let selected := Bijection.selectPreimage
    (fun count : Fin sheets => Bijection.iterateForward action count.val (rootFace curve).lift)
    ((stepAction_cycle prepared lowers).reaches (rootFace curve).lift) sheet
  let first := lowers.get (initialBase curve)
  let last := lowers.get (firstBranch curve).succ
  ⟨crossingSteps first last (initialBase curve) (firstBranch curve).succ
      selected.source.val (rootFace curve).lift,
    (crossingSteps_path prepared lowers selected.source.val (rootFace curve).lift).castFinish
      (congrArg (Attachment.Face.mk .upper) selected.equal)⟩

/-- Construct a crossing word to every original hemisphere face without a supplied connectivity witness.

Upper faces use the actual single-cycle link beside the first finite branch.
One final crossing of base edge zero reaches a lower face through its same
saved inverse matching. Every crossing has the original incidence readback.
-/
def pathTo (prepared : Components curve) (lowers : prepared.LowerBijections) (face : Attachment.Face sheets) :
    {word : List (Crossing curve) //
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers) word (rootFace curve) face} := by
  cases face with
  | mk hemisphere sheet =>
      cases hemisphere with
      | upper => exact upperPath prepared lowers sheet
      | lower =>
          let first := lowers.get (initialBase curve)
          let upper := upperPath prepared lowers (first.forward sheet)
          let edge : Crossing curve := .inl ⟨initialBase curve, first.forward sheet⟩
          have single : PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers)
              [edge] (prepared.crossingStart lowers edge) (prepared.crossingFinish lowers edge) := .cons (.nil _)
          have crossing : PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers)
              [edge] ⟨.upper, first.forward sheet⟩ ⟨.lower, sheet⟩ :=
            single.castFinish
              (congrArg (Attachment.Face.mk .lower) (first.backward_forward sheet))
          exact ⟨upper.val ++ [edge], upper.property.append crossing⟩

/-- Original crossing words materialized at every occurrence of a supplied retained face enumeration. -/
abbrev Paths (prepared : Components curve) (lowers : prepared.LowerBijections)
    (faces : List (Attachment.Face sheets)) :=
  DependentVector fun index : Fin faces.length =>
    {word : List (Crossing curve) //
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers) word
        (rootFace curve) (faces[index.val]'index.isLt)}

/-- Materialize every original face path before any later connectivity query.

The same retained face list supplies both the dimension and each actual
face value. Every finite step search and word construction occurs while
building this vector, rather than in its subsequent lookups.
-/
def preparePaths (prepared : Components curve) (lowers : prepared.LowerBijections)
    (faces : List (Attachment.Face sheets)) : prepared.Paths lowers faces :=
  DependentVector.ofFn fun index => prepared.pathTo lowers (faces[index.val]'index.isLt)

namespace Paths

variable {prepared : Components curve} {lowers : prepared.LowerBijections}
  {faces : List (Attachment.Face sheets)}

/-- Read the same original retained crossing word and its exact face endpoints. -/
@[expose] def get (paths : prepared.Paths lowers faces) (index : Fin faces.length) :
    {word : List (Crossing curve) //
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers) word
        (rootFace curve) (faces[index.val]'index.isLt)} := DependentVector.get paths index

/-- Connect two retained face occurrences through their same cached root paths.

Only the first stored word is reversed and the second appended. Their
original incidence and endpoint certificates compose without another
step search or permutation construction.
-/
def connect (paths : prepared.Paths lowers faces) (first last : Fin faces.length) :
    {word : List (Crossing curve) //
      PathEndpoints (prepared.crossingStart lowers) (prepared.crossingFinish lowers) word
        (faces[first.val]'first.isLt) (faces[last.val]'last.isLt)} :=
  let initial := get paths first
  let final := get paths last
  ⟨initial.val.reverse.map Crossing.reverse ++ final.val,
    (initial.property.reverse Crossing.reverse (prepared.crossingStart_reverse lowers)
      (prepared.crossingFinish_reverse lowers)).append final.property⟩

end Paths

end

end Purelib.Curves.Superelliptic.Charts.Infinity.Components

public section

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

variable {sheets : Nat} {curve : Curve sheets}

/-- Construct root paths on the original cell preparation's same saved hemisphere enumeration. -/
def preparePaths (prepared : curve.CellPreparation) :
    prepared.components.Paths prepared.lowers prepared.complex.faces :=
  prepared.components.preparePaths prepared.lowers prepared.complex.faces

end Purelib.Curves.Superelliptic.Curve.CellPreparation
