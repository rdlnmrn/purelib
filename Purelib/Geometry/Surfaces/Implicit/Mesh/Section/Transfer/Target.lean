module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Incidence
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Orientation
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-! # Target face assignments of the actual transferred common mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Fin (Check)
open Purelib.Data.List.Filter (filter_cons mem_filter)
open Purelib.Data.List.Membership (indexOf indexOf_getElem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open AffineCut (CoordinateInspection)

section TargetStage

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}

/-- The original target face and retained coordinate inspection of every checked triangle image. -/
public abbrev TargetBank (images : TargetImages stage next) :=
  DependentVector fun child => (face : TargetFace next (images.get child)) × face.Inspection

namespace TargetBank

/-- Locate each retained triangle image in its original target section and keep its corner results. -/
public def inspect (images : TargetImages stage next) : TargetBank images :=
  DependentVector.ofFn fun child => inspectTargetImage (images.get child)

/-- Read the exact target face inspection of the given original child image. -/
public theorem inspect_get (images : TargetImages stage next) (child : Fin stage.faceCount) :
    (inspect images).get child = inspectTargetImage (images.get child) :=
  DependentVector.ofFn_get _ child

/-- Each actual target corner of the child has retained convex coordinates in its selected face. -/
@[expose] public def Located (bank : TargetBank images) (child : Fin stage.faceCount) : Prop :=
  ∀ slot, CoordinateInspection.Located ((bank.get child).2.corners.get slot)

set_option genInjectivity false in
/-- Checking a target bank identifies the retained failing corner or proves every child assignment. -/
public inductive Outcome (bank : TargetBank images) where
  /-- The original transferred corner retains a failed exact coordinate inspection. -/
  | rejected (child : Fin stage.faceCount) (slot : Fin 3)
      (failure : ¬ CoordinateInspection.Located ((bank.get child).2.corners.get slot))
  /-- Every actual child is contained in its selected original target face. -/
  | located (all : ∀ child, bank.Located child)

/-- Check every assignment by reading its cached admission tag, without projecting or inspecting a corner again. -/
public def verify (bank : TargetBank images) : Outcome bank := by
  letI (child : Fin stage.faceCount) : Decidable (bank.Located child) :=
    match (bank.get child).2.admission with
    | .valid ready => isTrue ready
    | .invalid slot failure => isFalse (fun all => failure (all slot))
  match Check.check bank.Located with
  | .valid all => exact .located all
  | .invalid child failure =>
    match (bank.get child).2.admission with
    | .valid ready => exact (failure ready).elim
    | .invalid slot rejected => exact .rejected child slot rejected

/-- The original children assigned to an indicated target face, in the same common-mesh order. -/
public def children (bank : TargetBank images) (face : Fin next.flat.faceCount) :
    List (Fin stage.faceCount) :=
  (List.ofFn fun child : Fin stage.faceCount => child).filter
    (fun child => decide ((bank.get child).1.index = face))

/-- A child belongs to this partition bucket exactly when its retained face index is the indicated face. -/
public theorem mem_children (bank : TargetBank images) (face : Fin next.flat.faceCount)
    (child : Fin stage.faceCount) : child ∈ bank.children face ↔ (bank.get child).1.index = face := by
  unfold children
  exact ⟨fun found => of_decide_eq_true (mem_filter.mp found).2,
    fun assigned => mem_filter.mpr ⟨mem_ofFn.mpr ⟨child, rfl⟩, decide_eq_true assigned⟩⟩

/-- The retained enumeration exactly matches the original children assigned to one target face. -/
public abbrev FaceChildren (bank : TargetBank images) (face : Fin next.flat.faceCount) :=
  { actual : List (Fin stage.faceCount) // actual = bank.children face }

/-- Filter original indices by walking the dependent vector spine once in linear time. -/
private def filterIndices.{u} : {n : Nat} → {family : Fin n → Type u} →
    ((i : Fin n) → family i → Bool) → DependentVector family → List (Fin n)
  | 0, _, _, .nil => []
  | _ + 1, _, pred, .cons head tail =>
      let rest := (filterIndices (fun i => pred i.succ) tail).map Fin.succ
      if pred 0 head then 0 :: rest else rest

/-- Mapping a filtered list commutes with filtering through the mapped function. -/
private theorem map_filter_direct {α β : Type} (g : α → β) (p : β → Bool) :
    (xs : List α) → (xs.filter (fun a => p (g a))).map g = (xs.map g).filter p
  | [] => rfl
  | x :: xs => by
      rw [filter_cons, List.map_cons, filter_cons]
      cases p (g x)
      · exact map_filter_direct g p xs
      · exact congrArg (g x :: ·) (map_filter_direct g p xs)

/-- Mapping over `List.ofFn` directly preserves the pointwise generator without function extensionality. -/
private theorem map_ofFn_direct {α β : Type} (g : α → β) :
    {k : Nat} → (f : Fin k → α) → (List.ofFn f).map g = List.ofFn (fun i => g (f i))
  | 0, _ => by rw [List.ofFn_zero, List.ofFn_zero]; rfl
  | _ + 1, f => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, Purelib.Data.List.OfFn.Basic.ofFn_succ]
      exact congrArg (g (f 0) :: ·) (map_ofFn_direct g (fun i => f i.succ))

/-- Linear spine filtering agrees with filtering `List.ofFn id` via `DependentVector.get`. -/
private theorem filterIndices_eq.{u} : {n : Nat} → {family : Fin n → Type u} →
    (pred : (i : Fin n) → family i → Bool) → (vec : DependentVector family) →
    filterIndices pred vec = (List.ofFn fun i : Fin n => i).filter (fun i => pred i (vec.get i))
  | 0, _, _, .nil => by rw [List.ofFn_zero]; rfl
  | k + 1, _, pred, .cons head tail => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, filter_cons]
      have tailEq : ((List.ofFn fun i : Fin k => i).filter (fun i => pred i.succ (tail.get i))).map Fin.succ =
          (List.ofFn fun i : Fin k => i.succ).filter (fun i => pred i ((DependentVector.cons head tail).get i)) := by
        rw [← map_ofFn_direct Fin.succ (fun i : Fin k => i),
          ← map_filter_direct Fin.succ (fun i => pred i ((DependentVector.cons head tail).get i))]
        rfl
      change (if pred 0 head then 0 :: (filterIndices (fun i => pred i.succ) tail).map Fin.succ
          else (filterIndices (fun i => pred i.succ) tail).map Fin.succ) =
        if pred 0 head then
          0 :: (List.ofFn fun i : Fin k => i.succ).filter (fun i => pred i ((DependentVector.cons head tail).get i))
        else (List.ofFn fun i : Fin k => i.succ).filter (fun i => pred i ((DependentVector.cons head tail).get i))
      rw [filterIndices_eq (fun i => pred i.succ) tail, tailEq]

/-- Materialize the original child index list once before reading its individual rows. -/
public def selectChildren (bank : TargetBank images) (face : Fin next.flat.faceCount) :
    bank.FaceChildren face :=
  ⟨filterIndices (fun _ entry => decide (entry.1.index = face)) bank,
    filterIndices_eq (fun _ entry => decide (entry.1.index = face)) bank⟩

namespace FaceChildren

variable {bank : TargetBank images} {face : Fin next.flat.faceCount}

/-- Read the actual spatial corners of the indicated original child in the retained list. -/
public def corners (selection : bank.FaceChildren face) (child : Fin selection.val.length) :=
  let original := selection.val.get child
  (images.get original).corner

/-- A selected target corner is read directly from the original common-mesh child occurrence. -/
public theorem corners_read (selection : bank.FaceChildren face) (child : Fin selection.val.length) (slot : Fin 3) :
    let original := selection.val.get child
    selection.corners child slot = (images.get original).corner slot :=
  (rfl)

/-- Every retained local occurrence reads an actual child of this original target face. -/
public theorem face_eq (selection : bank.FaceChildren face) (child : Fin selection.val.length) :
    (bank.get (selection.val.get child)).1.index = face :=
  by
    let original := selection.val.get child
    have member : original ∈ selection.val := List.getElem_mem child.isLt
    exact (bank.mem_children face original).mp (selection.property ▸ member)

/-- The original child indices cannot repeat within the same target face. -/
public theorem get_injective (selection : bank.FaceChildren face) :
    Function.Injective (fun child : Fin selection.val.length => selection.val.get child) := by
  have distinct : selection.val.Nodup := by
    rw [selection.property]
    unfold TargetBank.children
    exact Purelib.Data.List.Nodup.filter _ (Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
  intro left right equal
  exact Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective distinct left.isLt right.isLt equal)

/-- Read the same original child in the selected face using the retained list and inverse rows. -/
public def rows (selection : bank.FaceChildren face) (ready : ∀ child, bank.Located child)
    (child : Fin selection.val.length) : TargetFaceRows next face (selection.corners child) := by
  let original := selection.val.get child
  exact (bank.get original).2.rowsIn (selection.face_eq child) (ready original)

end FaceChildren

/-- Check orientation, coverage, and separation for an original target face's entire retained child list. -/
public def inspectCover (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (face : Fin next.flat.faceCount) :
    (selection : bank.FaceChildren face) × TargetFaceRows.OrientedOutcome (selection.rows ready) :=
  let selection := bank.selectChildren face
  ⟨selection, TargetFaceRows.inspectOriented (selection.rows ready)⟩


/-- Retain the actual ordered selection and check of every original target face. -/
public abbrev CoverBank (bank : TargetBank images) (ready : ∀ child, bank.Located child) :=
  DependentVector fun face : Fin next.flat.faceCount =>
    (selection : bank.FaceChildren face) × TargetFaceRows.OrientedOutcome (selection.rows ready)

/-- Check all original target faces, including those with no transferred child. -/
public def inspectCovers (bank : TargetBank images) (ready : ∀ child, bank.Located child) :
    bank.CoverBank ready :=
  DependentVector.ofFn fun face => bank.inspectCover ready face

/-- An original target face was checked to be covered with positively oriented, separated child images. -/
@[expose] public def CoverBank.Covered {bank : TargetBank images} {ready : ∀ child, bank.Located child}
    (attempt : bank.CoverBank ready) (face : Fin next.flat.faceCount) : Prop :=
  match (attempt.get face).2 with
  | .accepted _ => True
  | _ => False

/-- Decide target coverage by the actual retained original face check. -/
public instance CoverBank.decidableCovered {bank : TargetBank images}
    {ready : ∀ child, bank.Located child} (attempt : bank.CoverBank ready) (face : Fin next.flat.faceCount) :
    Decidable (attempt.Covered face) := by
  unfold Covered
  split <;> infer_instance

/-- Audit all original target faces by reading the actual retained outcomes. -/
public def CoverBank.verify {bank : TargetBank images} {ready : ∀ child, bank.Located child}
    (attempt : bank.CoverBank ready) : Check attempt.Covered :=
  Check.check attempt.Covered

/-- Read the successful geometric certificate of the exact retained selection. -/
public def CoverBank.read {bank : TargetBank images} {ready : ∀ child, bank.Located child}
    (attempt : bank.CoverBank ready) (face : Fin next.flat.faceCount) (covered : attempt.Covered face) :
    TargetFaceRows.OrientedCoverage ((attempt.get face).1.rows ready) := by
  unfold Covered at covered
  match selected : (attempt.get face).2 with
  | .accepted saved => exact saved
  | .nonpositive .. | .coverage .. =>
    rw [selected] at covered
    exact False.elim covered

/-- Find a global child's original local occurrence in its own assigned target face.

The search reads only the retained list attached to that face. Its
certificate recovers the exact submitted global child index.
-/
public def CoverBank.childOccurrence {bank : TargetBank images} {ready : ∀ child, bank.Located child}
    (attempt : bank.CoverBank ready) (child : Fin stage.faceCount) :
    let selection := (attempt.get (bank.get child).1.index).1
    {entry : Fin selection.val.length // selection.val.get entry = child} := by
  intro selection
  have member : child ∈ selection.val :=
    selection.property.symm ▸ (bank.mem_children (bank.get child).1.index child).mpr rfl
  exact ⟨indexOf child selection.val member, indexOf_getElem child selection.val member⟩

end TargetBank

end TargetStage

namespace TransferSurvey

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal}
  {stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation}
  {shared : CommonRefinement input.partition nextInput.partition}
  {survey : Survey shared stage} {located : ∀ child, (survey.get child).Located}
  {direction : Fin stage.faceCount → Fin 3 → Rational}

/-- Locate all accepted parallel images using the same original target face reader. -/
public def inspectTargets (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) : TargetBank (checked.targetImages accepted) :=
  TargetBank.inspect (checked.targetImages accepted)

/-- A child entry reads the original accepted parallel transfer's exact target face inspection. -/
public theorem inspectTargets_get (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) (child : Fin stage.faceCount) :
    (checked.inspectTargets accepted).get child = inspectTargetFace (checked.transferAt child (accepted child)) :=
  (TargetBank.inspect_get (checked.targetImages accepted) child).trans
    (inspectTargetFace_image (checked.transferAt child (accepted child))).symm

end TransferSurvey
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
