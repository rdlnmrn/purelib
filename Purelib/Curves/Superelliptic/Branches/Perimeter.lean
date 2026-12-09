module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent

/-! # Original signed lifts of the retained fine capped perimeter -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The fine perimeter's original signed words, prefix actions and all initial-sheet lifts.

The face table and all word indices refer to this specific residual frame.
The native prefix table acts on its preloaded signed occurrences, and every
sheet word reads those same occurrences at the retained incoming labels.
-/
@[expose] def Perimeter (attached : FrameAttachment fineRealized caps) : Type _ :=
  let sources := attached.2.1
  let width := 2 ^ (prepared.cells.depth + fine.1)
  (regulars : DependentVector (fun row : Fin sources.entries.length =>
    {face : Fin prepared.faces.regulars.length //
      (prepared.faces.regularAt face).cell = (sources.entries[row.val]'row.isLt).1})) ×
  (words : DependentVector (fun row => sources.Word width rfl row (regulars.get row))) ×
  ((actions : sources.Actions regulars) ×
    (prefixes : FrameSources.Prefixes actions) ×
    (native : DependentVector (fun row => (words.get row).Prefixes)) ×
    (incoming : FrameSources.Incoming words prefixes native) ×
    FrameSources.SheetWords attached.2.2 incoming.values)

namespace Perimeter

variable {attached : FrameAttachment fineRealized caps}

/-- Read the retained ordinary-face indices matching each coarse exterior frame side. -/
@[expose] def regulars (perimeter : attached.Perimeter) :
    DependentVector (fun row : Fin attached.2.1.entries.length =>
      {face : Fin prepared.faces.regulars.length //
        (prepared.faces.regularAt face).cell = (attached.2.1.entries[row.val]'row.isLt).1}) :=
  perimeter.1

/-- Read the retained fine signed words along each coarse exterior frame side. -/
@[expose] def words (perimeter : attached.Perimeter) :
    DependentVector (fun row => attached.2.1.Word (2 ^ (prepared.cells.depth + fine.1)) rfl row
      (perimeter.regulars.get row)) :=
  perimeter.2.1

/-- Read the retained coarse-side sheet actions across the exterior frame. -/
@[expose] def actions (perimeter : attached.Perimeter) : attached.2.1.Actions perimeter.regulars :=
  perimeter.2.2.1

/-- Read the retained prefix table of coarse-side sheet actions. -/
@[expose] def prefixes (perimeter : attached.Perimeter) : FrameSources.Prefixes perimeter.actions :=
  perimeter.2.2.2.1

/-- Read the retained native prefix tables within each coarse exterior side word. -/
@[expose] def native (perimeter : attached.Perimeter) :
    DependentVector (fun row => (perimeter.words.get row).Prefixes) :=
  perimeter.2.2.2.2.1

/-- Read the retained incoming sheet labels across all native frame occurrences. -/
@[expose] def incoming (perimeter : attached.Perimeter) :
    FrameSources.Incoming perimeter.words perimeter.prefixes perimeter.native :=
  perimeter.2.2.2.2.2.1

/-- Read the retained initial-sheet lifted perimeter words on the preloaded occurrences. -/
@[expose] def sheetWords (perimeter : attached.Perimeter) :
    FrameSources.SheetWords attached.2.2 perimeter.incoming.values :=
  perimeter.2.2.2.2.2.2

end Perimeter

/-- Prepare the physical lifts once on the actual residual source and occurrence banks. -/
def preparePerimeter (attached : FrameAttachment fineRealized caps) : attached.Perimeter :=
  let sources := attached.2.1
  let regulars := sources.prepareSides
  let width := 2 ^ (prepared.cells.depth + fine.1)
  let words := sources.prepareWords width rfl regulars
  let actions := sources.prepareActions regulars
  let prefixes := actions.preparePrefixes
  let native := FrameSources.prepareNative words
  let incoming := FrameSources.prepareIncoming words prefixes native
  let sheetWords := FrameSources.prepareSheetWords attached.2.2 incoming.values
  ⟨regulars, words, actions, prefixes, native, incoming, sheetWords⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
