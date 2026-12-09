module

import Purelib.Curves.Superelliptic.Branches.Perimeter.BottomSources
public import Purelib.Curves.Superelliptic.Branches.Perimeter
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
import Purelib.Curves.Superelliptic.Branches.Mesh.OccurrenceHosts
public import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Power.Grid.EdgeBank

/-! # The native ordinary cofaces of the original signed bottom leg -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid.Walks
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Recover the original frame seed from the sheet arriving at the lower-right corner.

The retained grid edge bank takes the inverse of the complete bottom
traversal. The output belongs to that same bank and ends at the original
specified lower-right sheet. Compute it once before reading the native leg.
-/
public def bottomSeed (bottomRight : Fin sheets) :
    let frame := domains.val.frame
    let bottom := frame.axes.horizontal domains.val.bank.ambient.yLower frame.yLower
    {seed : Fin sheets // (prepared.edges.along bottom).forward seed = bottomRight} := by
  let frame := domains.val.frame
  let bottom := frame.axes.horizontal domains.val.bank.ambient.yLower frame.yLower
  let action := prepared.edges.along bottom
  exact ⟨action.backward bottomRight, action.forward_backward bottomRight⟩

/-- The original local incoming sheet and native ordinary coface of a saved fine frame occurrence.

The supplied seed is paid at the same lower-right frame corner. The
original perimeter prefix supplies the local label for this exact source.
The retained ordinary cell's certified incidence supplies its triangle
and both ordered corners, keeping the same indexed signed edge.
-/
@[expose] public def BottomCoface {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (bottomRight : Fin sheets)
    (seed : let frame := domains.val.frame
      let bottom := frame.axes.horizontal domains.val.bank.ambient.yLower frame.yLower
      {sheet : Fin sheets // (prepared.edges.along bottom).forward sheet = bottomRight})
    (source : Fin attached.2.1.positions.length) : Type :=
  let occurrence := attached.2.2.get source
  (sheet : {label : Fin sheets // label = (perimeter.incoming.values source).forward seed.val}) ×
    LiftedWord.HostEntry (fine.2.val.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet.val)

/-- Read the actual native ordinary coface on the paid traversal, without choosing a cell or sheet by coordinates. -/
public def bottomCoface {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (bottomRight : Fin sheets)
    (seed : let frame := domains.val.frame
      let bottom := frame.axes.horizontal domains.val.bank.ambient.yLower frame.yLower
      {sheet : Fin sheets // (prepared.edges.along bottom).forward sheet = bottomRight})
    (source : Fin attached.2.1.positions.length) : BottomCoface perimeter bottomRight seed source := by
  let occurrence := attached.2.2.get source
  let localSheet := (perimeter.incoming.values source).forward seed.val
  let host := Exteriors.Occurrence.prepareHost fine.2.val fineRealized.sewn.1 occurrence localSheet
  exact ⟨⟨localSheet, rfl⟩, host⟩

/-- Prepare the original native ordinary hosts across the entire positive bottom leg.

One inverse bottom action supplies the frame seed. Each native child
reads its exact original signed frame occurrence at one cached offset,
uses the retained incoming action there, and stores its original triangle
and ordered corners at that label.
-/
public def prepareBottomLeg {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (bottomRight : Fin sheets)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch)
    (keys : List PreparedBoxBoundary.Edge)
    (keys_eq : keys = path.1.reverse.refinedKeys (prepared.cells.depth + fine.1)) :
    let frame := domains.val.frame
    let bottom := frame.axes.horizontal domains.val.bank.ambient.yLower frame.yLower
    (seed : {sheet : Fin sheets // (prepared.edges.along bottom).forward sheet = bottomRight}) ×
      DependentVector (fun child : Fin keys.length =>
        (source : {index : Fin attached.2.1.positions.length //
          (attached.2.2.get index).key = keys[child.val]'child.isLt}) ×
        BottomCoface perimeter bottomRight seed source.val) := by
  let seed := bottomSeed (prepared := prepared) bottomRight
  let offset := (2 ^ (prepared.cells.depth + fine.1)) * domains.val.bank.grid.xIntervals.length - keys.length
  refine ⟨seed, DependentVector.ofFn (size := keys.length) ?_⟩
  intro child
  let source := attached.bottomSource branch path path_eq keys keys_eq offset rfl child
  let host := bottomCoface perimeter bottomRight seed source.val
  exact ⟨source, host⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
