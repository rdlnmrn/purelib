module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Readback
import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Cap
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open
  Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps

/-! Final attachment images read the same saved ordinary or cap query at
its original decoded family occurrence. Both branches retain their own
base and curve programs; no ordinary or cap producer is replayed. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

namespace FaceQuery

/-- Retarget both retained operational comparisons through equal actual image pairs. -/
private def channels_of_image_eq
    (firstOriginal lastOriginal firstSaved lastSaved : CoherentNamed × CoherentNamed)
    (firstSame : firstSaved = firstOriginal) (lastSame : lastSaved = lastOriginal)
    (compared : NamedEquivalent firstOriginal.1.name lastOriginal.1.name ×
      NamedEquivalent firstOriginal.2.name lastOriginal.2.name) :
    NamedEquivalent firstSaved.1.name lastSaved.1.name ×
      NamedEquivalent firstSaved.2.name lastSaved.2.name :=
  ⟨compared.1.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) firstSame.symm)
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) lastSame.symm),
    compared.2.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) firstSame.symm)
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) lastSame.symm)⟩

/-- Zero lies in the closed rational parameter interval. -/
private theorem zero_unit : (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 :=
  ⟨by decide, by decide⟩

/-- One lies in the closed rational parameter interval. -/
private theorem one_unit : (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 :=
  ⟨by decide, by decide⟩

open Collar
open Exteriors.HoleBoundary.Continuations.Lift

/-- Read the original first annular face index from the supplied same saved cap value. -/
private def first_diagonal_index
    {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat}
    {overlaps : Cycle.BranchOverlaps cycle start}
    {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin collar.count) : Fin cap.triangles.length :=
  cap.annularIndex index (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc

/-- Read the original last annular face index from the supplied same saved cap value. -/
private def last_diagonal_index
    {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat}
    {overlaps : Cycle.BranchOverlaps cycle start}
    {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin collar.count) : Fin cap.triangles.length :=
  cap.annularIndex index (Fin.last (cap.interior + 1))

set_option genInjectivity false in
/-- The actual two saved image pairs and both operational comparisons on one cap diagonal.

This exact existing-container view retains values once. It does not index
executable fields by another preparation or construct a new cap/query owner.
-/
structure PreparedDiagonal : Type 1 where
  /-- The same retained first image pair. -/
  firstImage : CoherentNamed × CoherentNamed
  /-- The same retained last image pair. -/
  lastImage : CoherentNamed × CoherentNamed
  /-- Both original retained comparison channels without another preparation. -/
  comparisons :
    NamedEquivalent firstImage.1.name lastImage.1.name ×
      NamedEquivalent firstImage.2.name lastImage.2.name

section PrepareDiagonalValues

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : Cycle.BranchOverlaps cycle start}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- Prepare both image comparisons over the supplied actual original geometry, cap and query values. -/
private def prepare_diagonal_values
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (outer : Fraction.Rational)
    (unit : 0 ≤ outer ∧ outer ≤ 1) (firstImage lastImage : CoherentNamed × CoherentNamed)
    (first : { actual : SeparatedBalancedPreparation.FaceQuery G cap
        (cap.annularIndex index
          (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc)
        outer 1 unit one_unit //
      firstImage = SeparatedBalancedPreparation.FaceQuery.image G cap actual })
    (last : { actual : SeparatedBalancedPreparation.FaceQuery G cap
        (cap.annularIndex index (Fin.last (cap.interior + 1))) outer 0 unit zero_unit //
      lastImage = SeparatedBalancedPreparation.FaceQuery.image G cap actual }) : PreparedDiagonal :=
  let compared := SeparatedBalancedPreparation.FaceQuery.diagonal_image_comparison G cap
    index outer unit first.val last.val
  ⟨firstImage, lastImage, channels_of_image_eq
    (SeparatedBalancedPreparation.FaceQuery.image G cap first.val)
    (SeparatedBalancedPreparation.FaceQuery.image G cap last.val)
    firstImage lastImage first.property last.property compared⟩

end PrepareDiagonalValues

/-- Prepare the actual final-query image pairs and both comparisons at one retained cap diagonal.

The original row geometry and cap are read once as supplied values to the
private core. Both final queries keep their original global occurrences;
no decoder, point, coordinate, image or comparison producer is repeated.
-/
def prepareCapDiagonal
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count)
    (outer : Fraction.Rational) (unit : 0 ≤ outer ∧ outer ≤ 1)
    (first : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row
        (Fin.cast (family.size_eq row).symm ((caps.get (Fin.cast caps.counts.count_eq row)).annularIndex index
          (⟨0, Nat.succ_pos (caps.get (Fin.cast caps.counts.count_eq row)).interior⟩ :
            Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)).castSucc))) outer 1 unit
      (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (last : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row
        (Fin.cast (family.size_eq row).symm ((caps.get (Fin.cast caps.counts.count_eq row)).annularIndex index
          (Fin.last ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1))))) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    : PreparedDiagonal :=
  prepare_diagonal_values
    (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry
    (caps.get (Fin.cast caps.counts.count_eq row)) index outer unit
    (image fineRealized caps coordinates assembly family first)
    (image fineRealized caps coordinates assembly family last)
    (cap_at_index fineRealized caps coordinates assembly family row
      (first_diagonal_index (caps.get (Fin.cast caps.counts.count_eq row)) index)
      outer 1 unit one_unit first)
    (cap_at_index fineRealized caps coordinates assembly family row
      (last_diagonal_index (caps.get (Fin.cast caps.counts.count_eq row)) index)
      outer 0 unit zero_unit last)

/-- Both cached image pairs are the original images of the same supplied final queries.

The supplied result is the already completed preparation. Its defining
identity is a cache readback, and does not ask for image agreement or an
analytic comparison from the caller.
-/
theorem prepared_images
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count)
    (outer : Fraction.Rational) (unit : 0 ≤ outer ∧ outer ≤ 1)
    (first : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row
        (Fin.cast (family.size_eq row).symm ((caps.get (Fin.cast caps.counts.count_eq row)).annularIndex index
          (⟨0, Nat.succ_pos (caps.get (Fin.cast caps.counts.count_eq row)).interior⟩ :
            Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)).castSucc))) outer 1 unit
      (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (last : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row
        (Fin.cast (family.size_eq row).symm ((caps.get (Fin.cast caps.counts.count_eq row)).annularIndex index
          (Fin.last ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1))))) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (result : PreparedDiagonal)
    (same : result = prepareCapDiagonal fineRealized caps coordinates assembly family row index outer unit first last) :
    PreparedDiagonal.firstImage result = image fineRealized caps coordinates assembly family first ∧
      PreparedDiagonal.lastImage result = image fineRealized caps coordinates assembly family last := by
  cases same
  constructor
  · rfl
  · rfl

end FaceQuery

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
