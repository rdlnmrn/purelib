module

import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Coarse
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity
import Purelib.Data.Fin.Sum

/-! # Root paths for every original face of the finite branch-capped attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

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

/-- The first saved cap family exists because the original curve has a branch hole. -/
private def firstCap : Fin caps.counts.count :=
  ⟨0, caps.counts.count_eq.symm ▸ prepared.faces.holes_positive⟩

/-- The original filled collar has an actual first face, witnessed by its exact face count. -/
private theorem cap_nonempty (capFamily : Fin caps.counts.count) :
    0 < (rowTriangles fineRealized caps capFamily).length := by
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let collar := row.geometry.collar
  have length := PreparedCapAt.triangles_length
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := collar) cap
  exact length.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ (collar.count - 3))
    (Nat.le_add_left (collar.count - 3 + 1) (Fin.Family.total collar.count (fun _ => cap.interior + 2)))

/-- The ordinary incidence re-encodes an original face from its actual cell and local triangle index. -/
private theorem encode_local (attached : AttachmentPreparation fineRealized caps)
    (index : Fin attached.assembly.count) :
    attached.assembly.encode (attached.assembly.decode index).1 (attached.assembly.localIndex index) = index := by
  let assembly := attached.assembly
  let native := Fin.cast assembly.count_eq index
  let decoded := assembly.decode index
  have restored : Fin.cast (assembly.sizes_eq decoded.1).symm (assembly.localIndex index) = decoded.2 := Fin.ext rfl
  have familyRead :=
    (congrArg (fun localIndex => Fin.Family.encode prepared.faces.regulars.length
      (Exteriors.Sewing.Vertices.Meshes.sizeAt assembly.sizes) ⟨decoded.1, localIndex⟩) restored).trans
      (Fin.Family.encode_decode prepared.faces.regulars.length
        (Exteriors.Sewing.Vertices.Meshes.sizeAt assembly.sizes) native)
  exact (congrArg (Fin.cast assembly.count_eq.symm) familyRead).trans (Fin.ext rfl)

/-- Use the first actual face of the first retained cap as a root of the same attached face bank. -/
public def dualRoot (attached : AttachmentPreparation fineRealized caps) :
    Fin attached.family.attachment.triangles.length :=
  let family := attached.family
  let seed := firstCap (caps := caps)
  let face : Fin (rowTriangles fineRealized caps seed).length := ⟨0, cap_nonempty seed⟩
  FamilyPreparation.capIndex attached.assembly.count caps.counts.count family seed
    (Fin.cast (family.size_eq seed).symm face)

/-- Every retained face of the finite branch-capped attachment is reached from its actual cap root.

The original clear grid and retained ordinary/branch classification
supply the coarse routes. Exact ordinary and cap index readbacks exhaust
the existing attachment without collapsing equal-valued face occurrences.
-/
public theorem dual_paths (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (internal : coordinates.InternalContacts)
    (locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates)
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations) :
    ∀ target,
      Nonempty (DualWalk attached.family.attachment.indexed.triangulation.faces (dualRoot attached) target) := by
  let assembly := attached.assembly
  let family := attached.family
  let root := dualRoot attached
  let Reaches (index : Fin family.attachment.triangles.length) :=
    Nonempty (DualWalk family.attachment.indexed.triangulation.faces root index)
  let seed := firstCap (caps := caps)
  let first : Fin (rowTriangles fineRealized caps seed).length := ⟨0, cap_nonempty seed⟩
  have initial : ReachesCap attached root seed := capDual attached seed first
  have reached := reaches_of_cap attached coordinates internal locations contacts root seed initial
  have inOrdinary (index : Fin assembly.count) : Reaches
      (Fin.cast family.length_eq (Fin.castAdd family.total index)) := by
    let cell := (assembly.decode index).1
    let mesh := fine.2.val.mesh cell
    let saved := coordinates.get cell
    let localIndex := assembly.localIndex index
    let position := Mesh.Coordinates.decode mesh saved localIndex
    have localRead := Mesh.Coordinates.encode_decode mesh saved localIndex
    have original : assembly.encode cell (Mesh.Coordinates.encode mesh saved position) = index :=
      (congrArg (assembly.encode cell) localRead).trans (encode_local attached index)
    let embed := FamilyPreparation.sourceIndex assembly.count caps.counts.count family
    exact Eq.mp (congrArg (fun original => Reaches (embed original)) original) (reached.1 cell position)
  have inCap (index : Fin family.total) : Reaches
      (Fin.cast family.length_eq (Fin.natAdd assembly.count index)) := by
    let native := Fin.cast family.total_eq index
    let decoded := Fin.Family.decode caps.counts.count family.sizes native
    let localIndex := Fin.cast (family.size_eq decoded.1) decoded.2
    have packed : Fin.cast (family.size_eq decoded.1).symm localIndex = decoded.2 := Fin.ext rfl
    have code := (congrArg (fun localIndex => Fin.Family.encode caps.counts.count family.sizes
        ⟨decoded.1, localIndex⟩) packed).trans
      (Fin.Family.encode_decode caps.counts.count family.sizes native)
    have read : FamilyPreparation.capIndex assembly.count caps.counts.count family decoded.1
        (Fin.cast (family.size_eq decoded.1).symm localIndex) =
        Fin.cast family.length_eq (Fin.natAdd assembly.count index) :=
      congrArg (fun position => Fin.cast family.length_eq (Fin.natAdd assembly.count position))
        ((congrArg (Fin.cast family.total_eq.symm) code).trans (Fin.ext rfl))
    exact Eq.mp (congrArg Reaches read) (reached.2 decoded.1 localIndex)
  intro target
  let inputs := Fin.cast family.length_eq.symm target
  have paths := Fin.addCasesDependent (motive := fun index => Reaches (Fin.cast family.length_eq index))
    inOrdinary inCap inputs
  have actual : Fin.cast family.length_eq inputs = target := Fin.ext rfl
  exact actual ▸ paths

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
