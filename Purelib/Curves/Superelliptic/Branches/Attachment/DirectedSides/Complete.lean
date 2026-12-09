module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Crossings
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Edges
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Nodup

/-! # Unique directed sides of the finite branch-capped attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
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

/-- Every directed side occurs at most once in the complete saved finite branch-capped attachment.

The original occurrence order is the mapped ordinary block followed by
all saved cap blocks. Ordinary incidence and each actual cap separately
have no repetitions. Distinct caps have disjoint starts, and an
ordinary/cap coincidence would reverse a surviving inward ordinary side.
-/
public theorem edgeOccurrences_nodup (attached : AttachmentPreparation fineRealized caps)
    (coordinates : Refinement.Coordinates fine.2.val) :
    (Stokes.triangleEdgeOccurrences attached.family.attachment.indexed.triangulation.faces).Nodup := by
  let ordinary := attached.assembly.triangulation.faces
  let capFaces (family : Fin caps.counts.count) := (rowIndexed fineRealized caps family).triangulation.faces
  let block (family : Fin caps.counts.count) := Stokes.triangleEdgeOccurrences (capFaces family)
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let mappedSource := (Stokes.triangleEdgeOccurrences ordinary).map (VertexSewing.OrientedEdge.map vertex)
  let allCaps := (List.ofFn block).flatten
  have injective : Function.Injective vertex := fun _ _ same =>
    Fin.ext (congrArg (fun selected : Fin (fineRealized.vertices.count + caps.counts.total) => selected.val) same)
  have ordinaryUnique : mappedSource.Nodup :=
    Nodup.nodup_map_of_injective (VertexSewing.OrientedEdge.map_injective vertex injective)
      (attached.assembly.edgeOccurrences_nodup coordinates)
  have rowUnique (family : Fin caps.counts.count) : (block family).Nodup := by
    let hole := Fin.cast caps.counts.count_eq family
    let row := saved.2.2.get hole
    exact PreparedCapAt.edgeOccurrences_nodup
      (path := row.geometry.retainedPath)
      (polygon := row.geometry.polygon)
      (collar := row.geometry.collar) (caps.get hole) (caps.boundaries.get hole)
  have capUnique : allCaps.Nodup := by
    apply OfFn.Nodup.nodup_flatten_ofFn block rowUnique
    intro first last distinct one oneMember other otherMember same
    obtain ⟨firstFace, firstSide, firstRead⟩ :=
      (Stokes.triangleEdgeOccurrences_mem_iff (capFaces first) one).mp oneMember
    obtain ⟨lastFace, lastSide, lastRead⟩ :=
      (Stokes.triangleEdgeOccurrences_mem_iff (capFaces last) other).mp otherMember
    exact row_starts_ne (caps := caps) first last distinct firstFace lastFace firstSide lastSide
      (congrArg Stokes.OrientedEdge.start (firstRead.trans (same.trans lastRead.symm)))
  have different : ∀ left ∈ mappedSource, ∀ right ∈ allCaps, left ≠ right := by
    intro left leftMember right rightMember same
    obtain ⟨native, nativeMember, nativeRead⟩ := Map.mem_map.mp leftMember
    obtain ⟨sourceFace, sourceSide, sourceRead⟩ :=
      (Stokes.triangleEdgeOccurrences_mem_iff ordinary native).mp nativeMember
    have flattened := Flatten.flatten_eq_flatMap (List.ofFn block)
    have listed : right ∈ (List.ofFn block).flatMap id :=
      Eq.mp (congrArg (fun word => right ∈ word) flattened) rightMember
    obtain ⟨word, wordMember, member⟩ := Flatten.mem_flatMap.mp listed
    obtain ⟨family, blockRead⟩ := (OfFn.Basic.mem_ofFn (function := block)).mp wordMember
    have selected : right ∈ block family := Eq.mpr (congrArg (fun row => right ∈ row) blockRead) member
    obtain ⟨capFace, capSide, capRead⟩ :=
      (Stokes.triangleEdgeOccurrences_mem_iff (capFaces family) right).mp selected
    exact ordinary_cap_edges_ne attached coordinates sourceFace sourceSide family capFace capSide
      ((congrArg (VertexSewing.OrientedEdge.map vertex) sourceRead).trans
        (nativeRead.trans (same.trans capRead.symm)))
  have read := attached.family.edgeOccurrences_eq (rowIndexed fineRealized caps)
  exact Eq.mpr (congrArg List.Nodup read) (Nodup.nodup_append ordinaryUnique capUnique different)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
