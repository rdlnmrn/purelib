module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.SharedSides
import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The retained outer fan at a mixed ordinary–cap side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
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
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- A native cap side location retains its original annular face and first corner. -/
@[expose] public def OuterSideLocation (caps : Caps saved fine fineRealized)
    (capFamily : Fin caps.counts.count) (capFace : Fin (rowTriangles fineRealized caps capFamily).length)
    (capSide : Fin 3) : Type :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let collar := (saved.2.2.get hole).geometry.collar
  let cap := caps.get hole
  {location : Fin.Family.Coordinate collar.count (fun _ => cap.interior + 1) //
    capFace = cap.annularIndex location.1 location.2.castSucc ∧ capSide = 0}

/-- Decode the attained positive cap side inside the retained shared vertex prefix.

The original face decoder recovers the exact fan row, child and side.
Both retained side endpoints must belong to the original ordinary prefix.
-/
public def locateSharedOuterSide (caps : Caps saved fine fineRealized)
    (capFamily : Fin caps.counts.count) (capFace : Fin (rowTriangles fineRealized caps capFamily).length)
    (capSide : Fin 3)
    (startShared : (((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide).start.val
      < fineRealized.vertices.count)
    (finishShared : (((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide).finish.val
      < fineRealized.vertices.count) :
    caps.OuterSideLocation capFamily capFace capSide := by
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let location := PreparedCapAt.sharedEdgePosition
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) cap capFace capSide startShared finishShared
  exact ⟨location.val, cap.annularIndex_of_decode capFace location.val.1 location.val.2.castSucc location.property.1,
    location.property.2⟩

/-- Locate the actual collar row and fan on a cap/ordinary contact.

The given reversed ordinary side puts both cap endpoints in the shared
prefix. The saved decoder reads the original annular face and records
its exact location and directed zero-to-one corner order.
-/
public def locateOuterSide (attached : AttachmentPreparation fineRealized caps)
    (source : Fin attached.assembly.count) (sourceSide : Fin 3)
    (capFamily : Fin caps.counts.count) (capFace : Fin (rowTriangles fineRealized caps capFamily).length)
    (capSide : Fin 3)
    (opposite : VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        ((attached.assembly.triangulation.faces source).edge sourceSide).reverse =
      ((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide) :
    caps.OuterSideLocation capFamily capFace capSide := by
  let native := ((attached.assembly.triangulation.faces source).edge sourceSide).reverse
  let target := ((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide
  have startShared : target.start.val < fineRealized.vertices.count :=
    (congrArg (fun edge : Stokes.OrientedEdge (fineRealized.vertices.count + caps.counts.total) =>
      edge.start.val) opposite) ▸ native.start.isLt
  have finishShared : target.finish.val < fineRealized.vertices.count :=
    (congrArg (fun edge : Stokes.OrientedEdge (fineRealized.vertices.count + caps.counts.total) =>
      edge.finish.val) opposite) ▸ native.finish.isLt
  exact locateSharedOuterSide caps capFamily capFace capSide startShared finishShared

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
