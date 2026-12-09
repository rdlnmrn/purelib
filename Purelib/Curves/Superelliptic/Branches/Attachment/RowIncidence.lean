module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.VertexIncidence.Appended
import Purelib.Data.Fin.Family
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Actual face incidence of appended branch-cap labels -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (PreparedCapAt)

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

/-- Coordinates with the same original block and value are equal. -/
private theorem coordinate_eq {count : Nat} {sizes : Nat → Nat}
    (left right : Fin.Family.Coordinate count sizes)
    (block : left.1 = right.1) (value : left.2.val = right.2.val) : left = right := by
  obtain ⟨first, source⟩ := left
  obtain ⟨last, target⟩ := right
  change first = last at block
  cases block
  exact congrArg (Sigma.mk first) (Fin.ext value)

/-- The original row's appended coordinate starts a face of that same saved cap row. -/
theorem appended_row_face (owner : Fin caps.counts.count) (offset : Fin (caps.counts.sizes owner.val)) :
    ∃ face : Fin (rowTriangles fineRealized caps owner).length,
      (((rowIndexed fineRealized caps owner).faces face).edge 2).start =
        Fin.cast (congrArg (Nat.add fineRealized.vertices.count) caps.counts.total_eq.symm)
          (Fin.natAdd fineRealized.vertices.count
            (Fin.Family.encode caps.counts.count caps.counts.sizes ⟨owner, offset⟩)) := by
  let counts := caps.counts
  let hole := Fin.cast counts.count_eq owner
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let capBlock := Fin.cast counts.count_eq.symm hole
  have blockRead : capBlock = owner := Fin.ext rfl
  have sizeRead : counts.sizes owner.val = geometry.collar.count :=
    (congrArg (fun block : Fin counts.count => counts.sizes block.val) blockRead).symm.trans
      (counts.size_eq hole)
  let inner := Fin.cast sizeRead offset
  have corner := PreparedCapAt.appended_label_starts_face (path := geometry.retainedPath)
    (polygon := geometry.polygon) (collar := geometry.collar) cap inner
  let code : Fin.Family.Coordinate counts.count counts.sizes :=
    ⟨capBlock, Fin.cast (counts.size_eq hole).symm inner⟩
  have codeRead : code = ⟨owner, offset⟩ := coordinate_eq code ⟨owner, offset⟩ blockRead rfl
  have read := congrArg (fun code =>
    Fin.cast (congrArg (Nat.add fineRealized.vertices.count) counts.total_eq.symm)
      (Fin.natAdd fineRealized.vertices.count (Fin.Family.encode counts.count counts.sizes code))) codeRead
  let first : Fin (cap.interior + 1) := ⟨0, Nat.succ_pos cap.interior⟩
  let face : Fin (rowTriangles fineRealized caps owner).length :=
    PreparedCapAt.annularIndex (path := geometry.retainedPath)
      (polygon := geometry.polygon) (collar := geometry.collar)
      cap inner first.castSucc
  exact ⟨face, corner.trans read⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
