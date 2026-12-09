module

import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.ActiveEuler
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Active
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.PuncturedEuler
import Purelib.Curves.Superelliptic.Branches.Punctures.BranchIndices
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Geometry.Rational.Box.Basic

/-! # Absolute Euler characteristic of the retained compact capped frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence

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

/-- The compact capped frame has the absolute Euler count of its original finite branch disks.

The original fine host and retained frame words identify the punctured
base Euler characteristic. The same saved cap family adds one per original
branch, and compaction uses the attachment's own bounded anchor face.
-/
public theorem compact_eulerCharacteristic_eq_degree (attached : FrameAttachment fineRealized caps) :
    let active := attached.prepareActiveIncidence attached.anchorFace
    active.2.2.2.val.eulerCharacteristic =
      (sheets : Int) * (1 - (curve.polynomial.natDegree : Int)) + (curve.polynomial.natDegree : Int) := by
  have base := baseEulerCharacteristic_eq (prepared := attached.1.val.boundary) caps.boundaries attached.2.1
  have holes := congrArg Int.ofNat prepared.faces.holes_length_eq_degree
  have punctured := base.trans (congrArg (fun count : Int => 1 - count) holes)
  exact attached.compact_eulerCharacteristic_eq_base.trans (congrArg
    (fun value : Int => (sheets : Int) * value + (curve.polynomial.natDegree : Int)) punctured)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
