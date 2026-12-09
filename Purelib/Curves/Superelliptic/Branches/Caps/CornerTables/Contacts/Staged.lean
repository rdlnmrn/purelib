module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsStaged.Bound
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Pay an attached cap contact at its materialized staged corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos quarterRadius_scale_mono)
open Purelib.Riemann.Normalization
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {modelStage stage : Nat}

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Discharge the original finite contact cases at the common staged source scale. -/
public theorem attached_contact_mismatch_quarter :
    StagedContactBound (caps := caps) (rows := rows) (modelStage := modelStage) (stage := stage) := by
  intro attached coordinates retained savedPolynomial constants ceiling inverse
    current ordinaryStart models internal exterior unit paid ordinary ordered primitives corners payments floor
    tables read scale ordinaryLe capLe family ordinaryValues values contact cyclic mixed
  rcases Nat.lt_or_ge contact.left.source.val attached.1.count with first | first
  · rcases Nat.lt_or_ge contact.right.source.val attached.1.count with last | last
    · have injective : Function.Injective (Fin.castAdd caps.counts.total :
          Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total)) :=
        fun _ _ equal => Fin.ext (congrArg
          (fun index : Fin (fineRealized.vertices.count + caps.counts.total) => index.val) equal)
      have bounded : contact.mismatch values ≤ quarterRadius unit.scale stage :=
        ordinary.attachedOrdinary_contact_mismatch_quarter unit attached.1 ordered injective family
          (rowIndexed fineRealized caps) (fun row face => tables.get row face) contact first last cyclic
      exact bounded.trans (quarterRadius_scale_mono ordinaryLe stage)
    · exact mixed (.inl ⟨first, last⟩)
  · rcases Nat.lt_or_ge contact.right.source.val attached.1.count with last | last
    · exact mixed (.inr ⟨last, first⟩)
    · have bounded : contact.mismatch values ≤ quarterRadius 1 stage :=
        attached_cap_contact_mismatch_le_at attached payments ordinaryValues floor
          (quarterRadius_pos (by decide) stage) tables read contact first last cyclic
      exact bounded.trans (quarterRadius_scale_mono capLe stage)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
