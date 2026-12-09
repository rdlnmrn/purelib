module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Energy
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Family

/-! # Signed loss of the actual attached cap suffix -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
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

variable {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Sum the paid signed bounds over the complete original attached cap suffix.

The exact family decoder chooses each native cap row and face. Original
ordinary faces and the stationary corner samples keep their existing
attachment positions, while each appended face uses the allowance of
its own selected support.
-/
public theorem attached_cap_energy_lower_on_support (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (sampleStage : Nat)
    (support envelope : Fin caps.counts.count → Box) (refines : ∀ row, (support row).Refines (envelope row))
    (loss : Fin caps.counts.count → Fraction.Rational) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let physical (row : Fin caps.counts.count) :=
      (saved.2.2.get (Fin.cast caps.counts.count_eq row)).overlaps.cap
    let primitive (row : Fin caps.counts.count) :=
      (primitives.get (Fin.cast caps.counts.count_eq row)).primitive
    let position (index : Fin family.total) :=
      Fin.Family.decode caps.counts.count family.sizes (Fin.cast family.total_eq index)
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    let area (index : Fin family.total) :=
      let included := Fin.cast family.length_eq (Fin.natAdd attached.assembly.count index)
      let corners := family.cornerValues ordinaryValues (fun row face => values.get row face) included
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
        (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))
    (∀ row, (physical row).box.StrictInterior (support row)) →
    (∀ row, (physical row).radius ≤ Box.Interior.strictBoxGap (physical row).box (support row)) →
    (∀ row, Dense.Gaussian.Bounds.Box.denseLipschitzBound (primitive row).value (envelope row) *
      (support row).diagonalSq ≤ loss row) →
    -sumFin (fun index => loss (position index).1) ≤ sumFin area := by
  intro family physical primitive position values area strict gap budget
  let charged := fun index : Fin family.total => loss (position index).1
  apply (sumFin_neg charged).symm.le.trans
  apply sumFin_mono
  intro index
  let pos := position index
  let face := Fin.cast (family.size_eq pos.1) pos.2
  have localIndex : Fin.cast (family.size_eq pos.1).symm face = pos.2 := Fin.ext rfl
  let included := Fin.cast family.length_eq (Fin.natAdd attached.assembly.count index)
  have nativeIndex : FamilyPreparation.capIndex attached.assembly.count caps.counts.count family pos.1
      (Fin.cast (family.size_eq pos.1).symm face) = included := by
    rw [localIndex]
    unfold FamilyPreparation.capIndex
    have encoded : Fin.Family.encode caps.counts.count family.sizes ⟨pos.1, pos.2⟩ =
        Fin.cast family.total_eq index := Fin.Family.encode_decode _ _ _
    change Fin.cast family.length_eq (Fin.natAdd attached.assembly.count
      (Fin.cast family.total_eq.symm (Fin.Family.encode caps.counts.count family.sizes ⟨pos.1, pos.2⟩))) = included
    rw [encoded]
    exact Fin.ext rfl
  have exactBound := attached_face_energy_lower_on_support attached primitives cornerBanks ordinaryValues sampleStage
    pos.1 face (refines pos.1) (loss pos.1) (strict pos.1) (gap pos.1) (budget pos.1)
  let capValues := fun row face => values.get row face
  let energy (corners : PrimitiveValues 3) :=
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))
  change -loss pos.1 ≤ energy (family.cornerValues ordinaryValues capValues
    (FamilyPreparation.capIndex attached.assembly.count caps.counts.count family pos.1
      (Fin.cast (family.size_eq pos.1).symm face))) at exactBound
  exact exactBound.trans_eq (congrArg (fun face => energy (family.cornerValues ordinaryValues capValues face))
    nativeIndex)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
