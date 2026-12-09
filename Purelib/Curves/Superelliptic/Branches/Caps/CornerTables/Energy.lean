module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts

/-! # Signed energy bounds on the original cap primitive corner table -/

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

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- The original ordered cap corner values pay the supplied signed loss on their named support.

The physical cap's original offset certificate gives all three parameter
members. The supplied larger box provides the same primitive polynomial's
slope ceiling, while the named support provides the paid diagonal.
-/
public theorem prepare_face_energy_lower_on_support (primitives : caps.BranchPrimitives rows stage)
    (cornerBanks : caps.CornerBanks) (sampleStage : Nat) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) {support envelope : Box}
    (refines : support.Refines envelope) (loss : Fraction.Rational) :
    let hole := Fin.cast caps.counts.count_eq row
    let physical := (saved.2.2.get hole).overlaps.cap
    let entry := primitives.get hole
    let corners := (preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage).get row face
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    Dense.Gaussian.Bounds.Box.denseLipschitzBound entry.primitive.value envelope * support.diagonalSq ≤ loss →
    -loss ≤ AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)) := by
  intro hole physical entry corners strict gap budget
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let queries := (cornerBanks.get hole).queries geometry cap
  let point := fun corner => FaceQuery.chartParameter geometry cap (queries face corner) sampleStage
  have contained (corner : Fin 3) : support.Contains (point corner) :=
    FaceQuery.chartParameter_inside_support geometry cap (queries face corner) strict gap sampleStage
  have source := prepare_get_at caps primitives cornerBanks sampleStage row face
  have read (corner : Fin 3) : corners corner = entry.primitive.value.eval (point corner) :=
    (congrArg (fun values : PrimitiveValues 3 => values corner) source).trans
      (FaceQuery.cornerValuesAt_get geometry cap (model := entry.model) entry.primitive queries
        sampleStage face corner)
  have lower := AffineTriangle.polynomial_energy_lower_of_span entry.primitive.value envelope
    (refines.contains (contained 0)) (refines.contains (contained 1)) (refines.contains (contained 2))
    (support.normSq_sub_le_diagonalSq (contained 1) (contained 0))
    (support.normSq_sub_le_diagonalSq (contained 2) (contained 0))
  rw [read 0, read 1, read 2]
  exact (Fraction.Order.Arithmetic.neg_le_neg_direct budget).trans lower

set_option cleanup.letToHave false in
/-- The exact embedded occurrence retains the paid loss of its original named cap support.

The attached corner reader keeps the native face index and all three
ordered primitive values from the one prepared corner table.
-/
public theorem attached_face_energy_lower_on_support (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (sampleStage : Nat) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) {support envelope : Box}
    (refines : support.Refines envelope) (loss : Fraction.Rational) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let physical := (saved.2.2.get hole).overlaps.cap
    let entry := primitives.get hole
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    let included := FamilyPreparation.capIndex attached.assembly.count caps.counts.count family row
      (Fin.cast (family.size_eq row).symm face)
    let corners := family.cornerValues ordinaryValues (fun row face => values.get row face) included
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    Dense.Gaussian.Bounds.Box.denseLipschitzBound entry.primitive.value envelope * support.diagonalSq ≤ loss →
    -loss ≤ AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)) := by
  intro family hole physical entry values included corners strict gap budget
  have same : corners = values.get row face :=
    family.cornerValues_cap ordinaryValues (fun row face => values.get row face) row face
  rw [same]
  exact prepare_face_energy_lower_on_support primitives cornerBanks sampleStage row face refines loss strict gap budget

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
