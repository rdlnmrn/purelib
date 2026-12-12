module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Prepared
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed energy of the actual ordinary and branch cap assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Roots
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
open FamilyPreparation (cornerEnergy)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

open Collar.SeparatedBalancedPreparation (FaceQuery)

set_option cleanup.letToHave false in
/-- The complete signed ordinary and branch-cap total with the exact native whole-row charges. -/
@[expose] public def PreparedAttachedEnergy (conclusion : Rational → Rational → Rational → Prop) : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {coordinates : fine.2.val.Coordinates}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold
    ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat} {models : Coordinates.LeafModels
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates inverse current ordinaryStart}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {ordinaryStage capStage floor : Nat}
    (attached : AttachmentPreparation fineRealized caps)
    (ordinary : Coordinates.LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models ordinaryStage)
    (primitives : caps.BranchPrimitives rows capStage) (cornerBanks : caps.CornerBanks)
    (annular : caps.AnnularSecantBanks floor)
    (sampleStage : Nat) (_later : annular.2.val ≤ sampleStage)
    (support envelope : Fin caps.counts.count → Box) (ordinaryFloor : Rational),
    let family := attached.family
    let ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3 :=
      ordinary.cornerValues (meshes := fineRealized.meshes) attached.assembly
    let tables := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    let capValues := fun row face => tables.get row face
    let capAt (row : Fin caps.counts.count) := saved.2.2.get (Fin.cast caps.counts.count_eq row)
    let physical (row : Fin caps.counts.count) := (capAt row).overlaps.cap
    let loss (row : Fin caps.counts.count) :=
      let entry := primitives.get (Fin.cast caps.counts.count_eq row)
      FaceQuery.CornerBank.capCornerLoss (capAt row).geometry entry.primitive.value (support row) (envelope row)
    ∀ (_refines : ∀ row, (support row).Refines (envelope row))
      (_strict : ∀ row, (physical row).box.StrictInterior (support row))
      (_gap : ∀ row, (physical row).radius ≤ Box.Interior.strictBoxGap (physical row).box (support row))
      (_ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face))),
      conclusion ordinaryFloor (sumFin loss)
        (sumFin (fun face => cornerEnergy (family.cornerValues ordinaryValues capValues face)))

/-- The actual attached signed sum retains the ordinary energy floor less the total paid cap loss. -/
@[expose] public def PreparedAttachedEnergyLower : Prop :=
  PreparedAttachedEnergy (fun floor loss signed => floor - loss ≤ signed)

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
