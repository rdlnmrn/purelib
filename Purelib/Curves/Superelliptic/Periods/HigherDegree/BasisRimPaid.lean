module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # Decoupled infinity-rim endpoint observation bound from `prepareRimObservationStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

/-- Pure scalar transport of a `quarterRadius ... ≤ (rimEndpointTarget ...).val` bound. -/
private theorem rimEnd_transport {a b c d : Rational} (h1 : a = b) (h2 : c = d) (h : b ≤ d) : a ≤ c :=
  h1.symm ▸ h2.symm ▸ h

set_option cleanup.letToHave false in
/-- Every rim endpoint of a prepared disk bank satisfies `rimEndpointTarget` at any stage `≥ prepareRimObservationStage`
(zero `LeafModels`/`LeafPrimitives`/`RimPaid` binders). -/
public theorem basis_rimEnd_paid {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩)
    {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
    (diskObs diskModel : Nat)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (diskObsGe : prepareRimObservationStage (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter (Subdivision.dyadicEdges fine.1 .first .last) rfl rows diskModel allowance allowancePos ≤ diskObs)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (chartEq : ∀ c, chart c = (attachedComponentBijection payments sameMesh perimeter).val.forward c)
    (rim : (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      ChartParameter (prepareReciprocals charts rows 3) (chart c))
    (rimEq : ∀ c p, (rim c p).val =
      (cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
        perimeter c p (Subdivision.dyadicEdges fine.1 .first .last) rfl).2.2.2.1.val)
    (diskBank : DependentVector fun c =>
      (prepareReciprocals charts rows 3).DiskRimPreparation (chart c) (closed.1.get c) (rim c) diskObs diskModel)
    (component : Fin perimeter.decomposition.components.length)
    (p : Fin (perimeter.componentWordAt component).length) :
    quarterRadius (rim component p).val.errorScale diskObs ≤
      (rimEndpointTarget (denseLipschitzBound (diskBank.get component).2.2.1.1.val.primitive.value
        ((prepareReciprocals charts rows 3).seed (chart component)).domain) allowance allowancePos).val :=
  let intervals := Subdivision.dyadicEdges fine.1 .first .last
  let hObsPaid := rimObservationStage_paid (sourceFloor := 7) payments sameOrdinary sameMesh perimeter intervals rfl
    rows diskModel allowance allowancePos diskObs diskObsGe
  let hPrim := congrArg
    (fun m : (prepareReciprocals charts rows 3).Mixed (chart component) diskModel =>
      denseLipschitzBound m.primitive.value ((prepareReciprocals charts rows 3).seed (chart component)).domain)
    (diskBank.get component).2.2.1.1.property
  let hLipEq := hPrim.trans (congrArg (rimDiskLipschitz charts rows diskModel) (chartEq component))
  let hTargEq := congrArg (fun l => (rimEndpointTarget l allowance allowancePos).val) hLipEq
  rimEnd_transport (congrArg (fun g => quarterRadius g.errorScale diskObs) (rimEq component p)) hTargEq
    (hObsPaid component p)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
