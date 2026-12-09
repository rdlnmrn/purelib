module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.ChartDomains
public import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.PaidDepth
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Source words paid at the actual branch collar refinement depth -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (Framed LiftedMeshes)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ChartRealization

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

private theorem chartRealizationType_eq
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Source neighborhoods higher} (domains : Framed.ChartDomains source)
    (same : (⟨saved.source, saved.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
      ⟨source, domains.val⟩) :
    ((meshes : Meshes saved.framed) × Realized meshes) = ((meshes : Meshes domains.val) × Realized meshes) :=
  congrArg (fun frame : (base : Source neighborhoods higher) × Framing base =>
    (meshes : Meshes frame.2) × Realized meshes) same

/-- Read the exact ordinary realization of the saved frame under its retained chart domains.

The equality of the full framed owners transports the original mesh and
its dependent vertex bank together. Collar preparation therefore starts
from the same mesh and vertices used to prepare the original frame.
-/
public def chartRealization
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Source neighborhoods higher} (domains : Framed.ChartDomains source)
    (same : (⟨saved.source, saved.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
      ⟨source, domains.val⟩) :
    (meshes : Meshes domains.val) × Realized meshes :=
  Eq.mp (chartRealizationType_eq saved domains same) ⟨saved.meshes, saved.realized⟩

/-- The chart view retains the complete original ordinary mesh and its vertex bank. -/
public theorem chartRealization_original
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Source neighborhoods higher} (domains : Framed.ChartDomains source)
    (same : (⟨saved.source, saved.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
      ⟨source, domains.val⟩) :
    HEq (chartRealization saved domains same)
      (⟨saved.meshes, saved.realized⟩ : (meshes : Meshes saved.framed) × Realized meshes) :=
  cast_heq _ _

/-- The chart and coarse sides read one owner-indexed ordinary realization.

This equality retains the original framed owner, ordinary mesh and
vertex preparation together. It transports dependent signed occurrences
and refined cell readings with the data they actually index.
-/
public theorem chartRealization_owner_eq
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Source neighborhoods higher} (domains : Framed.ChartDomains source)
    (same : (⟨saved.source, saved.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
      ⟨source, domains.val⟩) :
    let Ordinary := fun owner : (base : Source neighborhoods higher) × Framing base =>
      (meshes : Meshes owner.2) × Realized meshes
    (⟨⟨saved.source, saved.framed⟩, ⟨saved.meshes, saved.realized⟩⟩ : Sigma Ordinary) =
      ⟨⟨source, domains.val⟩, chartRealization saved domains same⟩ :=
  Sigma.ext same (chartRealization_original saved domains same).symm

end ChartRealization

namespace SourcePayments.Radial

open ComponentSampling (PaidVertices)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation
  (Collars prepareRefinedVertices)

variable {sheets : Nat} {input : CoprimeCurve sheets} {anchor : Fin sheets}
  {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
  {coefficients : GaussianVector input.toCurve.differentialDimension}
  {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
  {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
  {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
  {movementFloor frameRequest : Nat}

/-- The actual chart collar refinement and paid original source word.

The fine realization is on the same ordinary cells as the original
frame. The coarse payment retains its original fibre and endpoint
readbacks at the floor chosen using this actual fine depth.
-/
@[expose] public def ChartOrbitCollarPayments
    (orbit : OwnerCorrespondence.OrbitFrame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest)
    {source : BoundaryGrid.Source neighborhoodBank higherDegree} (domains : Framed.ChartDomains source)
    (same :
      let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
      (⟨frame.1.source, frame.1.framed⟩ :
        (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
          ⟨source, domains.val⟩)
    (sourceFloor collarStart : Nat) (collarRequest : Rational) : Type _ :=
    let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
    let ordinary := chartRealization frame.1 domains same
    (holes : (collars : Collars (domains := domains) ordinary.2 collarStart collarRequest) ×
      (fine : collars.Refinement) × ordinary.1.VertexPreparation ⟨ordinary.1.cells.depth + fine.1, fine.2.val⟩) ×
    {payments : SourcePayments frame.1 (Nat.max sourceFloor holes.2.1.1) frameRequest //
      payments.bank.original = frame.2.1 ∧ HEq payments.endpoints frame.2.2}

/-- Prepare the same frame's actual refined branch collars before paying its original source words.

The collar bank supplies the extra spatial depth of the common refinement
of the original signed edges. The original source payment runs once at
the maximum of this depth and the requested source floor, with the same
frame fibres and both original endpoint tables.
-/
public def prepareChartOrbitCollarPayments
    (orbit : OwnerCorrespondence.OrbitFrame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest)
    {source : BoundaryGrid.Source neighborhoodBank higherDegree} (domains : Framed.ChartDomains source)
    (same :
      let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
      (⟨frame.1.source, frame.1.framed⟩ :
        (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
          ⟨source, domains.val⟩)
    (sourceFloor collarStart : Nat) (collarRequest : Rational) (positive : 0 < collarRequest) :
    ChartOrbitCollarPayments orbit domains same sourceFloor collarStart collarRequest := by
  let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
  let ordinary := chartRealization frame.1 domains same
  let holes := prepareRefinedVertices domains ordinary.1 ordinary.2 collarStart collarRequest positive
  let floor := Nat.max sourceFloor holes.2.1.1
  let payments := OrbitFrameAnchor.paySources input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor floor frameRequest orbit
  have original := OrbitFrameAnchor.paySources_original input anchor products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor floor frameRequest orbit
  have endpoints := OrbitFrameAnchor.paySources_endpoints input anchor products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor floor frameRequest orbit
  exact ⟨holes, ⟨payments, original, endpoints⟩⟩

/-- The prepared incoming word resolves the actual relative depth of these branch collars.

This is the depth decomposition needed to restrict the paid targets to
each actual fine signed edge. It uses the original source word at the
chosen incoming sheet, with the common refinement and floor from this
single preparation.
-/
public theorem chartOrbitCollarPayments_depth
    (orbit : OwnerCorrespondence.OrbitFrame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest)
    {source : BoundaryGrid.Source neighborhoodBank higherDegree} (domains : Framed.ChartDomains source)
    (same :
      let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
      (⟨frame.1.source, frame.1.framed⟩ :
        (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
          ⟨source, domains.val⟩)
    (sourceFloor collarStart : Nat) (collarRequest : Rational) (positive : 0 < collarRequest)
    (sheet : Fin sheets)
    (position : Fin (OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit).1.sources.positions.length) :
    let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
    let ready := prepareChartOrbitCollarPayments orbit domains same sourceFloor collarStart collarRequest positive
    let payments := ready.2.val
    let spatialDepth := ready.1.2.1.1
    let depth := PaidVertices.depth frame.1.radius payments.branch
      (atIncoming payments payments.incoming sheet position).values
    depth = spatialDepth + (depth - spatialDepth) := by
  let ready := prepareChartOrbitCollarPayments orbit domains same sourceFloor collarStart collarRequest positive
  exact atIncoming_spatialDepth ready.2.val sheet position (Nat.Order.le_max_right sourceFloor ready.1.2.1.1)

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
