module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Parameters.Readings
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Install both named parameter programs at a retained infinity rim address -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Retain the original physical address and one completed pair of named rim programs. -/
@[expose] public def CappedRimParameters.ofPrograms
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    {position : Fin (perimeter.componentWordAt component).length}
    (address : perimeter.FaceAddress (perimeter.decomposition.components.get component) position)
    {seed : Fin sheets} (seedRead : seed = (perimeter.decomposition.components.get component).2.get address.val.1)
    {before after : Fin products.components.components.length} (same : before = after)
    (programs : ChildRimParameters retained before) : CappedRimParameters retained perimeter component position after :=
  ⟨address, ⟨seed, seedRead⟩, Eq.ndrec (motive := fun chart => ChildRimParameters retained chart) programs same⟩

set_option cleanup.letToHave false in
/-- The original endpoint programs read back unchanged through the installed chart transport. -/
@[expose] public def CappedRimParameters.ProgramsUnchanged : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    {position : Fin (perimeter.componentWordAt component).length}
    (address : perimeter.FaceAddress (perimeter.decomposition.components.get component) position)
    {seed : Fin sheets} (seedRead : seed = (perimeter.decomposition.components.get component).2.get address.val.1)
    {before after : Fin products.components.components.length} (same : before = after)
    (programs : ChildRimParameters retained before),
    let result := CappedRimParameters.ofPrograms perimeter component address seedRead same programs
    result.2.2.2.1.val = programs.2.1.val ∧ result.2.2.2.2.val = programs.2.2.val

set_option cleanup.letToHave false in
/-- The installed chart transport preserves both original physical endpoint programs. -/
public theorem CappedRimParameters.ofPrograms_programs : CappedRimParameters.ProgramsUnchanged := by
  intro sheets curve neighborhoods higher products charts coefficients rows start retained source domains prepared
    realized collarStart collarRequest squareAt collars fine fineRealized caps attached perimeter component position
    address seed
    seedRead before after same programs result
  exact ChildRimParameters.programs_after_cast_eq same programs

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
