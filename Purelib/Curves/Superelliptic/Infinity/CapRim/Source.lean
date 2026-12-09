module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement

/-! # Original paid source coordinates of a retained fine rim position -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (descendants)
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

/-- The framed owner and its ordinary mesh and vertex realization. -/
private abbrev Ordinary :=
  (frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base) ×
    (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes

set_option genInjectivity false in
/-- The original signed sources with the boundary data on which they depend. -/
private structure OrdinarySources (ordinary : Ordinary (neighborhoods := neighborhoods) (higher := higher)) where
  /-- The side classifications on the ordinary vertex realization. -/
  sides : BoundaryGrid.Sides ordinary.2.2
  /-- The incidence assembly on the ordinary vertex realization. -/
  assembly : BoundaryGrid.Assembly ordinary.2.2
  /-- The boundary preparation built from the retained sides and assembly. -/
  boundary : BoundaryGrid.Boundary sides assembly
  /-- The signed source word built on the retained boundary and frame. -/
  sources : BoundaryGrid.Sources ordinary.1.2 boundary

/-- The same source table transported across the framed ordinary realization. -/
private def transportSources {before after : Ordinary (neighborhoods := neighborhoods) (higher := higher)}
    (sources : OrdinarySources before) (same : before = after) : OrdinarySources after :=
  Eq.ndrec (motive := fun owner => OrdinarySources owner) sources same

/-- Transport preserves the width of the original ordered source table. -/
private theorem transportSources_length {before after : Ordinary (neighborhoods := neighborhoods) (higher := higher)}
    (sources : OrdinarySources before) (same : before = after) :
    (transportSources sources same).sources.positions.length = sources.sources.positions.length := by
  cases same
  rfl

/-- The same transported source word retains all original signed coordinate keys. -/
private theorem transportSources_keys {before after : Ordinary (neighborhoods := neighborhoods) (higher := higher)}
    (sources : OrdinarySources before) (same : before = after) :
    (transportSources sources same).sources.keys = sources.sources.keys := by
  cases same
  rfl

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

/-- Decode the exact paid coarse source and certify its native fine index layout. -/
public def rimChildSourceCertificate (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      let Owner := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes
      (⟨⟨grid.source, grid.framed⟩, ⟨grid.meshes, grid.realized⟩⟩ : Sigma Owner) =
        ⟨⟨source, domains.val⟩, ⟨prepared, realized⟩⟩)
    (fineSource : Fin attached.2.1.positions.length) :
    {child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) //
      attached.2.1.positions.length = 2 ^ fine.1 * grid.sources.positions.length ∧
        2 ^ fine.1 * child.1.val + child.2.val = fineSource.val} :=
  let original : OrdinarySources (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ :
    Ordinary (neighborhoods := neighborhoods) (higher := higher)) :=
    ⟨grid.sides, grid.assembly, grid.boundary, grid.sources⟩
  let sameSources := transportSources original same
  let decoded := FrameSources.refinementCoordinates sameSources.sources attached.2.1 fineSource
  let retagged := transportSources_length original same
  let count := FrameSources.positions_length_refinement (extra := fine.1) sameSources.sources attached.2.1
  let ordinal := FrameSources.refinementCoordinates_ordinal (extra := fine.1)
    sameSources.sources attached.2.1 fineSource
  ⟨⟨Fin.cast retagged decoded.1, decoded.2⟩, ⟨count.trans (congrArg (2 ^ fine.1 * ·) retagged), ordinal⟩⟩

/-- Decode a fine rim source into its actual paid coarse source and ordered child.

The common ordinary realization transports the original signed coarse
source table to the capped frame. Its retained refinement coordinates
recover the exact original coarse row and dyadic child without a search.
-/
@[expose] public def rimChildSource (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      let Owner := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes
      (⟨⟨grid.source, grid.framed⟩, ⟨grid.meshes, grid.realized⟩⟩ : Sigma Owner) =
        ⟨⟨source, domains.val⟩, ⟨prepared, realized⟩⟩)
    (fineSource : Fin attached.2.1.positions.length) : Fin grid.sources.positions.length × Fin (2 ^ fine.1) :=
  (rimChildSourceCertificate grid same (attached := attached) fineSource).val

/-- The installed fine signed frame is the exact ordered descendant word of the paid coarse frame. -/
public theorem rimSource_keys
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      let Owner := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes
      (⟨⟨grid.source, grid.framed⟩, ⟨grid.meshes, grid.realized⟩⟩ : Sigma Owner) =
        ⟨⟨source, domains.val⟩, ⟨prepared, realized⟩⟩)
    (attached : FrameAttachment fineRealized caps) :
    attached.2.1.keys = grid.sources.keys.flatMap (descendants fine.1) := by
  let original : OrdinarySources (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ :
    Ordinary (neighborhoods := neighborhoods) (higher := higher)) :=
    ⟨grid.sides, grid.assembly, grid.boundary, grid.sources⟩
  let sourceTable := (transportSources original same).sources
  have aligned := FrameSources.keys_refinement sourceTable attached.2.1
  have read : sourceTable.keys = grid.sources.keys := transportSources_keys original same
  exact aligned.trans (congrArg (fun keys => keys.flatMap (descendants fine.1)) read)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
