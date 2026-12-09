module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Lower
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Support and positive orientation of the original inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

/-- Closed statement that each original inner filling triangle stays oriented within its supporting span. -/
@[expose] public def InnerFillingOrientedSpanStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {support envelope : Box} (_strict : overlaps.cap.box.StrictInterior support)
    (_supportGap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (_refines : support.Refines envelope) (long : Fraction.Rational) (_diagonal : support.diagonalSq ≤ long ^ 2)
    (face : Fin (G.collar.count - 3 + 1)),
    let polygon := G.polygon
    let collar := G.collar
    let filled := cap.subdivisionTail.fillingTail.inner.2
    let coordinate := Collar.vertex polygon collar
    let native := (InnerFilling.inCollar polygon collar filled).faces face
    AffineTriangle.OrientedTriangleSpan envelope (coordinate native.first) (coordinate native.second)
      (coordinate native.third) long

set_option cleanup.letToHave false in
/-- Each original inner filling triangle stays oriented and within its named supporting span.

The exact original inner label embedding supplies the three support
members and pairwise span bounds. Its native positive area remains
in the same orientation.
-/
public theorem innerFilling_oriented_span : InnerFillingOrientedSpanStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap support envelope strict
    supportGap refines long diagonal face polygon collar filled coordinate native
  have indexedInside (index : Fin polygon.joinedReadings.length) :
      envelope.Contains (coordinate (IndexedQuadrilaterals.innerIndex index)) :=
    (congrArg envelope.Contains (Collar.vertex_inner polygon collar index)).mpr
      (refines.contains (G.inner_vertex_in_support strict supportGap index))
  let source := filled.val.1.val.faces face
  have mapped : native = VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex source :=
    InnerFilling.inCollar_faces polygon collar filled face
  have supported (index : Fin polygon.joinedReadings.length) : support.Contains (collar.inner index) :=
    G.inner_vertex_in_support strict supportGap index
  have longSpan (a b : Fin polygon.joinedReadings.length) :
      normSq (coordinate (IndexedQuadrilaterals.innerIndex a) - coordinate (IndexedQuadrilaterals.innerIndex b)) ≤
        long ^ 2 :=
    (congrArg₂ (fun a b => normSq (a - b)) (Collar.vertex_inner polygon collar a)
      (Collar.vertex_inner polygon collar b)).trans_le
        ((support.normSq_sub_le_diagonalSq (supported a) (supported b)).trans diagonal)
  have positive : 0 < coordinateTriangleArea
      (coordinate native.first) (coordinate native.second) (coordinate native.third) :=
    Field.div_pos_direct (InnerFilling.inCollar_positive polygon collar filled face) (by decide)
  rw [mapped] at positive ⊢
  exact ⟨⟨indexedInside source.first, longSpan source.second source.first⟩,
    ⟨indexedInside source.second, longSpan source.third source.second⟩,
    ⟨indexedInside source.third, longSpan source.first source.third⟩, positive.le⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
