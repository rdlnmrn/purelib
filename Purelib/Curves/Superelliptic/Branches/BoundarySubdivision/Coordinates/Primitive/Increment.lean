module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Increment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! The signed ordinary primitive increment for the retained fine subdivision host. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {fineMeshes : fineIdentified.Meshes}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current ordinarySeed : Nat}

variable {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current ordinarySeed}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- Evaluate the signed ordinary source increment on the original subdivided host.

The same paid leaf primitive is applied at the original zero and one host
clocks. The resulting signed increment uses both stored source corners.
-/
public theorem hostSource_increment
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineMeshes)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage) :
    let polynomial := (entry.hostPrimitive spatial words primitives).primitive.value
    (entry.hostSource spatial words assembly).increment (primitives.cornerValues assembly) =
      polynomial.eval (entry.hostPoint fine spatial words 1) -
        polynomial.eval (entry.hostPoint fine spatial words 0) := by
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  let point := (fine.mesh cell).vertices.coordinate
  let polynomial := (entry.hostPrimitive spatial words primitives).primitive.value
  have first : entry.hostPoint fine spatial words 0 = point host.edge.start :=
    Affine.line_zero (point host.edge.start) (point host.edge.finish - point host.edge.start)
  have last : entry.hostPoint fine spatial words 1 = point host.edge.finish :=
    Affine.line_one (point host.edge.start) (point host.edge.finish)
  have increment := primitives.host_increment assembly cell host
  exact increment.trans (congrArg₂ (fun finish start : Canonical =>
    polynomial.eval finish - polynomial.eval start) last.symm first.symm)

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
