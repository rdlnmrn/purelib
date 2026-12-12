module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Increment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.MixedView
import Purelib.Geometry.Rational.Affine
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Read the retained fine host increment at its original two corner clocks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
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
open Purelib.Data.Gaussian.Basic (Canonical)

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
/-- The original attached host increment has the two endpoint values of its own retained primitive. -/
public theorem host_primitive_increment
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}
    (assembly : meshes.Incidence) :
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let source := CellMeshes.Refinement.Coordinates.sourceOfHost fine assembly cell host
    let model := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
      (entry.hostPrimitive spatial words primitives)
    source.increment (primitives.cornerValues assembly) =
      model.primitive.value.eval (entry.hostPoint fine spatial words 1) -
        model.primitive.value.eval (entry.hostPoint fine spatial words 0) := by
  intro selected globalPosition cell host source model
  let point := (fine.mesh cell).vertices.coordinate
  have firstRead : entry.hostPoint fine spatial words 0 = point host.edge.start :=
    Affine.line_zero (point host.edge.start) (point host.edge.finish - point host.edge.start)
  have lastRead : entry.hostPoint fine spatial words 1 = point host.edge.finish :=
    Affine.line_one (point host.edge.start) (point host.edge.finish)
  have saved := primitives.host_increment assembly cell host
  exact saved.trans (congrArg₂
    (fun last first : Canonical => model.primitive.value.eval last - model.primitive.value.eval first)
    lastRead.symm firstRead.symm)

set_option cleanup.letToHave false in
/-- The original directed ordinary corners give the reverse cap-clock increment from zero to one. -/
public theorem host_reverse_increment_from_corners
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}
    (assembly : meshes.Incidence) :
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let source := CellMeshes.Refinement.Coordinates.sourceOfHost fine assembly cell host
    source.increment (primitives.cornerValues assembly) = entry.hostReverseIncrement spatial words primitives 0 1 := by
  intro selected globalPosition cell host source
  unfold RefinedEntry.hostReverseIncrement
  rw [show (1 : Fraction.Rational) - 0 = 1 by decide, show (1 : Fraction.Rational) - 1 = 0 by decide]
  exact entry.host_primitive_increment spatial words primitives assembly

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
