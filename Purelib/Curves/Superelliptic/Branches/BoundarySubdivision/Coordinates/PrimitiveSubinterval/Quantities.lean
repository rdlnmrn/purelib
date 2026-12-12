module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.MixedView

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed pullback quantities on one retained fine host -/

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
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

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

open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafPrimitives)

variable
  (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
  (spatial : path.SpatialRefinement (common - path.sampling.depth))
  (words : FineWords path common spatial fine fineExteriors)
  (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)

set_option cleanup.letToHave false in
/-- The saved density bound for this exact fine host's ordinary mixed primitive. -/
@[expose] public def hostDensityNorm : Fraction.Rational :=
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  let position := coordinates.hostPosition cell host
  let saved := (((models.get cell).get position.1).get position.2.1).2.val
  let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
    (entry.hostPrimitive spatial words primitives)
  denseEvalNormBound ordinary.polynomial saved.aligned.domain.2.val

/-- The signed increment of the selected ordinary primitive along the reversed cap clock. -/
@[expose] public def hostReverseIncrement (first last : Fraction.Rational) : Canonical :=
  let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
    (entry.hostPrimitive spatial words primitives)
  ordinary.primitive.value.eval (entry.hostPoint fine spatial words (1 - first)) -
    ordinary.primitive.value.eval (entry.hostPoint fine spatial words (1 - last))

/-- The ordinary primitive's quartic charge for the original fine host's affine displacement. -/
@[expose] public def hostReverseQuartic : Fraction.Rational :=
  let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
    (entry.hostPrimitive spatial words primitives)
  let targetScale := normSq (entry.hostPoint fine spatial words 1 - entry.hostPoint fine spatial words 0)
  8 * ordinary.primitive.remainderBound * targetScale ^ 2

/-- The retained ordinary density bound is nonnegative at the actual native host. -/
public theorem hostDensityNorm_nonnegative (ordered : sources.depth ≤ cells.depth + common) :
    0 ≤ entry.hostDensityNorm spatial words primitives := by
  let model := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
    (entry.hostPrimitive spatial words primitives)
  have inside := entry.host_primitive_point_inside spatial words models ordered
    (time := 0) (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
  exact (normSq_nonneg _).trans (normSq_eval_le_denseEvalNormBound model.polynomial inside)

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
