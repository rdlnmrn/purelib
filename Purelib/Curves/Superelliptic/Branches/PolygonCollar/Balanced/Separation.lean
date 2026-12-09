module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Preparation
import Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Readbacks of a separated balanced collar

The preparation exposes its original sampling stage, local balanced
realization, clearance and separated collar, with exact width and
interpolation guarantees at the selected depth.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_pos)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

namespace SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the original retained affine sampling stage. -/
@[expose] public def samplingPreparation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Separation.SamplingPreparation overlaps requested := prepared.seed

/-- Read the exact local balanced preparation with its original single coefficient, request, path and collar. -/
@[expose] public def localPreparation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricPreparation overlaps prepared.seed prepared.initial prepared.sheet prepared.inner prepared.scales :=
  prepared.localPrepared

/-- Read the retained seam-refined parameter path from the local balanced preparation. -/
@[expose] public def retainedPath (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    ParameterPath overlaps prepared.seed.budget :=
  prepared.localPreparation.retained.val

/-- Read the retained joined polygon directly from the separated balanced preparation. -/
@[expose] public def polygon (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Polygon prepared.retainedPath :=
  prepared.localPreparation.polygon

/-- Read the retained balanced corner directions directly from the separated balanced preparation. -/
@[expose] public def directions (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.polygon.CornerDirections :=
  prepared.localPreparation.directions

/-- Read the retained exact-width collar directly from the separated balanced preparation. -/
@[expose] public def collar (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Collar prepared.polygon prepared.directions :=
  prepared.localPreparation.collar.val

/-- Read the same saved separation enclosing the original retained path. -/
@[expose] public def separation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Separation overlaps requested := prepared.completed.1.val

/-- The saved separation encloses the local preparation's exact selected directions and actual retained path. -/
public theorem separation_eq (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.separation = Separation.ofDirections overlaps prepared.samplingPreparation
      prepared.localPreparation.balanced.2.2.val prepared.localPreparation.retained :=
  prepared.completed.1.property

/-- Read the original uniform nonneighbor clearance of the same local polygon. -/
@[expose] public def clearance (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricCompletion.Clearance prepared.localPreparation :=
  GeometricCompletion.clearance prepared.completed

/-- Read the same separated collar, inner clearance and original query family. -/
@[expose] public def result (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricCompletion.Result prepared.localPreparation :=
  GeometricCompletion.result prepared.completed

/-- The final separation and query certificates retain the exact original balanced collar. -/
public theorem result_collar (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.result.1.val = prepared.collar :=
  prepared.completed.2.2.property.1

/-- The actual final width is the saved proportional ratio times the same selected dyadic half-step. -/
public theorem width_eq (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.result.1.val.width = prepared.scales.ratio.val.val *
      (1 / 2 : Fraction.Rational) ^ prepared.localPreparation.balanced.2.2.val.depth :=
  prepared.completed.2.2.property.2.1

/-- The retained interpolation error is strictly smaller than the same original nonneighbor floor. -/
public theorem interpolation_paid (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    4 * (8 * prepared.localPreparation.balanced.1.val + 2) *
      quarterRadius 1 prepared.retainedPath.sampling.depth ^ 2 < prepared.clearance.val :=
  prepared.completed.2.2.property.2.2.2.1

end SeparatedBalancedPreparation

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
