module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualPartitions
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualSourceComplement
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Compare actual original graph readings with source and target boundary complements -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.VertexLifts

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Boundary (Subedge)
open Boundary.Subedge

variable {equation : Sparse Rational 3} {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Patch equation firstBox firstAxis} {last : Patch equation lastBox lastAxis}
  {firstTriangles lastTriangles : List CoordinateTriangle}
  {firstMesh : CoordinateTriangulation firstTriangles} {lastMesh : CoordinateTriangulation lastTriangles}
  {firstDepth lastDepth : Nat}
  {firstRanges : DerivativeRanges equation firstBox} {lastRanges : DerivativeRanges equation lastBox}
  {stripCount : Nat} {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ index, Subedge first (triangles index) (sides index)}
  {residual : Rational} {bounds : ∀ index, Bound (edges index) firstRanges residual}

/-- Pay both original graph readings using the same assigned children and the checked two-sided boundary complements.

The actual original target faces keep their own finite graph tags.
Each source reading moves through its original chart projection,
and the area of each projected source occurrence is recovered from
the actual assigned atoms and its own reconstructed complement.
-/
public theorem abs_independentCurvature_sub_le_of_complements
    (source : VertexLifts first firstMesh firstDepth) (target : VertexLifts last lastMesh lastDepth)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges)
    (variation : PolynomialJet.PeriodVariation lastJet lastAxis) (grid : QuarterPeriod.Quadrature)
    (inside : ∀ face, lastBox.Contains (source.points (firstMesh.triangulation.faces face).first))
    (scans : Arrangement (source.projectedFace last) bounds last (fun i : Fin lastTriangles.length =>
      lastTriangles[i.val]'i.isLt))
    (complete : scans.Complete) (complements : scans.SourceComplements complete)
    (sourcesPaid : ∀ face, (complements.get face).boundary.residual = [])
    (targetStrips : scans.StripChecks complete) (targetPaid : ∀ strip, targetStrips.Complete strip)
    (residueComplete : (Arrangement.inspectSourceResidue complements).Complete)
    (sourceStrips : (Arrangement.inspectSourceResidue complements).StripChecks residueComplete)
    (sourcePaid : ∀ strip, sourceStrips.Complete strip) :
    let sourceTags := fun face => source.targetTag last face lastDepth (inside face)
    let targetTags := fun face => target.points (lastMesh.triangulation.faces face).first
    let stripFee := sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange lastJet grid).val.magnitude
    Fraction.abs (sumFin (target.sourceTerm lastJet grid) - sumFin (source.sourceTerm firstJet grid)) ≤
      sumFin (sourceRetagCost (scans := scans.get) complete variation grid sourceTags targetTags) +
        stripFee + stripFee + sumFin (fun face =>
          source.chartChangeCost last firstJet lastJet variation grid face lastDepth (inside face)) := by
  intro sourceTags targetTags stripFee
  let projected := fun face => source.targetTerm last lastJet grid face lastDepth (inside face)
  have targetRead : sumFin (target.sourceTerm lastJet grid) =
      sumFin (fun face : Fin lastTriangles.length => triangleArea (lastTriangles[face.val]'face.isLt) *
        last.orientedFullTurnAt lastJet grid (targetTags face)) :=
    sumFin_congr (fun face => target.sourceTerm_eq lastJet grid face)
  have projectedRead : sumFin projected =
      sumFin (fun face => triangleArea (source.projectedFace last face) *
        last.orientedFullTurnAt lastJet grid (sourceTags face)) :=
    sumFin_congr (fun face => source.targetTerm_eq last lastJet grid face lastDepth (inside face))
  have retag := scans.abs_independentReading_sub_le_of_complements complete complements sourcesPaid
    targetStrips targetPaid residueComplete sourceStrips sourcePaid variation grid sourceTags targetTags
    (fun _ => last.liftAt_inside _ _ _) (fun face => target.inside (lastMesh.triangulation.faces face).first)
  dsimp only at retag
  rw [← targetRead, ← projectedRead] at retag
  let originalSource := sumFin (source.sourceTerm firstJet grid)
  let originalTarget := sumFin (target.sourceTerm lastJet grid)
  let projectedSource := sumFin projected
  have moved : Fraction.abs (projectedSource - originalSource) ≤
      sumFin (fun face =>
        source.chartChangeCost last firstJet lastJet variation grid face lastDepth (inside face)) := by
    unfold projectedSource originalSource
    rw [← sumFin_sub]
    exact (abs_sumFin_le _).trans (sumFin_le (fun face =>
      source.abs_targetTerm_sub_sourceTerm_le last firstJet lastJet variation grid face lastDepth (inside face)))
  change Fraction.abs (originalTarget - originalSource) ≤ _
  rw [show originalTarget - originalSource =
    (originalTarget - projectedSource) + (projectedSource - originalSource) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag moved)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.VertexLifts
