module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualComparison
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualInspection
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Signed comparison of the actual observations of two graph partitions -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.VertexLifts

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (TriangleScan)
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
  {lastJet : PolynomialJet lastRanges}

/-- Read the original source anchor at its same projected target tag and retained target graph clock. -/
@[expose] public def targetTag (source : VertexLifts first firstMesh firstDepth)
    (chart : Patch equation lastBox lastAxis)
    (face : Fin firstTriangles.length) (targetDepth : Nat)
    (inside : lastBox.Contains (source.points (firstMesh.triangulation.faces face).first)) :
    Fin 3 → Rational :=
  let anchor := source.points (firstMesh.triangulation.faces face).first
  chart.liftAt (chart.project anchor) (chart.project_inside inside) targetDepth

/-- The analytic chart-change cost uses the original area and observed derivative costs for the same source face. -/
public def chartChangeCost (source : VertexLifts first firstMesh firstDepth)
    (chart : Patch equation lastBox lastAxis) (firstJet : PolynomialJet firstRanges)
    (lastJet : PolynomialJet lastRanges) (variation : PolynomialJet.PeriodVariation lastJet lastAxis)
    (grid : QuarterPeriod.Quadrature) (face : Fin firstTriangles.length) (targetDepth : Nat)
    (inside : lastBox.Contains (source.points (firstMesh.triangulation.faces face).first)) : Rational :=
  let slots := firstMesh.triangulation.faces face
  let anchor := source.points slots.first
  let left := source.points slots.second
  let right := source.points slots.third
  let firstArea := triangleArea (source.projectedFace first face)
  let lastArea := triangleArea (source.projectedFace chart face)
  let firstDefect := (first.orientedFullTurnDefectAt firstJet anchor (source.inside slots.first) grid).val
  let lastDefect := (chart.orientedFullTurnDefectAt lastJet anchor inside grid).val
  let lastValue := chart.orientedFullTurnAt lastJet grid anchor
  let areaFee := first.transitionChordAllowance chart firstRanges anchor left right
    (source.heightAllowance slots.first slots.second) (source.heightAllowance slots.first slots.third)
  let movement := spatialAllowance variation grid
    (chart.liftAtAllowance (Fraction.abs (equation.eval anchor)) targetDepth lastAxis)
  Fraction.abs lastArea * (movement + Fraction.abs lastDefect) +
    areaFee * Fraction.abs (lastValue - lastDefect) + Fraction.abs firstArea * Fraction.abs firstDefect

/-- The computed movement budget pays the original source-to-projected signed curvature term. -/
public theorem abs_targetTerm_sub_sourceTerm_le (source : VertexLifts first firstMesh firstDepth)
    (chart : Patch equation lastBox lastAxis) (firstJet : PolynomialJet firstRanges)
    (lastJet : PolynomialJet lastRanges) (variation : PolynomialJet.PeriodVariation lastJet lastAxis)
    (grid : QuarterPeriod.Quadrature) (face : Fin firstTriangles.length) (targetDepth : Nat)
    (inside : lastBox.Contains (source.points (firstMesh.triangulation.faces face).first)) :
    Fraction.abs (source.targetTerm chart lastJet grid face targetDepth inside -
      source.sourceTerm firstJet grid face) ≤ source.chartChangeCost chart firstJet lastJet variation grid
        face targetDepth inside := by
  let anchor := source.points (firstMesh.triangulation.faces face).first
  let radius := chart.liftAtAllowance (Fraction.abs (equation.eval anchor)) targetDepth lastAxis
  have nonnegative : 0 ≤ radius := (Arithmetic.abs_nonneg_direct _).trans
    (chart.liftAtAllowance_covers inside le_rfl targetDepth lastAxis)
  have paid := spatialAllowance_paid variation grid radius nonnegative
  exact source.abs_face_sub_le chart firstJet lastJet variation grid face targetDepth inside paid.1 paid.2

variable {stripCount : Nat} {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ index, Subedge first (triangles index) (sides index)}
  {residual : Rational} {bounds : ∀ index, Bound (edges index) firstRanges residual}

/-- Compare the original finite signed readings of the two independently indexed graph partitions.

The target parent tags and cut children are retained by the original
placement arrangement. The projected source terms use the actual
cross-chart lifts and geometric chart-change estimates. Each paired
target atom pays its original tag change and each independently
completed strip pays only its assigned signed residual terms.
-/
public theorem abs_independentCurvature_sub_le
    (source : VertexLifts first firstMesh firstDepth) (target : VertexLifts last lastMesh lastDepth)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges)
    (variation : PolynomialJet.PeriodVariation lastJet lastAxis) (grid : QuarterPeriod.Quadrature)
    (inside : ∀ face, lastBox.Contains (source.points (firstMesh.triangulation.faces face).first))
    (scans : ∀ i : Fin lastTriangles.length,
      TriangleScan (placementFaces (source.projectedFace last) bounds last) (lastTriangles[i.val]'i.isLt))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (sourceMatched : ∀ face, (inspectProjectedSource scans complete face).residual = [])
    (trials : ∀ strip, Bound.Completion (bounds strip) last (residueFaces scans complete strip))
    (matched : ∀ strip, (trials strip).boundary.residual = [])
    (oriented : ∀ strip atom, (trials strip).OrientedAt atom) :
    let sourceTags := fun face => source.targetTag last face lastDepth (inside face)
    let targetTags := fun face => target.points (lastMesh.triangulation.faces face).first
    Fraction.abs (sumFin (target.sourceTerm lastJet grid) - sumFin (source.sourceTerm firstJet grid)) ≤
      sumFin (sourceRetagCost complete variation grid sourceTags targetTags) +
        sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange lastJet grid).val.magnitude +
        sumFin (fun face =>
          source.chartChangeCost last firstJet lastJet variation grid face lastDepth (inside face)) := by
  intro sourceTags targetTags
  let projected := fun face => source.targetTerm last lastJet grid face lastDepth (inside face)
  let originalSource := source.sourceTerm firstJet grid
  let originalTarget := target.sourceTerm lastJet grid
  have targetRead : sumFin originalTarget =
      sumFin (fun face : Fin lastTriangles.length => triangleArea (lastTriangles[face.val]'face.isLt) *
        last.orientedFullTurnAt lastJet grid (targetTags face)) :=
    sumFin_congr (fun i => target.sourceTerm_eq lastJet grid i)
  have projectedRead : sumFin projected =
      sumFin (fun face => triangleArea (source.projectedFace last face) *
        last.orientedFullTurnAt lastJet grid (sourceTags face)) :=
    sumFin_congr (fun i => source.targetTerm_eq last lastJet grid i lastDepth (inside i))
  have retag := abs_independentReading_sub_le complete sourceMatched trials matched oriented variation grid
    sourceTags targetTags (fun _ => last.liftAt_inside _ _ _)
    (fun i => target.inside (lastMesh.triangulation.faces i).first)
  dsimp only at retag
  rw [← targetRead, ← projectedRead] at retag
  have moved : Fraction.abs (sumFin projected - sumFin originalSource) ≤
      sumFin (fun face =>
          source.chartChangeCost last firstJet lastJet variation grid face lastDepth (inside face)) := by
    rw [← sumFin_sub]
    exact (abs_sumFin_le _).trans (sumFin_le (fun face =>
      source.abs_targetTerm_sub_sourceTerm_le last firstJet lastJet variation grid face lastDepth (inside face)))
  change Fraction.abs (sumFin originalTarget - sumFin originalSource) ≤ _
  rw [show sumFin originalTarget - sumFin originalSource =
    (sumFin originalTarget - sumFin projected) + (sumFin projected - sumFin originalSource) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag moved)

/-- Check coverage using the original projected source faces and the original target list in its own order. -/
public def inspectCoverage (source : VertexLifts first firstMesh firstDepth)
    (chart : Patch equation lastBox lastAxis) (bounds : ∀ strip, Bound (edges strip) firstRanges residual)
    (targets : List CoordinateTriangle) :
    (scans : Arrangement (source.projectedFace chart) bounds chart (fun i : Fin targets.length =>
      targets[i.val]'i.isLt)) × scans.Outcome :=
  let scans := Arrangement.inspect (source.projectedFace chart) bounds chart (fun i : Fin targets.length =>
    targets[i.val]'i.isLt)
  ⟨scans, scans.verify⟩

/-- Check that every original source tag belongs to the target chart's ambient domain. -/
public def inspectTargetAnchors (source : VertexLifts first firstMesh firstDepth) (ambient : Box) :
    FiniteCheck (fun face => ambient.Contains (source.points (firstMesh.triangulation.faces face).first)) :=
  let available := fun face => ambient.Contains (source.points (firstMesh.triangulation.faces face).first)
  letI : DecidablePred available := fun face => by
    let point := source.points (firstMesh.triangulation.faces face).first
    letI : DecidablePred (fun axis : Fin 3 => (ambient.axis axis).Contains (point axis)) := fun axis =>
      inferInstanceAs (Decidable ((ambient.axis axis).lower ≤ point axis ∧ point axis ≤ (ambient.axis axis).upper))
    exact inferInstanceAs (Decidable (∀ axis, (ambient.axis axis).Contains (point axis)))
  FiniteCheck.check available

/-- Read the bound for both original signed observations from the same accepted coverage attempt. -/
public def curvatureGap (source : VertexLifts first firstMesh firstDepth)
    (target : VertexLifts last lastMesh lastDepth)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges)
    (variation : PolynomialJet.PeriodVariation lastJet lastAxis) (grid : QuarterPeriod.Quadrature)
    (inside : ∀ face, lastBox.Contains (source.points (firstMesh.triangulation.faces face).first))
    (scans : Arrangement (source.projectedFace last) bounds last (fun i : Fin lastTriangles.length =>
      lastTriangles[i.val]'i.isLt))
    (complete : scans.Complete) (sources : scans.SourceChecks complete) (matched : sources.Matched)
    (strips : scans.StripChecks complete) (paid : ∀ strip, strips.Complete strip) :
    {fee : Rational // Fraction.abs
      (sumFin (target.sourceTerm lastJet grid) - sumFin (source.sourceTerm firstJet grid)) ≤ fee} :=
  let sourceTags := fun face => source.targetTag last face lastDepth (inside face)
  let targetTags := fun face => target.points (lastMesh.triangulation.faces face).first
  ⟨sumFin (sourceRetagCost (scans := scans.get) complete variation grid sourceTags targetTags) +
      sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange lastJet grid).val.magnitude +
      sumFin (fun face => source.chartChangeCost last firstJet lastJet variation grid face lastDepth (inside face)),
    source.abs_independentCurvature_sub_le target firstJet lastJet variation grid inside scans.get complete
      (Arrangement.SourceChecks.read matched) (fun strip => (strips.get strip).1)
      (fun strip => (strips.payment strip (paid strip)).1)
      (fun strip => (strips.payment strip (paid strip)).2)⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.VertexLifts
