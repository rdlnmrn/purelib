module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.CertifiedProgram

/-! # Coherent refinement of one fixed observed side of the installed reciprocal disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- The existing coherent primitive program on this fixed paid pair of disk coordinates.

The base stage belongs to the same stored mixed model used by the disk
corner table. All other stages use the original component refinement.
-/
private def segmentProgram (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    let first := saved.cornerPoint edge.source edge.first
    let last := saved.cornerPoint edge.source edge.last
    retained.PrimitiveProgram chart first last
      (8 * retained.modelScale chart * Gaussian.Norm.Basic.normSq (last - first)) :=
  retained.prepareSegmentProgram chart (saved.cornerPoint edge.source edge.first)
    (saved.cornerPoint edge.source edge.last) (saved.cornerPoint_inside edge.source edge.first)
    (saved.cornerPoint_inside edge.source edge.last) modelStage saved.2.2.1.1.val

/-- Turn the actual coherent primitive family into cell models on the same fixed directed disk side.

Each stage's path consumes the mixed polynomial from that exact stage's
original cached primitive. The cell primitive law transfers both its
later-sample estimate and its uniform magnitude bound.
-/
public def prepareSourceRefinement (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) : RefinementProgram := by
  let source := saved.segmentProgram edge
  let program := source.program
  let paths : Nat → PathModel := fun index => saved.pathModelOfMixed edge (program.stage index).model.2
  have read (index : Nat) : (paths index).integralSample = (program.stage index).sample :=
    (saved.pathModelOfMixed_integral edge (program.stage index).model.2).trans (program.stage index).sample_eq.symm
  refine ⟨paths, program.errorScale, program.errorScale_nonneg, ?_, ?_, program.centerBound,
    program.centerBound_nonneg, ?_⟩
  · intro index
    change (saved.pathModelOfMixed edge (program.stage index).model.2).aggregateAllowance ≤ _
    rw [saved.pathModelOfMixed_allowance]
    exact quarterRadius_nonneg program.errorScale_nonneg _
  · intro earlier later ordered
    rw [read later, read earlier, ← normSq_eq_canonical]
    exact program.later_close ordered
  · intro index
    rw [read index, ← normSq_eq_canonical]
    exact program.sample_bounded index

/-- The stage of the original payment retains its exact original path model and mixed polynomial. -/
public theorem prepareSourceRefinement_paid_model
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    (saved.prepareSourceRefinement edge).model modelStage = saved.sourcePathModel edge := by
  let source := saved.segmentProgram edge
  have read : (source.program.stage modelStage).model = ⟨modelStage, saved.2.2.1.1.val⟩ :=
    retained.prepareSegmentProgram_base chart (saved.cornerPoint edge.source edge.first)
      (saved.cornerPoint edge.source edge.last) (saved.cornerPoint_inside edge.source edge.first)
      (saved.cornerPoint_inside edge.source edge.last) modelStage saved.2.2.1.1.val
  change saved.pathModelOfMixed edge (source.program.stage modelStage).model.2 = saved.sourcePathModel edge
  rw [read]
  exact (saved.sourcePathModel_eq edge).symm

/-- At the matching original stage the coherent program reads the exact cached signed increment. -/
public theorem prepareSourceRefinement_paid_integral
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    ((saved.prepareSourceRefinement edge).model modelStage).integralSample = edge.increment saved.2.2.2.val :=
  (congrArg PathModel.integralSample (saved.prepareSourceRefinement_paid_model edge)).trans
    (saved.sourcePathModel_integral edge)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
