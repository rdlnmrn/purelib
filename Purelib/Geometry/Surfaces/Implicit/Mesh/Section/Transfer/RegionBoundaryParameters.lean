module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionParameters
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Gluing
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Tactic.Ring

/-! # The exact original chart endpoints of the compact projected exterior -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (edgeVelocity)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {regions : FacePartition.Bank stage.incidence bank.assignment}
  {label : Fin next.flat.faceCount} {index : Fin (regions.get label).2.triangulation.boundary.length}

namespace RegionParameters

/-- Both ends of the actual compact boundary read their exact clocks in the original target face chart. -/
public theorem boundaryParameters_eq
    (parameters : RegionParameters (regions.get label) ready)
    (coherent : ∀ corner, parameters.Agrees corner)
    (gluing : (regions.get label).2.OccurrenceGluing)
    (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    let corner := gluing.incidence.corner (.boundary index)
    parameters.position corner.vertex = point (TargetFaceRows.parameter
        (edgeWeights read.targetEdge.position read.clocks.1)) ∧
      parameters.position corner.next.vertex = point (TargetFaceRows.parameter
        (edgeWeights read.targetEdge.position read.clocks.2)) := by
  let patch := (regions.get label).2
  let corner := gluing.incidence.corner (.boundary index)
  let source := stage.incidence.corner (.interior read.pair read.reversed)
  have original : patch.originalCorner corner = source := by
    have same := gluing.corner_readback (.boundary index)
    change patch.originalCorner corner = stage.incidence.corner (patch.boundarySlot index) at same
    exact same.trans (congrArg stage.incidence.corner read.original)
  have originalNext : patch.originalCorner corner.next = source.next :=
    congrArg Corner.next original
  have first := (parameters.position_eq coherent corner).trans
    (congrArg point (regionCornerParameter_read (regions.get label) ready corner))
  have last := (parameters.position_eq coherent corner.next).trans
    (congrArg point (regionCornerParameter_read (regions.get label) ready corner.next))
  let parameterAt (source : Corner stage.owner) :=
    point (TargetFaceRows.parameter (bank.cornerRow ready source).val.val)
  have firstRead := first.trans (congrArg parameterAt original)
  have lastRead := last.trans (congrArg parameterAt originalNext)
  exact ⟨firstRead.trans (congrArg point (Canonical.ext (read.start_weights 1) (read.start_weights 2))),
    lastRead.trans (congrArg point (Canonical.ext (read.finish_weights 1) (read.finish_weights 2)))⟩


/-- The displacement of edge weights scales the same original full-side difference. -/
private theorem edgeWeight_delta (edge coordinate : Fin 3) (first last : Rational) :
    edgeWeights edge last coordinate - edgeWeights edge first coordinate =
      (last - first) * (edgeWeights edge 1 coordinate - edgeWeights edge 0 coordinate) := by
  rw [edgeWeights_apply, edgeWeights_apply, edgeWeights_apply, edgeWeights_apply]
  by_cases starts : coordinate = edge
  · by_cases ends : coordinate = Corner.nextPosition edge
    · simp only [ite_eq_left starts, ite_eq_left ends]
      ring1
    · simp only [ite_eq_left starts, ite_eq_right ends]
      ring1
  · by_cases ends : coordinate = Corner.nextPosition edge
    · simp only [ite_eq_right starts, ite_eq_left ends]
      ring1
    · simp only [ite_eq_right starts, ite_eq_right ends]
      ring1

/-- The full oriented original side's displacement in the normalized target triangle chart. -/
@[expose] public def targetSideVelocity (edge : Fin 3) : Pair Rational 1 :=
  ⟨edgeWeights edge 1 1 - edgeWeights edge 0 1, edgeWeights edge 1 2 - edgeWeights edge 0 2⟩

/-- Each actual compact boundary tangent is the original target side tangent scaled by its exact clock width. -/
public theorem boundaryVelocity_eq
    (parameters : RegionParameters (regions.get label) ready)
    (coherent : ∀ corner, parameters.Agrees corner)
    (gluing : (regions.get label).2.OccurrenceGluing)
    (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    let corner := gluing.incidence.corner (.boundary index)
    edgeVelocity (parameter := (1 : Rational)) parameters.position corner.vertex corner.next.vertex =
      Pair.scale (read.clocks.2 - read.clocks.1) (targetSideVelocity read.targetEdge.position) := by
  have endpoints := parameters.boundaryParameters_eq coherent gluing read
  dsimp only [] at endpoints ⊢
  rw [edgeVelocity, endpoints.1, endpoints.2]
  exact Pair.ext (edgeWeight_delta _ 1 _ _) (edgeWeight_delta _ 2 _ _)

end RegionParameters
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
