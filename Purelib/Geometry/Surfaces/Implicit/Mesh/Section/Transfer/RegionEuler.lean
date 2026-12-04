module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionOutline
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionWinding
import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Triangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # The Euler count of a compact region with its original target triangle exterior -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (AffineRays)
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
  {regions : FacePartition.Bank stage.incidence bank.assignment} {label : Fin next.flat.faceCount}
  {intervals : BoundaryIntervals regions ready rightMesh label}

/-- The side recovered from original barycentric weights is the corresponding directed unit triangle side. -/
private theorem targetSide_eq : ∀ side : Fin 3,
    RegionParameters.targetSideVelocity side = AffineRays.unitTriangleSide side := by
  intro side
  have casesSide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide +kernel
  apply Pair.ext
  all_goals
    dsimp only [RegionParameters.targetSideVelocity, AffineRays.unitTriangleSide, AffineRays.unitTriangleVertex,
      Turning.edgeVelocity, Purelib.Geometry.Plane.Point.Vector.displacement]
    rw [edgeWeights_apply, edgeWeights_apply]
    rcases casesSide side with rfl | rfl | rfl <;> decide +kernel

/-- A checked projected region with the actual target triangle outline has Euler characteristic one.

The three exact target vertex joins contribute the full turn in the same
ordered compact boundary. All remaining successors are straight on their
original target sides and contribute zero.
-/
public theorem BoundaryIntervals.Outline.euler_eq_one
    (receipt : (regions.get label).2.OccurrenceGluing)
    {orders : VectorData (LinkOrder (regions.get label).2.triangulation) (regions.get label).1.vertexCount}
    {surface : Manifold receipt.gluing orders}
    {parameters : RegionParameters (regions.get label) ready}
    (winding : RegionParameters.Winding parameters surface)
    (outline : BoundaryIntervals.Outline intervals surface) :
    (regions.get label).2.triangulation.eulerCharacteristic = 1 := by
  let width (index : Fin (regions.get label).2.triangulation.boundary.length) :=
    (intervals.get index).clocks.2 - (intervals.get index).clocks.1
  have positiveWidth (index : Fin (regions.get label).2.triangulation.boundary.length) : 0 < width index :=
    Arithmetic.sub_pos_direct (intervals.get index).clocks_inside.2.1
  have velocity (index : Fin (regions.get label).2.triangulation.boundary.length) :
      AffineRays.boundaryVelocity parameters.position index =
        Pair.scale (width index) (AffineRays.unitTriangleSide (intervals.side index)) :=
    (AffineRays.boundaryVelocity_corner parameters.position receipt.incidence index).trans
      ((parameters.boundaryVelocity_eq winding.coherent receipt (intervals.get index)).trans
        (congrArg (Pair.scale (width index)) (targetSide_eq (intervals.side index))))
  have positive : (0 : Rational) < 1 := by decide +kernel
  apply winding.fans.euler_of_unitTriangle_boundary winding.accepted positive winding.boundary
    outline.corner outline.corner_injective
  · intro side
    let index := outline.corner side
    let successor := surface.nextBoundary index
    have before := (velocity index).trans
      (congrArg (fun side => Pair.scale (width index) (AffineRays.unitTriangleSide side)) (outline.original side).1)
    have after := (velocity successor).trans
      (congrArg (fun side => Pair.scale (width successor) (AffineRays.unitTriangleSide side))
        (outline.original side).2.1)
    exact winding.fans.exteriorTurn_unitTriangle winding.accepted positive index side
      (width index) (width successor) (positiveWidth index) (positiveWidth successor) before after
  · intro index other
    let successor := surface.nextBoundary index
    have same := outline.straight index (fun side found => other side found.symm)
    have after := (velocity successor).trans
      (congrArg (fun side => Pair.scale (width successor) (AffineRays.unitTriangleSide side)) same.symm)
    exact winding.fans.exteriorTurn_same_side winding.accepted positive index
      (AffineRays.unitTriangleSide (intervals.side index)) (AffineRays.unitTriangleSide_nonzero _)
      (width index) (width successor) (positiveWidth index) (positiveWidth successor) (velocity index) after

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
