module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
import Purelib.Tactic.Ring

/-! # Agreement of affine transfers on the same mesh edge -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (trianglePoint TriangleLocation)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open SectionVolume (TriangleTransfer)

/-- Two opposite occurrences of the same original endpoints give the same spatial edge at reversed clocks. -/
public theorem trianglePoint_reversed_edge {first last : Fin 3 → Fin 3 → Rational} {start finish : Fin 3}
    (firstPoint : ∀ axis, first start axis = last (Corner.nextPosition finish) axis)
    (lastPoint : ∀ axis, first (Corner.nextPosition start) axis = last finish axis) (clock : Rational) :
    ∀ axis, trianglePoint first (edgeWeights start clock) axis =
      trianglePoint last (edgeWeights finish (1 - clock)) axis := by
  intro axis
  change sumFin (fun slot => edgeWeights start clock slot * first slot axis) =
    sumFin (fun slot => edgeWeights finish (1 - clock) slot * last slot axis)
  rw [edgeWeights_read, edgeWeights_read, firstPoint axis, lastPoint axis]
  ring1

variable {box : Box} {equation : Sparse Rational 3}
  {left right leftTarget rightTarget : box.Partition}
  {leftVolume : SectionVolume equation left} {rightVolume : SectionVolume equation right}
  {leftNext : SectionVolume equation leftTarget} {rightNext : SectionVolume equation rightTarget}
  {leftLeaf : Fin left.leaves.length} {rightLeaf : Fin right.leaves.length}
  {leftCorners rightCorners : Fin 3 → Fin 3 → Rational}
  {leftOriginal : TriangleLocation left leftLeaf leftCorners}
  {rightOriginal : TriangleLocation right rightLeaf rightCorners}
  {proper : box.Proper} {leftDirection rightDirection : Fin 3 → Rational}

/-- Adjacent affine triangle transfers agree along the whole reversed shared edge.

The premises identify the two original source endpoints and their
actual projected target endpoints. The two transfers may use different
target tetrahedra and directions. At reversed clocks their retained
source and projected target coordinates both agree.
-/
public theorem affineTransfers_reversedEdge
    (first : TriangleTransfer leftVolume leftNext proper leftOriginal leftDirection)
    (last : TriangleTransfer rightVolume rightNext proper rightOriginal rightDirection)
    (start finish : Fin 3)
    (firstSource : ∀ axis, leftCorners start axis = rightCorners (Corner.nextPosition finish) axis)
    (lastSource : ∀ axis, leftCorners (Corner.nextPosition start) axis = rightCorners finish axis)
    (firstTarget : ∀ axis, first.targetPoints start axis = last.targetPoints (Corner.nextPosition finish) axis)
    (lastTarget : ∀ axis, first.targetPoints (Corner.nextPosition start) axis = last.targetPoints finish axis)
    (clock : Rational) :
    (∀ axis, trianglePoint leftCorners (edgeWeights start clock) axis =
      trianglePoint rightCorners (edgeWeights finish (1 - clock)) axis) ∧
    (∀ axis, trianglePoint leftCorners (edgeWeights start clock) axis +
        first.stepAt (edgeWeights start clock) * leftDirection axis =
      trianglePoint rightCorners (edgeWeights finish (1 - clock)) axis +
        last.stepAt (edgeWeights finish (1 - clock)) * rightDirection axis) := by
  refine ⟨trianglePoint_reversed_edge firstSource lastSource clock, fun axis => ?_⟩
  rw [← first.pointAt_eq, ← last.pointAt_eq]
  exact trianglePoint_reversed_edge firstTarget lastTarget clock axis

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
