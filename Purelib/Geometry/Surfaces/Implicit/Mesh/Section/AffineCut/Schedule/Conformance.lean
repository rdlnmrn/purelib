module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Schedule.Coordinates
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The actual children of the complete original paired schedule conform to the cutting plane -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (trianglePoint)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open AffineFaceCut (level oldPosition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {plane : Plane3 Rational} {bank : PlaneEdgeBank mesh plane}

/-- Every actual child of the normal plane schedule lies on the same closed side at all three corners.

An inserted original pair provides a zero endpoint to each new half and
radial edge. Every unrequested original pair already shares a closed side.
The exhaustive whole schedule leaves no pending original pair, so every
actual triangle side satisfies the same two-point condition.
-/
public theorem run_conforms (bank : PlaneEdgeBank mesh plane) (child : Fin bank.run.triangulation.2.1) :
    ChildConforms bank.run child :=
  AffineCut.runWhole_conforms mesh.manifold.incidence (oldPosition prepared proposal) plane bank.sample
    (fun pair unasked => (bank.get pair).sample_none_side unasked)
    (fun index point requested => (bank.get index).sample_level_zero point requested) mesh.closed child

/-- The existing per-child conformance check always accepts the actual whole plane schedule. -/
public theorem checkPlaneConformance_valid (bank : PlaneEdgeBank mesh plane) :
    ∃ checked, checkPlaneConformance bank.run = .valid checked := by
  cases read : checkPlaneConformance bank.run with
  | valid checked => exact ⟨checked, rfl⟩
  | invalid child missing => exact (missing (bank.run_conforms child)).elim

/-- The exact affine point of an actual child at its three normalized weights. -/
@[expose] public def childPoint (run : bank.Run) (child : Fin run.triangulation.2.1)
    (weights : FaceLift.ConvexWeights) : Vector3 Rational :=
  let corners := fun slot => spatialCoordinate (childCorner run child slot)
  ⟨trianglePoint corners weights.val 0, trianglePoint corners weights.val 1, trianglePoint corners weights.val 2⟩

/-- The plane reading on the actual child point equals the exact weighted corner readings. -/
public theorem childPoint_level (run : bank.Run) (child : Fin run.triangulation.2.1)
    (weights : FaceLift.ConvexWeights) :
    level plane (childPoint run child weights) =
      sumFin (fun slot => weights.val slot * level plane (childCorner run child slot)) := by
  let corner := childCorner run child
  let w := weights.val
  let n := plane.normal
  let c := plane.constant
  let xs := fun slot => w slot * (corner slot).t
  let ys := fun slot => w slot * (corner slot).r
  let zs := fun slot => w slot * (corner slot).s
  change n.t * sumFin xs + n.r * sumFin ys + n.s * sumFin zs + c = _
  have distribute : sumFin (fun slot => w slot * level plane (corner slot)) =
      sumFin (fun slot => n.t * xs slot + n.r * ys slot + n.s * zs slot + c * w slot) := by
    apply sumFin_congr
    intro slot
    change w slot * (n.dot (corner slot) + c) = _
    unfold xs ys zs n c Vector3.dot
    ring1
  rw [distribute, sumFin_add, sumFin_add, sumFin_add,
    sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [weights.property.2, mul_one]

/-- The same closed side contains every convex point of this actual final child. -/
public theorem run_conforms_points (bank : PlaneEdgeBank mesh plane) (child : Fin bank.run.triangulation.2.1) :
    (∀ weights : FaceLift.ConvexWeights, 0 ≤ level plane (childPoint bank.run child weights)) ∨
    (∀ weights : FaceLift.ConvexWeights, level plane (childPoint bank.run child weights) ≤ 0) := by
  rcases bank.run_conforms child with above | below
  · refine .inl (fun weights => ?_)
    rw [childPoint_level]
    exact weight_sum_nonnegative _ (fun slot => Arithmetic.mul_nonneg_direct (weights.property.1 slot) (above slot))
  · refine .inr (fun weights => ?_)
    rw [childPoint_level]
    have bounded := sumFin_le (left := fun slot => weights.val slot * level plane (childCorner bank.run child slot))
      (right := fun _ => (0 : Rational)) (fun slot =>
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (below slot) (weights.property.1 slot)).trans_eq (mul_zero _))
    exact bounded.trans_eq sumFin_zero

/-- The same halfspace comparison reads back in the actual original parent's retained convex coordinates. -/
public theorem ChildCoordinates.parent_conforms {child : Fin bank.run.triangulation.2.1}
    (saved : ChildCoordinates bank.run child) :
    let parent := bank.run.faceParent child
    (∀ slot, 0 ≤ level plane (prepared.linearPosition parent (saved.corner slot).val.val)) ∨
      (∀ slot, level plane (prepared.linearPosition parent (saved.corner slot).val.val) ≤ 0) := by
  rcases bank.run_conforms child with above | below
  · exact .inl (fun slot => (above slot).trans_eq (congrArg (level plane) (saved.corner slot).property).symm)
  · exact .inr (fun slot => (congrArg (level plane) (saved.corner slot).property).trans_le (below slot))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank
