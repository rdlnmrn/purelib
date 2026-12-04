module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Dividing a signed atlas error request among its actual occurrences -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.PeriodSamples

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- The actual local residual count uses the face, internal edge, and closed vertex occurrences. -/
private def residualCount (surface : Manifold gluing orders) : Nat :=
  faceCount + surface.incidence.internalCornerPairs.length + surface.interiorVertices.length

/-- A uniform absolute allowance for each original residual, chosen without a square root. -/
public def localAllowance (surface : Manifold gluing orders) (request : Request) : Rational :=
  min 1 request.targetSq / ((residualCount surface + 1 : Nat) : Rational)

/-- The allowance on an original residual is positive at every positive request. -/
public theorem localAllowance_positive (surface : Manifold gluing orders) (request : Request) :
    0 < localAllowance surface request :=
  Field.div_pos_direct (Basic.lt_min (by decide +kernel) request.positive)
    (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ (residualCount surface)))

/-- Use the same absolute allowance to issue a local squared-error request. -/
public def localRequest (surface : Manifold gluing orders) (request : Request) : Request :=
  ⟨localAllowance surface request ^ 2, Arithmetic.pow_pos_direct (localAllowance_positive surface request) 2⟩

/-- The local squared-error target is exactly the square of its displayed absolute allowance. -/
public theorem localRequest_targetSq (surface : Manifold gluing orders) (request : Request) :
    (localRequest surface request).targetSq = localAllowance surface request ^ 2 := by
  unfold localRequest
  rfl

variable {surface : Manifold gluing orders}

/-- Every original residual pays its equal portion of the global signed Euler request.

The local bound applies separately to the retained face rows, paired sides
and closed vertex links. The sum over those exact occurrences has a strict
margin even when there are zero occurrences.
-/
public theorem allowance_sq_lt_of_local (saved : PeriodSamples surface) (request : Request)
    (face : ∀ index, Fraction.abs (saved.faceResidual index) ≤ localAllowance surface request)
    (seam : ∀ pair ∈ surface.incidence.internalCornerPairs,
      Fraction.abs (saved.seamResidual pair) ≤ localAllowance surface request)
    (vertex : ∀ index ∈ surface.interiorVertices,
      Fraction.abs (saved.vertexDefect index) ≤ localAllowance surface request) :
    saved.allowance ^ 2 < request.targetSq := by
  let radius := localAllowance surface request
  let count := residualCount surface
  let budget := min 1 request.targetSq
  let faces := List.ofFn fun index : Fin faceCount => index
  have faceSum := Rat.sum_map_le_length_mul_of_bounded
    faces (fun index => Fraction.abs (saved.faceResidual index)) radius (fun index _ => face index)
  have seamSum := Rat.sum_map_le_length_mul_of_bounded
    surface.incidence.internalCornerPairs (fun pair => Fraction.abs (saved.seamResidual pair)) radius seam
  have vertexSum := Rat.sum_map_le_length_mul_of_bounded
    surface.interiorVertices (fun index => Fraction.abs (saved.vertexDefect index)) radius vertex
  have countFaces : faces.length = faceCount := OfFn.Basic.length_ofFn
  rw [countFaces] at faceSum
  have bound : saved.allowance ≤ (count : Rational) * radius := by
    rw [saved.allowance_eq]
    refine (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct faceSum seamSum) vertexSum).trans_eq ?_
    unfold count residualCount
    rw [Purelib.Algebra.NatCast.add, Purelib.Algebra.NatCast.add]
    ring1
  have radiusPositive := localAllowance_positive surface request
  have countPositive := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ count)
  have product : ((count + 1 : Nat) : Rational) * radius = budget := by
    change ((count + 1 : Nat) : Rational) * (budget / ((count + 1 : Nat) : Rational)) = budget
    rw [Fraction.Field.mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ countPositive.ne']
  have countLt : (count : Rational) < ((count + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self count)
  have small := bound.trans_lt ((Arithmetic.mul_lt_mul_of_pos_right_direct countLt radiusPositive).trans_eq product)
  have underOne := small.trans_le (Basic.min_le_left 1 request.targetSq)
  have nonnegative := (Arithmetic.abs_nonneg_direct _).trans saved.abs_total_sub_euler_le
  calc
    _ = saved.allowance * saved.allowance := by ring1
    _ ≤ 1 * saved.allowance := Arithmetic.mul_le_mul_of_nonneg_right_direct underOne.le nonnegative
    _ = saved.allowance := by ring1
    _ < request.targetSq := small.trans_le (Basic.min_le_right 1 request.targetSq)

/-- The local budgets imply the requested bound on the exact signed Euler discrepancy. -/
public theorem discrepancy_sq_lt_of_local (saved : PeriodSamples surface) (request : Request)
    (face : ∀ index, Fraction.abs (saved.faceResidual index) ≤ localAllowance surface request)
    (seam : ∀ pair ∈ surface.incidence.internalCornerPairs,
      Fraction.abs (saved.seamResidual pair) ≤ localAllowance surface request)
    (vertex : ∀ index ∈ surface.interiorVertices,
      Fraction.abs (saved.vertexDefect index) ≤ localAllowance surface request) :
    (saved.total - (owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  have within := saved.allowance_sq_lt_of_local request face seam vertex
  have actual := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) saved.abs_total_sub_euler_le 2
  rw [Bounds.Abs.abs_sq_direct] at actual
  exact actual.trans_lt within

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.PeriodSamples
