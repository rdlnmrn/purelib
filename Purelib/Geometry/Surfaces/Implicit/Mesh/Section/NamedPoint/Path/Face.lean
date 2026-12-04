module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.FaceChain
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Fin
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Tactic.Ring
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial

/-! # Constructive original level-set paths inside one checked lifted face -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Bounds.Abs (abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open SectionInput.Prepared
open FaceLift (ConvexWeights weightGap weightGap_le_two)
open FaceLift.Transition (interpolate interpolate_apply interpolation_gap midpointWeights linearPosition_mate_midpoint)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The original face admits a productive path between two specified convex parameter tuples.

The polynomial root samples are taken on the very same admitted face
fibers as the parameters vary. Its rational spatial rate pays both
the interpolation clock mesh and the common bracket depth.
-/
public def ofFace (seed : FaceLift prepared face weights) (first last : ConvexWeights) : Path box equation where
  point clock := ofFaceLift (seed.withWeights (interpolate first last clock.val clock.property))
  control gap positive := by
    let cap := seed.spatialRateSq + 1
    have capPositive : 0 < cap := Arithmetic.add_pos_of_nonneg_of_pos_direct seed.spatialRateSq_nonnegative
      (by decide +kernel)
    let tolerance := gap ^ 2 / cap
    have tolerancePositive : 0 < tolerance := Field.div_pos_direct
      (Arithmetic.exact_rational_sq_pos positive.ne') capPositive
    let depth := firstQuarterBelow 1 0 tolerance
    let dyadic := (1 / 2 : Rational) ^ depth
    have read := firstQuarterBelow_accurate 1 (by decide +kernel) 0 tolerance tolerancePositive
    rw [quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq] at read
    have squarePaid : dyadic ^ 2 * cap < gap ^ 2 := (Field.lt_div_iff_pos capPositive).mp read
    have capOwn : seed.spatialRateSq ≤ cap := by
      exact (show seed.spatialRateSq = seed.spatialRateSq + 0 by rw [add_zero]).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel))
    refine ⟨(depth, depth), ?_⟩
    intro source target near sampleDepth reached axis
    let sourceWeights := interpolate first last source.val source.property
    let targetWeights := interpolate first last target.val target.property
    have weightPaid : weightGap sourceWeights targetWeights ≤ 5 * dyadic := by
      rw [interpolation_gap]
      have positiveGap := Arithmetic.abs_nonneg_direct (target.val - source.val)
      have dyadicNonneg := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) depth
      exact (Arithmetic.mul_le_mul_direct (weightGap_le_two first last) near positiveGap
        (by decide +kernel : (0 : Rational) ≤ 2)).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (2 : Rational) ≤ 5) dyadicNonneg)
    let start := (seed.withWeights sourceWeights).crossingSample sampleDepth
    let finish := (seed.withWeights targetWeights).crossingSample sampleDepth
    change ratAbs ((ofFaceLift (seed.withWeights targetWeights)).sample sampleDepth axis -
      (ofFaceLift (seed.withWeights sourceWeights)).sample sampleDepth axis) ≤ gap
    rw [ofFaceLift_sample, ofFaceLift_sample, abs_sub_comm_direct]
    have spatial := FaceLift.spatialPointGap_le_halfPower start finish depth reached reached weightPaid axis
    have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) spatial 2
    rw [Fraction.Field.mul_pow_direct] at square
    apply Arithmetic.nonnegative_le_of_sq_le_sq positive.le
    have total : (seed.spatialRate axis) ^ 2 * dyadic ^ 2 ≤ cap * dyadic ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct ((seed.spatialRate_sq_le axis).trans capOwn)
        (Arithmetic.sq_nonneg_direct _)
    exact square.trans (total.trans ((mul_comm cap (dyadic ^ 2)).trans_le squarePaid.le))

/-- The original path observation reads the retained fiber sample at its supplied affine clock. -/
public theorem ofFace_sample (seed : FaceLift prepared face weights) (first last : ConvexWeights)
    (clock : Clock) (depth : Nat) (axis : Fin 3) :
    ((ofFace seed first last).point clock).sample depth axis =
      ((seed.withWeights (interpolate first last clock.val clock.property)).crossingSample depth).point axis :=
  ofFaceLift_sample _ depth axis

/-- Both retained face-lift names read equal coordinates when their actual linear positions agree. -/
public theorem ofFaceLift_sample_congr {otherFace : Fin prepared.flat.faceCount} {otherWeights : Fin 3 → Rational}
    (source : FaceLift prepared face weights) (target : FaceLift prepared otherFace otherWeights)
    (same : prepared.linearPosition face weights = prepared.linearPosition otherFace otherWeights)
    (depth : Nat) (axis : Fin 3) :
    (ofFaceLift source).sample depth axis = (ofFaceLift target).sample depth axis := by
  rw [ofFaceLift_sample, ofFaceLift_sample]
  have onFiber := congrArg (fun point => spatialCoordinate point axis)
    (source.sample_eq_of_linearPosition_eq target same depth)
  exact ((source.crossingSample depth).sample_eq axis).trans
    (onFiber.trans ((target.crossingSample depth).sample_eq axis).symm)

/-- Pointwise weight agreement gives the same original linear face point. -/
private theorem position_congr (first last : ConvexWeights) (same : ∀ slot, first.val slot = last.val slot) :
    prepared.linearPosition face first.val = prepared.linearPosition face last.val := by
  let corner := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  have read (coordinate : Vector3 Rational → Rational) :
      sumFin (fun slot => first.val slot * coordinate (corner slot)) =
        sumFin (fun slot => last.val slot * coordinate (corner slot)) :=
    sumFin_congr (fun slot => congrArg (fun weight => weight * coordinate (corner slot)) (same slot))
  rw [prepared.linearPosition_coordinates, prepared.linearPosition_coordinates]
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- The first original face-path point reads the precise selected starting fiber. -/
public theorem ofFace_first (seed : FaceLift prepared face weights) (first last : ConvexWeights)
    (depth : Nat) (axis : Fin 3) :
    ((ofFace seed first last).point Clock.first).sample depth axis = (ofFaceLift (seed.withWeights first)).sample
      depth axis := by
  let values := interpolate first last Clock.first.val Clock.first.property
  have same (slot : Fin 3) : values.val slot = first.val slot := by
    rw [interpolate_apply]
    change (1 - 0) * first.val slot + 0 * last.val slot = _
    ring1
  change (ofFaceLift (seed.withWeights values)).sample depth axis = _
  exact ofFaceLift_sample_congr _ _ (position_congr _ _ same) depth axis

/-- The last original face-path point reads the precise selected ending fiber. -/
public theorem ofFace_last (seed : FaceLift prepared face weights) (first last : ConvexWeights)
    (depth : Nat) (axis : Fin 3) :
    ((ofFace seed first last).point Clock.last).sample depth axis = (ofFaceLift (seed.withWeights last)).sample
      depth axis := by
  let values := interpolate first last Clock.last.val Clock.last.property
  have same (slot : Fin 3) : values.val slot = last.val slot := by
    rw [interpolate_apply]
    change (1 - 1) * first.val slot + 1 * last.val slot = _
    ring1
  change (ofFaceLift (seed.withWeights values)).sample depth axis = _
  exact ofFaceLift_sample_congr _ _ (position_congr _ _ same) depth axis

/-- Paths meeting at the two actual oriented edge midpoints have the same original seam sample at every depth.

Both supplied paths keep their original nominal faces. Checked mate
incidence gives the same linear point with reversed edge orientation,
and the shared original fibers give equal polynomial root samples.
-/
public theorem ofFace_mate_join {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (matched : mesh.manifold.incidence.mate first = some last)
    {leftWeights rightWeights : Fin 3 → Rational}
    (left : FaceLift prepared first.face leftWeights) (right : FaceLift prepared last.face rightWeights)
    (source target : ConvexWeights) (depth : Nat) (axis : Fin 3) :
    ((ofFace left source (midpointWeights first.position)).point Clock.last).sample depth axis =
      ((ofFace right (midpointWeights last.position) target).point Clock.first).sample depth axis := by
  rw [ofFace_last, ofFace_first]
  exact ofFaceLift_sample_congr _ _ (linearPosition_mate_midpoint prepared mesh first last matched) depth axis

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
