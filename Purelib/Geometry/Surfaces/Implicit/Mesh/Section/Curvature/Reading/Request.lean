module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Topology.Surface.Triangulation.Retriangulation
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Squared-error requests for the finite implicit mesh reading

The checked mesh supplies its Euler count independently of the signed
curvature observations. A request compares these two retained values in
full-turn units, and both outcomes retain the actual discrepancy.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_lt_add_direct mul_lt_mul_of_pos_left_direct)
open Purelib.Data.Rat.Bounds.Square (add_sq_le_two)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Subdivision Retriangulation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- The actual signed residual of the original mesh reading and its independently counted Euler characteristic. -/
public structure EulerComparison (reading : CurvatureReading prepared spatialDepth extraDepth quarter) where
  /-- The signed difference in full-turn units. -/
  residual : Rational
  /-- The exact difference between the original curvature and the Euler count of this same mesh. -/
  residual_eq : residual = reading.value - (reading.mesh.euler : Rational)
  /-- The square used to check the original error request. -/
  squared : Rational
  /-- The check squares the actual retained difference. -/
  squared_eq : squared = residual ^ 2

set_option genInjectivity false in
/-- The finite Euler comparison either pays the request or retains its unfulfilled inequality. -/
public inductive EulerOutcome (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (request : Request) where
  /-- The original signed curvature and Euler count differ by less than the requested squared error. -/
  | paid (comparison : EulerComparison reading) (within : comparison.squared < request.targetSq)
  /-- The actual original reading leaves the request unpaid at the retained grids. -/
  | inconclusive (comparison : EulerComparison reading) (outside : ¬ comparison.squared < request.targetSq)

/-- Compare the original finite signed total and the same mesh's independently counted Euler characteristic. -/
public def checkEuler (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (request : Request) : EulerOutcome reading request :=
  let residual := reading.value - (reading.mesh.euler : Rational)
  let comparison : EulerComparison reading := ⟨residual, rfl, residual ^ 2, rfl⟩
  if paid : comparison.squared < request.targetSq then .paid comparison paid
  else .inconclusive comparison paid

/-- A paid comparison bounds the original numerical reading against the retained topology. -/
public theorem EulerComparison.squared_lt {reading : CurvatureReading prepared spatialDepth extraDepth quarter}
    (comparison : EulerComparison reading) {errorSq : Rational} (paid : comparison.squared < errorSq) :
    (reading.value - (reading.mesh.euler : Rational)) ^ 2 < errorSq := by
  rw [← comparison.residual_eq, ← comparison.squared_eq]
  exact paid

/-- Two checked residuals around a common Euler count bound the total difference. -/
private theorem EulerComparison.squaredDifference_lt_of_euler_eq
    {otherInput : SectionInput box} {otherPrepared : Prepared otherInput equation}
    {otherSpatialDepth otherExtraDepth : Nat} {otherQuarter : QuarterPeriod.Quadrature}
    {first : CurvatureReading prepared spatialDepth extraDepth quarter}
    {last : CurvatureReading otherPrepared otherSpatialDepth otherExtraDepth otherQuarter}
    (firstReading : EulerComparison first) (lastReading : EulerComparison last)
    {firstBudget lastBudget : Rational}
    (firstPaid : firstReading.squared < firstBudget) (lastPaid : lastReading.squared < lastBudget)
    (sameEuler : first.mesh.euler = last.mesh.euler) :
    (first.value - last.value) ^ 2 < 2 * (firstBudget + lastBudget) := by
  have sameCount := congrArg (fun count : Int => (count : Rational)) sameEuler
  have split : first.value - last.value = firstReading.residual + -lastReading.residual := by
    rw [firstReading.residual_eq, lastReading.residual_eq, sameCount]
    ring1
  calc
    (first.value - last.value) ^ 2 = (firstReading.residual + -lastReading.residual) ^ 2 :=
      congrArg (fun value : Rational => value ^ 2) split
    _ ≤ 2 * (firstReading.residual ^ 2 + (-lastReading.residual) ^ 2) := add_sq_le_two _ _
    _ = 2 * (firstReading.squared + lastReading.squared) := by
      rw [firstReading.squared_eq, lastReading.squared_eq]
      ring1
    _ < 2 * (firstBudget + lastBudget) :=
      mul_lt_mul_of_pos_left_direct (by decide +kernel) (add_lt_add_direct firstPaid lastPaid)

/-- Compare the paid readings of two actual meshes joined by an indexed retriangulation.

The finite path may subdivide, coarsen, or exchange an interior diagonal.
Both readings keep their original source, sampled curvature and residual.
-/
public theorem EulerComparison.squaredDifference_lt_of_retriangulation
    {otherInput : SectionInput box} {otherPrepared : Prepared otherInput equation}
    {otherSpatialDepth otherExtraDepth : Nat} {otherQuarter : QuarterPeriod.Quadrature}
    {first : CurvatureReading prepared spatialDepth extraDepth quarter}
    {last : CurvatureReading otherPrepared otherSpatialDepth otherExtraDepth otherQuarter}
    (firstReading : EulerComparison first) (lastReading : EulerComparison last)
    {firstBudget lastBudget : Rational}
    (firstPaid : firstReading.squared < firstBudget) (lastPaid : lastReading.squared < lastBudget)
    (path : Retriangulation first.mesh.owner last.mesh.owner) :
    (first.value - last.value) ^ 2 < 2 * (firstBudget + lastBudget) := by
  apply firstReading.squaredDifference_lt_of_euler_eq lastReading firstPaid lastPaid
  rw [first.mesh.euler_eq_owner, last.mesh.euler_eq_owner]
  exact path.euler_eq.symm

/-- Compare two paid readings of the same original equation through actual common subdivisions.

Both subdivision paths use the original indexed triangulations. Their
common endpoint identifies the independent Euler counts, so the two
retained curvature residuals pay the difference of the observations.
-/
public theorem EulerComparison.squaredDifference_lt_of_common
    {otherInput : SectionInput box} {otherPrepared : Prepared otherInput equation}
    {otherSpatialDepth otherExtraDepth : Nat} {otherQuarter : QuarterPeriod.Quadrature}
    {first : CurvatureReading prepared spatialDepth extraDepth quarter}
    {last : CurvatureReading otherPrepared otherSpatialDepth otherExtraDepth otherQuarter}
    (firstReading : EulerComparison first) (lastReading : EulerComparison last)
    {firstBudget lastBudget : Rational}
    (firstPaid : firstReading.squared < firstBudget) (lastPaid : lastReading.squared < lastBudget)
    {targetVertices targetFaces : Nat} {target : Stokes.Triangulation targetVertices targetFaces}
    (firstPath : Subdivision first.mesh.owner target) (lastPath : Subdivision last.mesh.owner target) :
    (first.value - last.value) ^ 2 < 2 * (firstBudget + lastBudget) := by
  apply firstReading.squaredDifference_lt_of_euler_eq lastReading firstPaid lastPaid
  rw [first.mesh.euler_eq_owner, last.mesh.euler_eq_owner]
  exact Subdivision.euler_eq_of_common firstPath lastPath

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
