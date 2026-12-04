module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafTransport
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Check a squared-error request by transporting the original projected atlas -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.ProjectionAttempts

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (OverlapEntry)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {target : Box} {depth : Nat} {samples : AtlasVertices original vertexDepth}
  {attempts : ProjectionAttempts original cornerDepth} {inverse : InverseAtlas samples depth target}

set_option genInjectivity false in
/-- The original projected and inverse atlas share a retained comparison on every actual leaf.

Each source row is clipped at the root and against the exact dyadic
rectangle occurrences. The comparison keeps the signed residuals, tag
obstructions, and paid bounds using those same clips and inverse counts.
-/
public structure Transport (attempts : ProjectionAttempts original cornerDepth)
    (inverse : InverseAtlas samples depth target) where
  /-- The original signed projected clips on the actual dyadic grid. -/
  clipping : AtlasClipping attempts.rows target depth
  /-- Each original row's retained coarse root clip. -/
  root : DependentVector fun i : Fin attempts.rows.length => OverlapEntry (attempts.rows.get i).fan target
  /-- The paid leaf comparisons in the actual axis, target, and ambient leaf order. -/
  leaves : DependentVector fun axis : Fin 3 =>
    DependentVector fun j : Fin (cells (depth + 1) target).length =>
      DependentVector fun leaf : Fin input.partition.leaves.length => clipping.LeafTransport inverse axis j leaf

namespace Transport

/-- Check the complete finite forward-to-census comparison from the two retained preparations. -/
public def build (attempts : ProjectionAttempts original cornerDepth) (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) : Transport attempts (samples := samples) inverse :=
  let clipping := AtlasClipping.build attempts.rows target depth
  let root := DependentVector.ofFn fun i => (attempts.rows.get i).clipRoot target
  let leaves := DependentVector.ofFn fun axis => DependentVector.ofFn fun j =>
    DependentVector.ofFn fun leaf => AtlasClipping.LeafTransport.inspect clipping samples inverse axis j leaf
  ⟨clipping, root, leaves⟩

/-- The allowance from the original projection and the area clipped away at the root. -/
private def sourceAllowance (saved : Transport attempts inverse) : Rational :=
  (attempts.allowance + attempts.outsideAllowance saved.root.get) / quarter.fullTurnDenominator

/-- The sum of the same retained leaf, source, and inverse census allowances. -/
public def allowance (saved : Transport attempts inverse) : Rational :=
  AtlasClipping.countTransportAllowance samples inverse saved.sourceAllowance fun axis j leaf =>
    (((saved.leaves.get axis).get j).get leaf).allowance

/-- The signed difference of the actual projected root clips and the exact weighted inverse counts. -/
public def signedDifference (saved : Transport attempts inverse) : Rational :=
  AtlasClipping.rootFullTurnValue saved.root.get - inverse.countSource quarter

/-- The complete allowance takes the absolute value after summing signed contributions. -/
public def signedAllowance (saved : Transport attempts inverse) : Rational :=
  saved.sourceAllowance + Fraction.abs saved.signedDifference + inverse.weightedCountAllowance quarter

/-- The signed allowance is at most the sum of the original per-leaf bounds. -/
public theorem signedAllowance_le_allowance (saved : Transport attempts inverse) :
    saved.signedAllowance ≤ saved.allowance := by
  unfold signedAllowance allowance signedDifference
  rw [AtlasClipping.countTransportAllowance_eq, ← saved.clipping.fullTurnValue_eq_root saved.root.get]
  have paid := saved.clipping.abs_fullTurnValue_sub_countSource_le samples inverse
    (fun axis j leaf => (((saved.leaves.get axis).get j).get leaf).allowance)
    (fun axis j leaf => (((saved.leaves.get axis).get j).get leaf).paid)
  exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) paid)
    (inverse.weightedCountAllowance_le_countAllowance quarter)

/-- The signed allowance bounds the difference between the actual original reading and its mesh Euler count. -/
public theorem abs_sub_euler_le (saved : Transport attempts inverse)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤ saved.signedAllowance := by
  unfold signedAllowance signedDifference
  rw [← saved.clipping.fullTurnValue_eq_root saved.root.get]
  let forward := saved.clipping.fullTurnValue
  let count := inverse.countSource quarter
  let euler : Rational := original.mesh.euler
  have source := attempts.abs_value_sub_fullTurnValue_le saved.clipping saved.root.get early late
  have countPaid : Fraction.abs (count - euler) ≤ inverse.weightedCountAllowance quarter := by
    unfold euler count
    rw [original.mesh.euler_eq_owner]
    exact inverse.abs_countSource_sub_euler_le_weighted original.mesh.manifold quarter left right bottom top
  change Fraction.abs (original.value - euler) ≤
    saved.sourceAllowance + Fraction.abs (forward - count) + inverse.weightedCountAllowance quarter
  rw [show original.value - euler =
    ((original.value - forward) + (forward - count)) + (count - euler) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct source (Basic.le_refl _))) countPaid)

set_option genInjectivity false in
/-- The exact comparison either pays the requested square or retains a certified finite shortfall. -/
public inductive RequestInspection (saved : Transport attempts inverse) (request : Request) where
  /-- The retained allowance pays the original squared request and certifies the original reading. -/
  | paid (fits : saved.signedAllowance ^ 2 < request.targetSq)
      (result : (original.value - (original.mesh.euler : Rational)) ^ 2 < request.targetSq)
  /-- This exact finite comparison could not pay the request with its retained allowance. -/
  | unresolved (insufficient : request.targetSq ≤ saved.signedAllowance ^ 2)

/-- Check the request with the actual retained original projected and inverse comparison. -/
public def inspect (saved : Transport attempts inverse)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) (request : Request) : RequestInspection saved request := by
  if paid : saved.signedAllowance ^ 2 < request.targetSq then
    have bound := saved.abs_sub_euler_le early late left right bottom top
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
    rw [Bounds.Abs.abs_sq_direct] at squared
    exact .paid paid (squared.trans_lt paid)
  else exact .unresolved (Arithmetic.le_of_not_gt_direct paid)

end Transport

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.ProjectionAttempts
