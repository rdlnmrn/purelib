module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetClippingCover
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetTransport
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Normalization
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafClipEnclosure
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Geometric
/-! # Check the original source against mixed-depth inverse covers on all three charts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.ProjectionAttempts

open AtlasClipping (projectiveSquare projectiveSquare_endpoints)
open GaussMap (chartEquation chartPartition chartPoint)
open GaussMap.Census.Named (DyadicGrid TargetCover)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_add sumFinBalanced sumFinBalanced_eq sumFin_congr sumFin_mul_left sumFin_sub)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (OverlapEntry)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}

/-- Three retained inverse covers of the original mesh and ambient partition in their exact cyclic charts. -/
public abbrev InverseCover (samples : AtlasVertices original vertexDepth) :=
  DependentVector fun axis : Fin 3 =>
    TargetCover (chartEquation axis equation) (chartPartition axis input.partition).partition
      original.mesh.orders (fun vertex => chartPoint axis (samples.val vertex)) projectiveSquare

set_option genInjectivity false in
/-- Exact readback and depth coverage laws for `AdaptiveTransport`. -/
public structure AdaptiveTransportLaws (source : ProjectionAttempts original cornerDepth)
    (samples : AtlasVertices original vertexDepth) (covers : InverseCover samples)
    (root : DependentVector fun i : Fin source.rows.length => OverlapEntry (source.rows.get i).fan projectiveSquare)
    (projected omitted counted : Rational) : Prop where
  /-- The retained root entries are the actual original row clips. -/
  root_eq : ∀ i, root.get i = (source.rows.get i).clipRoot projectiveSquare
  /-- The cached projected total reads the retained exact clips. -/
  projected_eq : projected = AtlasClipping.rootFullTurnValue root.get
  /-- The omitted total folds the same original charted row clips and actual absent cover leaves. -/
  omitted_eq : omitted =
    (sumFin fun i : Fin source.rows.length =>
      (source.rows.get i).coverClipTerm samples (covers.get (source.rows.get i).axis) false) /
        quarter.fullTurnDenominator
  /-- The inverse total uses the original signed leaf counts on each retained chart. -/
  counted_eq : counted = sumFin (fun axis => (covers.get axis).countSource quarter)
  /-- The curvature sample depth covers the original spatial grid. -/
  early : spatialDepth + spatialDepth ≤ extraDepth
  /-- The original projected corner depth covers the same spatial grid. -/
  late : spatialDepth + spatialDepth ≤ cornerDepth

set_option genInjectivity false in
/-- The original clipped source and exact signed inverse counts on the retained mixed-depth cover.

The source keeps the same ordered charted rows and caches their original
root clips. Omitted rectangles contribute actual signed forward clips,
while only accepted inverse entries contribute a weighted signed count.
-/
public structure AdaptiveTransport (source : ProjectionAttempts original cornerDepth)
    (samples : AtlasVertices original vertexDepth) where
  /-- The actual cover for each dominant chart axis. -/
  covers : InverseCover samples
  /-- The same original row root clips as used by the fixed-depth transport. -/
  root : DependentVector fun i : Fin source.rows.length => OverlapEntry (source.rows.get i).fan projectiveSquare
  /-- The cached normalized signed total of those root clips. -/
  projected : Rational
  /-- The signed actual source contribution on omitted inverse rectangles. -/
  omitted : Rational
  /-- The exact signed original inverse counts times the accepted rectangles' retained weights. -/
  counted : Rational
  /-- Exact readback and depth coverage laws for the retained caches. -/
  laws : AdaptiveTransportLaws source samples covers root projected omitted counted

namespace AdaptiveTransport

variable {source : ProjectionAttempts original cornerDepth} {samples : AtlasVertices original vertexDepth}

/-- The retained root entries are the actual original row clips. -/
public theorem root_eq (saved : AdaptiveTransport source samples) :
    ∀ i, saved.root.get i = (source.rows.get i).clipRoot projectiveSquare :=
  saved.laws.root_eq

/-- The cached projected total reads the retained exact clips. -/
public theorem projected_eq (saved : AdaptiveTransport source samples) :
    saved.projected = AtlasClipping.rootFullTurnValue saved.root.get :=
  saved.laws.projected_eq

/-- The omitted total folds the same original charted row clips and actual absent cover leaves. -/
public theorem omitted_eq (saved : AdaptiveTransport source samples) :
    saved.omitted =
      (sumFin fun i : Fin source.rows.length =>
        (source.rows.get i).coverClipTerm samples (saved.covers.get (source.rows.get i).axis) false) /
          quarter.fullTurnDenominator :=
  saved.laws.omitted_eq

/-- The inverse total uses the original signed leaf counts on each retained chart. -/
public theorem counted_eq (saved : AdaptiveTransport source samples) :
    saved.counted = sumFin (fun axis => (saved.covers.get axis).countSource quarter) :=
  saved.laws.counted_eq

/-- The curvature sample depth covers the original spatial grid. -/
public theorem early (saved : AdaptiveTransport source samples) :
    spatialDepth + spatialDepth ≤ extraDepth :=
  saved.laws.early

/-- The original projected corner depth covers the same spatial grid. -/
public theorem late (saved : AdaptiveTransport source samples) :
    spatialDepth + spatialDepth ≤ cornerDepth :=
  saved.laws.late

/-- Clip the original projected rows and evaluate the same accepted inverse entries once. -/
public def build (source : ProjectionAttempts original cornerDepth) (samples : AtlasVertices original vertexDepth)
    (covers : InverseCover samples) (early : spatialDepth + spatialDepth ≤ extraDepth)
    (late : spatialDepth + spatialDepth ≤ cornerDepth) : AdaptiveTransport source samples :=
  let rows := source.rows
  let clips := fun i : Fin rows.length => (rows.get i).clipRoot projectiveSquare
  let root := DependentVector.ofFn clips
  let projected := AtlasClipping.rootFullTurnValue (rows := rows) root.get
  let omitted := (sumFin fun i : Fin rows.length =>
    let row := rows.get i
    row.coverClipTerm samples (covers.get row.axis) false) / quarter.fullTurnDenominator
  let counted := sumFin (fun axis => (covers.get axis).countSource quarter)
  ⟨covers, root, projected, omitted, counted,
    ⟨DependentVector.ofFn_get clips, rfl, rfl, rfl, early, late⟩⟩

/-- The built transport reads the submitted cover on the same original chart. -/
public theorem build_cover (source : ProjectionAttempts original cornerDepth)
    (samples : AtlasVertices original vertexDepth) (covers : InverseCover samples)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (axis : Fin 3) :
    (build source samples covers early late).covers.get axis = covers.get axis := (rfl)

/-- The original signed forward mass on accepted target rectangles. -/
public def accepted (saved : AdaptiveTransport source samples) : Rational :=
  saved.projected - saved.omitted

/-- The accepted source reading is exactly the sum of original clips on the same retained target rectangles. -/
public theorem accepted_eq (saved : AdaptiveTransport source samples) : saved.accepted =
    (sumFin fun i : Fin source.rows.length =>
      (source.rows.get i).coverClipTerm samples (saved.covers.get (source.rows.get i).axis) true) /
        quarter.fullTurnDenominator := by
  let yes (i : Fin source.rows.length) :=
    (source.rows.get i).coverClipTerm samples (saved.covers.get (source.rows.get i).axis) true
  let no (i : Fin source.rows.length) :=
    (source.rows.get i).coverClipTerm samples (saved.covers.get (source.rows.get i).axis) false
  let scale := quarter.fullTurnDenominator
  have weighted : AtlasClipping.rootFullTurnValue saved.root.get = (sumFin yes + sumFin no) / scale := by
    rw [AtlasClipping.rootFullTurnValue_eq, ← sumFin_add]
    apply congrArg (· / scale)
    apply sumFin_congr
    intro i
    rw [saved.root_eq i]
    exact ((source.rows.get i).coverClipTerm_add_omitted samples (saved.covers.get (source.rows.get i).axis)).symm
  unfold accepted
  rw [saved.projected_eq, weighted, saved.omitted_eq]
  change (sumFin yes + sumFin no) / scale - sumFin no / scale = sumFin yes / scale
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Compare exact accepted source and inverse readings, retaining the separately signed omitted forward contribution. -/
public def signedDifference (saved : AdaptiveTransport source samples) : Rational :=
  saved.accepted - saved.counted + saved.omitted

/-- The retained residual is the original signed root clip less the inverse count on this mixed cover. -/
public theorem signedDifference_eq (saved : AdaptiveTransport source samples) :
    saved.signedDifference = AtlasClipping.rootFullTurnValue saved.root.get - saved.counted := by
  unfold signedDifference accepted
  rw [saved.projected_eq]
  ring1

/-- Pay the original projection and the actual mass clipped away outside the projective square. -/
public def sourceAllowance (saved : AdaptiveTransport source samples) : Rational :=
  (source.allowanceParallel + source.outsideAllowance saved.root.get) / quarter.fullTurnDenominator

/-- Compare the original curvature observation with the cached original source clips. -/
public theorem abs_value_sub_projected_le (saved : AdaptiveTransport source samples) :
    Fraction.abs (original.value - saved.projected) ≤ saved.sourceAllowance := by
  let fixed := AtlasClipping.build source.rows projectiveSquare 0
  have paid := source.abs_value_sub_fullTurnValue_le fixed saved.root.get saved.early saved.late
  rw [fixed.fullTurnValue_eq_root] at paid
  rw [saved.projected_eq, sourceAllowance, source.allowanceParallel_eq]
  exact paid

/-- Choose a normalization depth at least as large as every retained cover depth. -/
public def normalizationDepth (saved : AdaptiveTransport source samples) : Nat :=
  saved.covers.maximum fun _ cover => cover.depth

/-- Add the retagging allowance of every actual accepted inverse rectangle. -/
public def retagAllowance (saved : AdaptiveTransport source samples) : Rational :=
  sumFin (fun axis => (saved.covers.get axis).retagAllowance quarter)

/-- A common width of accepted rectangles pays the three actual retagging charges. -/
public theorem retagAllowance_le_acceptedWidth (saved : AdaptiveTransport source samples) {width : Rational}
    (bounded : ∀ axis, (saved.covers.get axis).acceptedWidth ≤ width) :
    saved.retagAllowance ≤ 84 * width * boxContent projectiveSquare := by
  have area := boxContent_nonneg projectiveSquare
  unfold retagAllowance
  calc
    _ ≤ sumFin (fun _ : Fin 3 => 28 * width * boxContent projectiveSquare) := sumFin_le fun axis =>
      ((saved.covers.get axis).retagAllowance_le_acceptedWidth quarter).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (bounded axis) (by decide +kernel)) area)
    _ = _ := by
      rw [sum_constant]
      change (3 : Rational) * (28 * width * boxContent projectiveSquare) = _
      ring1

/-- Pay only the absent inverse target area, independently of signed omitted source clips. -/
public def omittedTargetAllowance (saved : AdaptiveTransport source samples) : Rational :=
  sumFin (fun axis => 2 * (saved.covers.get axis).omittedContent / quarter.fullTurnDenominator)

/-- The three chart normalization errors use the actual retained quarter grid and full-turn denominator. -/
public def normalizationAllowance (_saved : AdaptiveTransport source samples) : Rational :=
  3 * DyadicGrid.normalizationQuarterAllowance quarter

/-- The count-to-Euler allowance preserves distinct retagging, inverse omission and normalization terms. -/
public def inverseAllowance (saved : AdaptiveTransport source samples) : Rational :=
  Fraction.abs (original.mesh.euler : Rational) *
    (saved.retagAllowance + saved.omittedTargetAllowance + saved.normalizationAllowance)

/-- A coordinate of any point in the exact normalized projective square has magnitude at most one. -/
private theorem projectiveSquare_bounded (p : Point Rational) (inside : projectiveSquare.Contains ⟨p.x, p.y⟩) :
    Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1 := by
  have coordinate {x : Rational} (lower : -1 ≤ x) (upper : x ≤ 1) : Fraction.abs x ≤ 1 := by
    change max x (-x) ≤ 1
    exact Basic.max_le upper ((Arithmetic.neg_le_neg_direct lower).trans_eq (by decide +kernel))
  have ends := projectiveSquare_endpoints
  exact ⟨coordinate (ends.1 ▸ inside.1) (ends.2.1 ▸ inside.2.1),
    coordinate (ends.2.2.1 ▸ inside.2.2.1) (ends.2.2.2 ▸ inside.2.2.2)⟩

/-- The same original retained counts can use any sufficiently fine hypothetical normalization grid. -/
public theorem abs_counted_sub_euler_le_at_depth (saved : AdaptiveTransport source samples)
    (comparisonDepth : Nat) (enough : saved.normalizationDepth ≤ comparisonDepth) :
    Fraction.abs (saved.counted - (original.mesh.euler : Rational)) ≤
      Fraction.abs (original.mesh.euler : Rational) * (saved.retagAllowance + saved.omittedTargetAllowance +
        3 * DyadicGrid.normalizationAllowance projectiveSquare comparisonDepth quarter) := by
  let euler : Rational := original.mesh.euler
  let weight := DyadicGrid.targetWeight (comparisonDepth + 1) projectiveSquare quarter
  let normal := DyadicGrid.normalizationAllowance projectiveSquare comparisonDepth quarter
  let cover := fun axis => saved.covers.get axis
  let observed := fun axis => (cover axis).countSource quarter
  have ends := projectiveSquare_endpoints
  have normalized : Fraction.abs (weight - 1 / 3) ≤ normal :=
    DyadicGrid.abs_targetWeight_sub_third_le projectiveSquare comparisonDepth quarter
      ends.1 ends.2.1 ends.2.2.1 ends.2.2.2
  have reference (axis : Fin 3) : Fraction.abs (observed axis - euler * weight) ≤
      Fraction.abs euler * (cover axis).allowance quarter := by
    have deep := (saved.covers.get_le_maximum (fun _ cover => cover.depth) axis).trans
      (enough.trans (Nat.le_succ comparisonDepth))
    have paid := (cover axis).abs_countSource_sub_fine_euler_le original.mesh.manifold
      (comparisonDepth + 1) deep quarter projectiveSquare_bounded
    change Fraction.abs ((cover axis).countSource quarter - (original.mesh.euler : Rational) * weight) ≤
      Fraction.abs (original.mesh.euler : Rational) * (cover axis).allowance quarter
    rw [original.mesh.euler_eq_owner]
    exact paid
  have axisPaid (axis : Fin 3) : Fraction.abs (observed axis - euler * (1 / 3)) ≤
      Fraction.abs euler * ((cover axis).allowance quarter + normal) := by
    have rate := Arithmetic.mul_le_mul_of_nonneg_left_direct normalized (Arithmetic.abs_nonneg_direct euler)
    rw [← Bounds.Abs.abs_mul_direct] at rate
    rw [show observed axis - euler * (1 / 3) =
      (observed axis - euler * weight) + euler * (weight - 1 / 3) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct (reference axis) rate).trans_eq (by ring1))
  have thirds : sumFin (fun _ : Fin 3 => euler * (1 / 3)) = euler := by
    rw [sum_constant]
    change (3 : Rational) * (euler * (1 / 3)) = euler
    rw [show (3 : Rational) * (euler * (1 / 3)) = euler * ((1 / 3) * 3) by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel : (3 : Rational) ≠ 0),
      Fraction.Field.mul_one_direct]
  have allowance : sumFin (fun axis => Fraction.abs euler * ((cover axis).allowance quarter + normal)) =
      Fraction.abs euler * (saved.retagAllowance + saved.omittedTargetAllowance + 3 * normal) := by
    rw [sumFin_mul_left]
    apply congrArg (Fraction.abs euler * ·)
    unfold retagAllowance omittedTargetAllowance
    -- The two local geometric terms and the common normalization retain their original sums.
    rw [sumFin_add, sum_constant]
    apply congrArg (· + 3 * normal)
    rw [← sumFin_add]
    exact sumFin_congr (fun axis => (cover axis).allowance_eq quarter)
  rw [saved.counted_eq]
  change Fraction.abs (sumFin observed - euler) ≤ _
  rw [← thirds, ← sumFin_sub]
  exact (abs_sumFin_le _).trans ((sumFin_le axisPaid).trans_eq allowance)

/-- The tighter inverse charge is bounded by the original depth-dependent charge. -/
public theorem inverseAllowance_le_spatialComparison (saved : AdaptiveTransport source samples) :
    saved.inverseAllowance ≤
      Fraction.abs (original.mesh.euler : Rational) * (saved.retagAllowance + saved.omittedTargetAllowance +
        3 * DyadicGrid.normalizationAllowance projectiveSquare saved.normalizationDepth quarter) := by
  let spatial := DyadicGrid.normalizationSpatialRate projectiveSquare quarter *
    (1 / 2 : Rational) ^ saved.normalizationDepth
  have nonnegative : 0 ≤ spatial := Arithmetic.mul_nonneg_direct
    (DyadicGrid.normalizationSpatialRate_nonnegative projectiveSquare quarter)
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have added := Arithmetic.add_le_add_direct
    (Basic.le_refl (DyadicGrid.normalizationQuarterAllowance quarter)) nonnegative
  rw [Fraction.Field.add_comm (DyadicGrid.normalizationQuarterAllowance quarter) 0,
    Fraction.Field.zero_add] at added
  unfold inverseAllowance normalizationAllowance
  rw [DyadicGrid.normalizationAllowance_eq_split]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct (Basic.le_refl _)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide +kernel))) (Arithmetic.abs_nonneg_direct _)

/-- An arbitrarily fine finite comparison removes the spatial normalization error.

The retained count, accepted retagging, omitted rectangles and auxiliary
period are held fixed. A finite depth chosen using rational slack proves
the inequality without building a new inverse cover.
-/
public theorem abs_counted_sub_euler_le (saved : AdaptiveTransport source samples) :
    Fraction.abs (saved.counted - (original.mesh.euler : Rational)) ≤ saved.inverseAllowance := by
  let euler : Rational := original.mesh.euler
  let depth := saved.normalizationDepth
  let spatial := DyadicGrid.normalizationSpatialRate projectiveSquare quarter
  let half := (1 / 2 : Rational) ^ depth
  let remainder := Fraction.abs euler * 3 * spatial * half
  have positive : 0 ≤ remainder := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct euler)
      (by decide +kernel)) (DyadicGrid.normalizationSpatialRate_nonnegative projectiveSquare quarter))
    (Arithmetic.pow_nonneg_direct (by decide +kernel) depth)
  apply le_of_le_add_quarterRadius _ _ remainder positive
  intro stage
  have enough : depth ≤ depth + stage + stage := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have paid := saved.abs_counted_sub_euler_le_at_depth (depth + stage + stage) enough
  rw [DyadicGrid.normalizationAllowance_eq_split] at paid
  refine paid.trans_eq ?_
  unfold inverseAllowance normalizationAllowance
  rw [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq, pow_add, pow_add]
  unfold remainder half
  ring1

/-- Add the original signed residual and retained inverse allowance to a source allowance. -/
private def combinedAllowance (saved : AdaptiveTransport source samples) (sourceBound inverse : Rational) :
    Rational :=
  sourceBound + Fraction.abs saved.signedDifference + inverse

/-- The source loss, complete signed residual and inverse comparison pay the original observation. -/
public def signedAllowance (saved : AdaptiveTransport source samples) : Rational :=
  saved.combinedAllowance saved.sourceAllowance saved.inverseAllowance

/-- An inverse count bound pays the original reading with the same exact source and signed difference. -/
private theorem abs_sub_euler_le_of_inverse (saved : AdaptiveTransport source samples) {inverseBound : Rational}
    (inversePaid : Fraction.abs (saved.counted - (original.mesh.euler : Rational)) ≤ inverseBound) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤
      saved.sourceAllowance + Fraction.abs saved.signedDifference + inverseBound := by
  let euler : Rational := original.mesh.euler
  have reading : saved.signedDifference = saved.projected - saved.counted :=
    saved.signedDifference_eq.trans (congrArg (· - saved.counted) saved.projected_eq.symm)
  rw [reading, show original.value - euler =
    ((original.value - saved.projected) + (saved.projected - saved.counted)) + (saved.counted - euler) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((Bounds.Abs.abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct saved.abs_value_sub_projected_le (Basic.le_refl _)))
    inversePaid)

/-- The rational adaptive allowance pays the original curvature reading against its own mesh Euler count. -/
public theorem abs_sub_euler_le (saved : AdaptiveTransport source samples) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤ saved.signedAllowance :=
  saved.abs_sub_euler_le_of_inverse saved.abs_counted_sub_euler_le

/-- The exact signed comparison charges independent of auxiliary normalization. -/
public def remainingAllowance (saved : AdaptiveTransport source samples) : Rational :=
  saved.sourceAllowance + Fraction.abs saved.signedDifference +
    Fraction.abs (original.mesh.euler : Rational) * (saved.retagAllowance + saved.omittedTargetAllowance)

/-- Combine supplied forward, signed residual, accepted width, and omitted charge rates. -/
public def remainingRate (_saved : AdaptiveTransport source samples)
    (forward signed width omitted : Rational) : Rational :=
  forward + signed + Fraction.abs (original.mesh.euler : Rational) *
    (84 * width * boxContent projectiveSquare + omitted)

/-- The other original charges obey a common dyadic rate when the retained margins provide these bounds.

The width is measured only over accepted inverse rectangles. The
original forward clipping loss, complete signed residual, and omitted
inverse charge retain separate sufficient bounds at the same stage.
-/
public theorem remainingAllowance_le_rate (saved : AdaptiveTransport source samples) (stage : Nat)
    {forward signed width omitted : Rational}
    (sourcePaid : saved.sourceAllowance ≤ forward * (1 / 2 : Rational) ^ stage)
    (signedPaid : Fraction.abs saved.signedDifference ≤ signed * (1 / 2 : Rational) ^ stage)
    (widthPaid : ∀ axis, (saved.covers.get axis).acceptedWidth ≤ width * (1 / 2 : Rational) ^ stage)
    (omittedPaid : saved.omittedTargetAllowance ≤ omitted * (1 / 2 : Rational) ^ stage) :
    saved.remainingAllowance ≤ saved.remainingRate forward signed width omitted * (1 / 2 : Rational) ^ stage := by
  have retagged := saved.retagAllowance_le_acceptedWidth widthPaid
  have inverse := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct retagged omittedPaid)
    (Arithmetic.abs_nonneg_direct (original.mesh.euler : Rational))
  unfold remainingAllowance remainingRate
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct sourcePaid signedPaid) inverse).trans_eq (by ring1)

/-- The only removed charge is the auxiliary normalization of the same three inverse charts. -/
public theorem signedAllowance_eq (saved : AdaptiveTransport source samples) :
    saved.signedAllowance = saved.remainingAllowance +
      (3 * Fraction.abs (original.mesh.euler : Rational)) * DyadicGrid.normalizationQuarterAllowance quarter := by
  unfold signedAllowance combinedAllowance inverseAllowance normalizationAllowance remainingAllowance
  ring1

/-- Choose positive linear headroom from a squared request and the retained nonnormalization cap. -/
private def quarterSlack (request : Request) (assigned : Rational) : Rational :=
  min 1 (((request.targetSq - assigned ^ 2) / 2) / (2 * assigned + 1))

/-- The retained linear headroom is positive and fits the original squared request. -/
private theorem quarterSlack_fits (request : Request) {assigned : Rational} (nonnegative : 0 ≤ assigned)
    (headroom : assigned ^ 2 < request.targetSq) :
    0 < quarterSlack request assigned ∧ (assigned + quarterSlack request assigned) ^ 2 < request.targetSq := by
  let gap := request.targetSq - assigned ^ 2
  let denominator := 2 * assigned + 1
  let slack := quarterSlack request assigned
  have gapPositive : 0 < gap := Arithmetic.sub_pos_direct headroom
  have denominatorPositive : 0 < denominator := by
    unfold denominator
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1)
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) nonnegative)).trans_eq (by ring1)
  have halfPositive := Field.div_pos_direct gapPositive (by decide +kernel : (0 : Rational) < 2)
  have slackPositive : 0 < slack := Basic.lt_min (by decide +kernel)
    (Field.div_pos_direct halfPositive denominatorPositive)
  have atMostOne : slack ≤ 1 := Basic.min_le_left _ _
  have scaled : slack * denominator ≤ gap / 2 :=
    (Field.le_div_iff_pos denominatorPositive).mp (Basic.min_le_right _ _)
  refine ⟨slackPositive, ?_⟩
  calc
    _ = assigned ^ 2 + slack * (2 * assigned + slack) := by ring1
    _ ≤ assigned ^ 2 + slack * denominator := Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl _) atMostOne) slackPositive.le)
    _ ≤ assigned ^ 2 + gap / 2 := Arithmetic.add_le_add_direct (Basic.le_refl _) scaled
    _ < assigned ^ 2 + gap := Arithmetic.add_lt_add_left_direct (Field.half_lt_self gapPositive) _
    _ = _ := by unfold gap; ring1

/-- Select an auxiliary normalization depth using the original squared request and original mesh count. -/
public def quarterDepthFor (_saved : AdaptiveTransport source samples) (request : Request)
    (assigned : Rational) : Nat :=
  DyadicGrid.normalizationQuarterDepthFor (3 * Fraction.abs (original.mesh.euler : Rational))
    (quarterSlack request assigned)

/-- The ordinary signed allowance pays the request when its other charges fit and the auxiliary depth suffices.

The headroom is computed directly from the squared request and the
supplied nonnormalization cap. The actual signed source, accepted inverse
retagging and omitted target cases remain in the checked finite cap.
-/
public theorem signedAllowance_sq_lt_at_quarterDepth (saved : AdaptiveTransport source samples) (request : Request)
    {assigned : Rational} (nonnegative : 0 ≤ assigned) (headroom : assigned ^ 2 < request.targetSq)
    (reserved : saved.remainingAllowance ≤ assigned)
    (sufficient : saved.quarterDepthFor request assigned ≤ quarter.depth) :
    saved.signedAllowance ^ 2 < request.targetSq := by
  let multiplier := 3 * Fraction.abs (original.mesh.euler : Rational)
  have multiplierNonnegative : 0 ≤ multiplier :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.abs_nonneg_direct _)
  have fits := quarterSlack_fits request nonnegative headroom
  have normalized := DyadicGrid.scaled_normalizationQuarterAllowance_lt_of_depth quarter
    multiplierNonnegative fits.1 sufficient
  have paid : saved.signedAllowance ≤ assigned + quarterSlack request assigned := by
    rw [saved.signedAllowance_eq]
    exact Arithmetic.add_le_add_direct reserved normalized.le
  have nonnegativeAllowance := (Arithmetic.abs_nonneg_direct _).trans saved.abs_sub_euler_le
  exact (Arithmetic.pow_le_pow_direct nonnegativeAllowance paid 2).trans_lt fits.2

/-- A single original face allowance in the same full-turn units as the complete request. -/
public def faceContribution (_saved : AdaptiveTransport source samples) (face : Fin prepared.flat.faceCount) :
    Rational :=
  source.faceAllowance face / quarter.fullTurnDenominator

/-- Every original face contribution is a nonnegative lower bound for the accumulated allowance. -/
public theorem faceContribution_bounds (saved : AdaptiveTransport source samples)
    (face : Fin prepared.flat.faceCount) :
    0 ≤ saved.faceContribution face ∧ saved.faceContribution face ≤ saved.signedAllowance := by
  have denominator : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have bounds := source.faceAllowance_bounds saved.early saved.late face
  have outside := source.outsideAllowance_nonnegative saved.root.get
  have inverse : 0 ≤ saved.inverseAllowance :=
    (Arithmetic.abs_nonneg_direct _).trans saved.abs_counted_sub_euler_le
  refine ⟨?_, ?_⟩
  · unfold faceContribution
    rw [← Fraction.Field.zero_div_direct quarter.fullTurnDenominator]
    exact Field.divide_mono bounds.1 denominator
  · have sourceBound : saved.faceContribution face ≤ saved.sourceAllowance := by
      unfold faceContribution sourceAllowance
      rw [source.allowanceParallel_eq]
      exact Field.divide_mono (calc
        source.faceAllowance face = source.faceAllowance face + 0 := by ring1
        _ ≤ source.allowance + source.outsideAllowance saved.root.get :=
          Arithmetic.add_le_add_direct bounds.2 outside) denominator
    apply sourceBound.trans
    unfold signedAllowance combinedAllowance
    calc
      saved.sourceAllowance = (saved.sourceAllowance + 0) + 0 := by ring1
      _ ≤ (saved.sourceAllowance + Fraction.abs saved.signedDifference) + saved.inverseAllowance :=
        Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.abs_nonneg_direct _)) inverse

/-- The retained inverse charge alone lower-bounds the full squared allowance. -/
private theorem inverseAllowance_sq_le (saved : AdaptiveTransport source samples) :
    saved.inverseAllowance ^ 2 ≤ saved.signedAllowance ^ 2 := by
  have nonnegative := (Arithmetic.abs_nonneg_direct _).trans saved.abs_counted_sub_euler_le
  have sourceNonnegative := (Arithmetic.abs_nonneg_direct _).trans saved.abs_value_sub_projected_le
  apply Arithmetic.pow_le_pow_direct nonnegative _ 2
  unfold signedAllowance combinedAllowance
  calc
    saved.inverseAllowance = (0 + 0) + saved.inverseAllowance := by ring1
    _ ≤ (saved.sourceAllowance + Fraction.abs saved.signedDifference) + saved.inverseAllowance :=
      Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct sourceNonnegative (Arithmetic.abs_nonneg_direct _)) (Basic.le_refl _)

/-- Combine the original envelope bank with the supplied inverse comparison. -/
private def envelopeUsingInverse (saved : AdaptiveTransport source samples)
    (faces : DependentVector (fun _ : Fin prepared.flat.faceCount => Rational)) (inverse : Rational) : Rational :=
  saved.combinedAllowance
    ((sumFinBalanced faces.get + source.outsideAllowance saved.root.get) / quarter.fullTurnDenominator) inverse

/-- Combine the original envelope bank with the clipping, signed residual, and inverse terms. -/
public def signedEnvelope (saved : AdaptiveTransport source samples)
    (faces : DependentVector (fun _ : Fin prepared.flat.faceCount => Rational)) : Rational :=
  saved.envelopeUsingInverse faces saved.inverseAllowance

set_option genInjectivity false in
/-- A coarse payment observation retaining every original face envelope and its exact aggregate. -/
public structure RequestEnvelope (saved : AdaptiveTransport source samples) where
  /-- The envelope values at the original physical face indices. -/
  faces : DependentVector (fun _ : Fin prepared.flat.faceCount => Rational)
  /-- Each retained value is the coarse allowance on its own original face. -/
  faces_eq : faces = DependentVector.ofFn source.faceEnvelope
  /-- The full normalized envelope using the same retained transport. -/
  value : Rational
  /-- The aggregate is read from this exact original face bank and its original inverse observations. -/
  value_eq : value = saved.signedEnvelope faces

/-- Evaluate the coarse source bank with the already read exact inverse allowance. -/
private def readEnvelopeUsingInverse (saved : AdaptiveTransport source samples) (inverse : Rational)
    (inverse_eq : inverse = saved.inverseAllowance) : RequestEnvelope saved :=
  let read := source.allowanceEnvelopeFaces
  ⟨read.val, read.property, saved.envelopeUsingInverse read.val inverse,
    congrArg (saved.envelopeUsingInverse read.val) inverse_eq⟩

/-- Evaluate the coarse source bank and its aggregate without forcing the competing analytic rates. -/
public def readEnvelope (saved : AdaptiveTransport source samples) : RequestEnvelope saved :=
  saved.readEnvelopeUsingInverse saved.inverseAllowance rfl

/-- A coarse envelope can pay the ordinary allowance of the same original transport. -/
public theorem RequestEnvelope.signedAllowance_le {saved : AdaptiveTransport source samples}
    (envelope : RequestEnvelope saved) : saved.signedAllowance ≤ envelope.value := by
  rw [envelope.value_eq]
  unfold signedAllowance sourceAllowance signedEnvelope envelopeUsingInverse combinedAllowance
  rw [sumFinBalanced_eq]
  have positive : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have sourcePaid := source.allowanceParallel_le_envelopes envelope.faces envelope.faces_eq
  have outside := Basic.le_refl (source.outsideAllowance saved.root.get)
  have normalized := Field.divide_mono (Arithmetic.add_le_add_direct sourcePaid outside) positive
  exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct normalized (Basic.le_refl _)) (Basic.le_refl _)

/-- A paid envelope implies the original exact allowance meets the same request. -/
private theorem RequestEnvelope.fits {saved : AdaptiveTransport source samples}
    (envelope : RequestEnvelope saved) {request : Request} (fits : envelope.value ^ 2 < request.targetSq) :
    saved.signedAllowance ^ 2 < request.targetSq := by
  have nonnegative := (Arithmetic.abs_nonneg_direct _).trans saved.abs_sub_euler_le
  exact (Arithmetic.pow_le_pow_direct nonnegative envelope.signedAllowance_le 2).trans_lt fits

set_option genInjectivity false in
/-- The adaptive request either pays the original squared error or retains this attempt's finite shortfall. -/
public inductive RequestInspection (saved : AdaptiveTransport source samples) (request : Request) where
  /-- The retained allowance meets the original request and certifies its actual curvature value. -/
  | paid (fits : saved.signedAllowance ^ 2 < request.targetSq)
      (result : (original.value - (original.mesh.euler : Rational)) ^ 2 < request.targetSq)
  /-- The retained clips, census and allowance do not meet the selected finite request. -/
  | unresolved (insufficient : request.targetSq ≤ saved.signedAllowance ^ 2)
  /-- The exact retained inverse charge exhausts the request before reading the remaining source charges. -/
  | unresolvedInverse (contribution : Rational) (contribution_eq : contribution = saved.inverseAllowance)
      (shortfall : request.targetSq ≤ contribution ^ 2)
      (insufficient : request.targetSq ≤ saved.signedAllowance ^ 2)
  /-- The original face already exceeds the squared request. Other charges still await evaluation. -/
  | unresolvedFace (face : Fin prepared.flat.faceCount) (contribution : Rational)
      (contribution_eq : contribution = saved.faceContribution face)
      (shortfall : request.targetSq ≤ contribution ^ 2)
      (unread : List (Fin prepared.flat.faceCount)) (unread_iff : ∀ index, index ∈ unread ↔ index ≠ face)
      (insufficient : request.targetSq ≤ saved.signedAllowance ^ 2)

/-- The original exact squared allowance pays the original curvature result. -/
private def paid (saved : AdaptiveTransport source samples) (request : Request)
    (fits : saved.signedAllowance ^ 2 < request.targetSq) : RequestInspection saved request := by
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) saved.abs_sub_euler_le 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact .paid fits (squared.trans_lt fits)

/-- Read a shortfall caused by the exact original inverse charge on its own. -/
private def inverseShortfall (saved : AdaptiveTransport source samples) (request : Request)
    (inverse : Rational) (inverse_eq : inverse = saved.inverseAllowance)
    (shortfall : request.targetSq ≤ inverse ^ 2) : RequestInspection saved request :=
  .unresolvedInverse inverse inverse_eq shortfall (shortfall.trans
    ((congrArg (fun amount : Rational => amount ^ 2) inverse_eq).trans_le saved.inverseAllowance_sq_le))

/-- Check the complete original allowances using the already read inverse charge. -/
private def checkTotal (saved : AdaptiveTransport source samples) (request : Request)
    (inverse : Rational) (inverse_eq : inverse = saved.inverseAllowance) : RequestInspection saved request :=
  if fits : saved.combinedAllowance saved.sourceAllowance inverse ^ 2 < request.targetSq then
    saved.paid request (by rw [signedAllowance, ← inverse_eq]; exact fits)
  else .unresolved (by rw [signedAllowance, ← inverse_eq]; exact Arithmetic.le_of_not_gt_direct fits)

/-- Retain the first original face when its own contribution already exhausts the request. -/
public def firstFaceShortfall? (saved : AdaptiveTransport source samples) (request : Request) :
    Option (RequestInspection saved request) :=
  if present : 0 < prepared.flat.faceCount then
    let face : Fin prepared.flat.faceCount := ⟨0, present⟩
    let contribution := saved.faceContribution face
    if shortfall : request.targetSq ≤ contribution ^ 2 then
      let unread := (List.ofFn (fun index : Fin prepared.flat.faceCount => index)).filter
        (fun index => decide (index ≠ face))
      some (.unresolvedFace face contribution rfl shortfall unread (fun index => by
        constructor
        · intro contained
          exact of_decide_eq_true (Filter.mem_filter.mp contained).2
        · intro different
          exact Filter.mem_filter.mpr
            ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true different⟩)
        (shortfall.trans (Arithmetic.pow_le_pow_direct (saved.faceContribution_bounds face).1
          (saved.faceContribution_bounds face).2 2)))
    else none
  else none

/-- Check the original squared request through the original complete comparison. -/
public def check (saved : AdaptiveTransport source samples) (request : Request) :
    RequestInspection saved request :=
  match saved.firstFaceShortfall? request with
  | some stopped => stopped
  | none =>
    let inverse := saved.inverseAllowance
    if shortfall : request.targetSq ≤ inverse ^ 2 then saved.inverseShortfall request inverse rfl shortfall
    else saved.checkTotal request inverse rfl

/-- A sufficient total allowance rules out a shortfall on the first original face. -/
private theorem firstFaceShortfall_none_of_paid (saved : AdaptiveTransport source samples) (request : Request)
    (fits : saved.signedAllowance ^ 2 < request.targetSq) : saved.firstFaceShortfall? request = none := by
  unfold firstFaceShortfall?
  by_cases present : 0 < prepared.flat.faceCount
  · rw [dite_eq_left present]
    dsimp only
    let face : Fin prepared.flat.faceCount := ⟨0, present⟩
    have bound := saved.faceContribution_bounds face
    have squared := Arithmetic.pow_le_pow_direct bound.1 bound.2 2
    have full : ¬ request.targetSq ≤ saved.faceContribution face ^ 2 := fun shortfall =>
      fits.2 (shortfall.trans squared)
    rw [dite_eq_right full]
  · rw [dite_eq_right present]

/-- The ordinary checker returns its original typed payment when the tightened allowance fits. -/
public theorem check_paid_of_signedAllowance (saved : AdaptiveTransport source samples) (request : Request)
    (fits : saved.signedAllowance ^ 2 < request.targetSq) :
    ∃ result, saved.check request = RequestInspection.paid fits result := by
  have inverseFits : ¬ request.targetSq ≤ saved.inverseAllowance ^ 2 := fun shortfall =>
    fits.2 (shortfall.trans saved.inverseAllowance_sq_le)
  have fullFits : saved.combinedAllowance saved.sourceAllowance saved.inverseAllowance ^ 2 < request.targetSq :=
    fits
  rw [check, saved.firstFaceShortfall_none_of_paid request fits, dite_eq_right inverseFits,
    checkTotal, dite_eq_left fullFits]
  unfold paid
  exact ⟨_, rfl⟩

/-- The selected auxiliary depth certifies payment through the ordinary adaptive request checker. -/
public theorem check_paid_at_quarterDepth (saved : AdaptiveTransport source samples) (request : Request)
    {assigned : Rational} (nonnegative : 0 ≤ assigned) (headroom : assigned ^ 2 < request.targetSq)
    (reserved : saved.remainingAllowance ≤ assigned)
    (sufficient : saved.quarterDepthFor request assigned ≤ quarter.depth) :
    ∃ fits result, saved.check request = RequestInspection.paid fits result := by
  let fits := saved.signedAllowance_sq_lt_at_quarterDepth request nonnegative headroom reserved sufficient
  obtain ⟨result, exactOutcome⟩ := saved.check_paid_of_signedAllowance request fits
  exact ⟨fits, result, exactOutcome⟩

/-- Supplied margins determine a sufficient common depth for the original adaptive request.

The finite geometric selector budgets the original source and inverse
terms from their actual covers. The separate quarter selector pays
normalization using the same assigned cap and original squared request.
-/
public theorem check_paid_at_jointDepth (saved : AdaptiveTransport source samples) (request : Request) (stage : Nat)
    {assigned forward signed width omitted : Rational} (reservedPositive : 0 < assigned)
    (headroom : assigned ^ 2 < request.targetSq)
    (nonnegative : 0 ≤ saved.remainingRate forward signed width omitted)
    (depth : Depth.geometricDepth (saved.remainingRate forward signed width omitted) assigned ≤ stage)
    (sourcePaid : saved.sourceAllowance ≤ forward * (1 / 2 : Rational) ^ stage)
    (signedPaid : Fraction.abs saved.signedDifference ≤ signed * (1 / 2 : Rational) ^ stage)
    (widthPaid : ∀ axis, (saved.covers.get axis).acceptedWidth ≤ width * (1 / 2 : Rational) ^ stage)
    (omittedPaid : saved.omittedTargetAllowance ≤ omitted * (1 / 2 : Rational) ^ stage)
    (quarterDepth : saved.quarterDepthFor request assigned ≤ quarter.depth) :
    ∃ fits result, saved.check request = RequestInspection.paid fits result := by
  let rate := saved.remainingRate forward signed width omitted
  have sufficient := Depth.geometricDepth_sufficient nonnegative reservedPositive
  have compared := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    (by decide +kernel : (1 / 2 : Rational) ≤ 2 / 3) stage
  have later := Depth.power_antitone (by decide +kernel : (0 : Rational) ≤ 2 / 3)
    (by decide +kernel : (2 / 3 : Rational) ≤ 1) depth
  have chosen : rate * (1 / 2 : Rational) ^ stage ≤ assigned := by
    rw [Fraction.Field.mul_comm]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (compared.trans later) nonnegative).trans sufficient
  exact saved.check_paid_at_quarterDepth request reservedPositive.le headroom
    ((saved.remainingAllowance_le_rate stage sourcePaid signedPaid widthPaid omittedPaid).trans chosen) quarterDepth

set_option genInjectivity false in
/-- Retain which exact step decided the original squared request.

The coarse observation is kept on both outcomes that used it. A failed
coarse comparison says that its own value exceeded the request and keeps
the outcome of the complete original check.
-/
public inductive EnvelopeProgress (saved : AdaptiveTransport source samples) (request : Request) where
  /-- One original source face already certifies the same final shortfall. -/
  | firstFace (stopped : RequestInspection saved request) (same : saved.firstFaceShortfall? request = some stopped)
  /-- The exact original inverse charge decides the request before the envelope is built. -/
  | inverse (contribution : Rational) (contribution_eq : contribution = saved.inverseAllowance)
      (shortfall : request.targetSq ≤ contribution ^ 2)
  /-- The full retained coarse envelope pays the original request. -/
  | accepted (envelope : RequestEnvelope saved) (fits : envelope.value ^ 2 < request.targetSq)
  /-- The retained coarse envelope is too large, and the original complete check decides. -/
  | fallback (envelope : RequestEnvelope saved) (tooLarge : request.targetSq ≤ envelope.value ^ 2)
      (full : RequestInspection saved request)

/-- Read the original request outcome from the exact stage that discharged its comparison. -/
public def EnvelopeProgress.result {saved : AdaptiveTransport source samples} {request : Request}
    (progress : EnvelopeProgress saved request) : RequestInspection saved request :=
  match progress with
  | .firstFace stopped _ => stopped
  | .inverse contribution exactContribution shortfall =>
    saved.inverseShortfall request contribution exactContribution shortfall
  | .accepted envelope fits => saved.paid request (envelope.fits fits)
  | .fallback _ _ full => full

/-- Check a source face and the inverse charge before evaluating the coarse source envelope.

The exact inverse allowance is computed at most once and passed to the
envelope or complete comparison when it does not exhaust the request.
-/
public def checkUsingEnvelope (saved : AdaptiveTransport source samples) (request : Request) :
    EnvelopeProgress saved request :=
  match same : saved.firstFaceShortfall? request with
  | some stopped => .firstFace stopped same
  | none =>
    let inverse := saved.inverseAllowance
    if shortfall : request.targetSq ≤ inverse ^ 2 then .inverse inverse rfl shortfall
    else
      let envelope := saved.readEnvelopeUsingInverse inverse rfl
      if fits : envelope.value ^ 2 < request.targetSq then .accepted envelope fits
      else .fallback envelope (Arithmetic.le_of_not_gt_direct fits) (saved.checkTotal request inverse rfl)

/-- Envelope evaluation returns the exact ordinary result on the same saved request. -/
public theorem checkUsingEnvelope_result (saved : AdaptiveTransport source samples) (request : Request) :
    (saved.checkUsingEnvelope request).result = saved.check request := by
  unfold checkUsingEnvelope check
  split
  · rename_i stopped same
    change stopped = _
    rw [same]
  · rename_i same
    rw [same]
    dsimp only
    split
    · rfl
    · split
      · rename_i fits
        have original : saved.combinedAllowance saved.sourceAllowance saved.inverseAllowance ^ 2 <
            request.targetSq := saved.readEnvelope.fits fits
        unfold EnvelopeProgress.result checkTotal
        rw [dite_eq_left original]
      · exact (rfl)

end AdaptiveTransport

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.ProjectionAttempts
