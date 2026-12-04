module

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Tactic.Ring

/-!
# Independent positive-scale path comparisons

Four original affine swings meet all four axes. Their actual polynomial
multiples have the nonconstant factor eight plus the original parameter.
Independent original scanners use different rational cut partitions. Four
additional constant-axis paths test both actual endpoint cut conventions
while their scaled polynomial endpoints have different retained magnitudes.
-/

namespace TestPurelib.Geometry.Rational.TurningScales

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison Resolution)

/-- Retain the same actual parameter interval for both independently scanned original paths. -/
private def interval : Interval.Bounds := ⟨-1, 1, by decide⟩

/-- Retain the original nonconstant positive polynomial factor once. -/
private def factorPolynomial : DensePolynomial Rational := ⟨[1, 8]⟩

/-- Read that same supplied factor at the original parameter. -/
private def factor (time : Rational) : Rational := 8 + time

/-- The actual retained factor polynomial has its displayed original scalar reading. -/
private theorem factor_eval (time : Rational) : factorPolynomial.eval time = factor time := by
  change (0 * time + 1) * time + 8 = 8 + time
  ring1

/-- The actual factor is strictly positive at every original point of the whole retained interval. -/
private theorem factor_positive (time : Rational) (inside : interval.Contains time) : 0 < factor time := by
  have lower := Arithmetic.add_le_add_direct (Basic.le_refl (8 : Rational)) inside.1
  exact (by decide : (0 : Rational) < 8 + -1).trans_le lower

/-- Construct the distinct actual scaled polynomial owner from the same supplied factor and original coefficients. -/
private def scaledEdge (edge : PolynomialEdge) : PolynomialEdge :=
  ⟨factorPolynomial * edge.realPart, factorPolynomial * edge.imagPart, edge.start, edge.stop⟩

/-- The two original polynomial owners have the actual nonconstant positive pointwise pair relation. -/
private theorem scaled_readback (edge : PolynomialEdge) (time : Rational) :
    Path.value (scaledEdge edge) (1 : Rational) time = Pair.scale (factor time) (Path.value edge 1 time) := by
  apply Pair.ext
  · change (factorPolynomial * edge.realPart).eval time = factor time * edge.realPart.eval time
    rewrite [DensePolynomial.eval_mul, factor_eval]
    rfl
  · change (factorPolynomial * edge.imagPart).eval time = factor time * edge.imagPart.eval time
    rewrite [DensePolynomial.eval_mul, factor_eval]
    rfl

/-- Retain each original pair of finite scanner outcomes with its exact interval indices. -/
private abbrev ScanPair (edge : PolynomialEdge) (cut : Rational) (afterStart : -1 < cut) (beforeStop : cut < 1) :=
  Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨-1, cut, afterStart.le⟩) ×
    Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨cut, 1, beforeStop.le⟩)

/-- Compute both actual original scanner outcomes once, retaining possible unresolved results. -/
private def scans (edge : PolynomialEdge) (cut : Rational) (afterStart : -1 < cut) (beforeStop : cut < 1) :
    ScanPair edge cut afterStart beforeStop :=
  (Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨-1, cut, afterStart.le⟩,
    Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨cut, 1, beforeStop.le⟩)

/-- Adopt supplied successful original scanner caches and materialize their one original comparison. -/
private def certify (edge : PolynomialEdge) (source : interval.lower = edge.start) (target : interval.upper = edge.stop)
    (cut : Rational) (afterStart : -1 < cut) (beforeStop : cut < 1)
    (attempts : ScanPair edge cut afterStart beforeStop)
    (left : attempts.1.isSome = true) (right : attempts.2.isSome = true) : Comparison edge (1 : Rational) :=
  Comparison.ofResolution (interval := interval) (by decide) source target
    (.split cut afterStart beforeStop (.cell (attempts.1.get left)) (.cell (attempts.2.get right)))

/-- An original affine swing about a supplied coordinate-axis base retains both actual coefficient tables. -/
private def swing (real imaginary : Rational) : PolynomialEdge :=
  ⟨⟨[-imaginary, real]⟩, ⟨[real, imaginary]⟩, -1, 1⟩

/-- An original constant-axis path retains its original nonzero coordinate pair. -/
private def axis (real imaginary : Rational) : PolynomialEdge := ⟨⟨[real]⟩, ⟨[imaginary]⟩, -1, 1⟩

/-- Retain original swing 0, including its actual oriented parameter endpoints. -/
private def swing0 := swing 1 0

/-- Compute that original swing's distinct positive polynomial multiple once. -/
private def swing0Scaled := scaledEdge swing0

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def swing0Scans := scans swing0 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def swing0ScaledScans := scans swing0Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def swing0Comparison := certify swing0 rfl rfl 0 (by decide) (by decide)
  swing0Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def swing0ScaledComparison := certify swing0Scaled rfl rfl (1 / 3) (by decide) (by decide)
  swing0ScaledScans (by decide) (by decide)

/-- Retain original swing 1, including its actual oriented parameter endpoints. -/
private def swing1 := swing 0 1

/-- Compute that original swing's distinct positive polynomial multiple once. -/
private def swing1Scaled := scaledEdge swing1

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def swing1Scans := scans swing1 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def swing1ScaledScans := scans swing1Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def swing1Comparison := certify swing1 rfl rfl 0 (by decide) (by decide)
  swing1Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def swing1ScaledComparison := certify swing1Scaled rfl rfl (1 / 3) (by decide) (by decide)
  swing1ScaledScans (by decide) (by decide)

/-- Retain original swing 2, including its actual oriented parameter endpoints. -/
private def swing2 := swing (-1) 0

/-- Compute that original swing's distinct positive polynomial multiple once. -/
private def swing2Scaled := scaledEdge swing2

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def swing2Scans := scans swing2 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def swing2ScaledScans := scans swing2Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def swing2Comparison := certify swing2 rfl rfl 0 (by decide) (by decide)
  swing2Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def swing2ScaledComparison := certify swing2Scaled rfl rfl (1 / 3) (by decide) (by decide)
  swing2ScaledScans (by decide) (by decide)

/-- Retain original swing 3, including its actual oriented parameter endpoints. -/
private def swing3 := swing 0 (-1)

/-- Compute that original swing's distinct positive polynomial multiple once. -/
private def swing3Scaled := scaledEdge swing3

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def swing3Scans := scans swing3 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def swing3ScaledScans := scans swing3Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def swing3Comparison := certify swing3 rfl rfl 0 (by decide) (by decide)
  swing3Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def swing3ScaledComparison := certify swing3Scaled rfl rfl (1 / 3) (by decide) (by decide)
  swing3ScaledScans (by decide) (by decide)

/-- Retain original axis 0, including its actual oriented parameter endpoints. -/
private def axis0 := axis 1 0

/-- Compute that original axis's distinct positive polynomial multiple once. -/
private def axis0Scaled := scaledEdge axis0

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def axis0Scans := scans axis0 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def axis0ScaledScans := scans axis0Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def axis0Comparison := certify axis0 rfl rfl 0 (by decide) (by decide)
  axis0Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def axis0ScaledComparison := certify axis0Scaled rfl rfl (1 / 3) (by decide) (by decide)
  axis0ScaledScans (by decide) (by decide)

/-- Retain original axis 1, including its actual oriented parameter endpoints. -/
private def axis1 := axis 0 1

/-- Compute that original axis's distinct positive polynomial multiple once. -/
private def axis1Scaled := scaledEdge axis1

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def axis1Scans := scans axis1 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def axis1ScaledScans := scans axis1Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def axis1Comparison := certify axis1 rfl rfl 0 (by decide) (by decide)
  axis1Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def axis1ScaledComparison := certify axis1Scaled rfl rfl (1 / 3) (by decide) (by decide)
  axis1ScaledScans (by decide) (by decide)

/-- Retain original axis 2, including its actual oriented parameter endpoints. -/
private def axis2 := axis (-1) 0

/-- Compute that original axis's distinct positive polynomial multiple once. -/
private def axis2Scaled := scaledEdge axis2

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def axis2Scans := scans axis2 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def axis2ScaledScans := scans axis2Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def axis2Comparison := certify axis2 rfl rfl 0 (by decide) (by decide)
  axis2Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def axis2ScaledComparison := certify axis2Scaled rfl rfl (1 / 3) (by decide) (by decide)
  axis2ScaledScans (by decide) (by decide)

/-- Retain original axis 3, including its actual oriented parameter endpoints. -/
private def axis3 := axis 0 (-1)

/-- Compute that original axis's distinct positive polynomial multiple once. -/
private def axis3Scaled := scaledEdge axis3

/-- Retain both original source scans at their actual shared axis parameter zero. -/
private def axis3Scans := scans axis3 0 (by decide) (by decide)

/-- Retain the independent scaled scans at a different actual rational cut. -/
private def axis3ScaledScans := scans axis3Scaled (1 / 3) (by decide) (by decide)

/-- Adopt the complete original source scan caches without another scanner call. -/
private def axis3Comparison := certify axis3 rfl rfl 0 (by decide) (by decide)
  axis3Scans (by decide) (by decide)

/-- Adopt the separate original scaled scan caches without another scanner call. -/
private def axis3ScaledComparison := certify axis3Scaled rfl rfl (1 / 3) (by decide) (by decide)
  axis3ScaledScans (by decide) (by decide)

/-- The retained factor has genuinely different original endpoint values. -/
theorem nonconstant_factor : factor (-1) = 7 ∧ factor 1 = 9 := by decide

/-- Read the actual root cut of a supplied original scanner resolution. -/
private def rootCut {edge : PolynomialEdge} {bounds : Interval.Bounds} (resolution : Resolution edge bounds) :
    Option Rational :=
  match resolution with
  | .cell _ => none
  | .geometric _ _ => none
  | .split cut _ _ _ _ => some cut

/-- The two actual source and scaled scan trees retain different original rational partitions. -/
theorem distinct_partitions : rootCut swing0Comparison.resolution = some 0 ∧
    rootCut swing0ScaledComparison.resolution = some (1 / 3) := ⟨rfl, rfl⟩

/-- All four original axis swings have the same actual signed turn as their independently scanned scaled paths. -/
theorem swing_turns :
    swing0ScaledComparison.traversal.turn = swing0Comparison.traversal.turn ∧
    swing1ScaledComparison.traversal.turn = swing1Comparison.traversal.turn ∧
    swing2ScaledComparison.traversal.turn = swing2Comparison.traversal.turn ∧
    swing3ScaledComparison.traversal.turn = swing3Comparison.traversal.turn :=
  ⟨swing0Comparison.turn_eq_of_positive_scale swing0ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing1Comparison.turn_eq_of_positive_scale swing1ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing2Comparison.turn_eq_of_positive_scale swing2ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing3Comparison.turn_eq_of_positive_scale swing3ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time)⟩

/-- Both original raw readings agree on all four swings, retaining open endpoint phases and factor four. -/
theorem swing_raw :
    swing0Scaled.doubledWinding = swing0.doubledWinding ∧
    swing1Scaled.doubledWinding = swing1.doubledWinding ∧
    swing2Scaled.doubledWinding = swing2.doubledWinding ∧
    swing3Scaled.doubledWinding = swing3.doubledWinding :=
  ⟨swing0Comparison.raw_eq_of_positive_scale swing0ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing1Comparison.raw_eq_of_positive_scale swing1ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing2Comparison.raw_eq_of_positive_scale swing2ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    swing3Comparison.raw_eq_of_positive_scale swing3ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time)⟩

/-- The independent source scans count one positive-cut crossing and no crossings on the other three axes. -/
theorem original_crossings : swing0Comparison.traversal.crossings = 1 ∧ swing1Comparison.traversal.crossings = 0 ∧
    swing2Comparison.traversal.crossings = 0 ∧ swing3Comparison.traversal.crossings = 0 := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

/-- The separate scaled scan obtains its same nonzero positive-cut count through actual original-cover agreement. -/
theorem scaled_crossing : swing0ScaledComparison.traversal.crossings = 1 :=
  (swing0Comparison.crossings_eq_of_positive_scale swing0ScaledComparison rfl factor factor_positive
    (fun time _ => scaled_readback _ time)).trans original_crossings.1

/-- The actual original coordinate path and its scaled owner retain distinct original L1 normalization caches. -/
theorem normalization_caches : swing0Comparison.traversal.initial.length = 2 ∧
    swing0ScaledComparison.traversal.initial.length = 14 ∧ swing0ScaledComparison.traversal.terminal.length = 18 := by
  constructor
  · decide
  constructor <;> decide

/-- Both actual compared paths exclude zero over every original point of their retained interval. -/
theorem original_zero_exclusions (time : Rational) (inside : interval.Contains time) :
    (swing0.realPart.eval time ≠ 0 ∨ swing0.imagPart.eval time ≠ 0) ∧
      (swing0Scaled.realPart.eval time ≠ 0 ∨ swing0Scaled.imagPart.eval time ≠ 0) :=
  ⟨swing0Comparison.eval_ne_zero inside, swing0ScaledComparison.eval_ne_zero inside⟩

/-- All four actual axis-path endpoint pairs preserve their included-positive-cut phase. -/
theorem axis_endpoint_phases :
    Path.Winding.quarterPhase axis0 axis0.start = 0 ∧
      Path.Winding.quarterPhase axis0Scaled axis0Scaled.stop = 0 ∧
    Path.Winding.quarterPhase axis1 axis1.start = 1 ∧
      Path.Winding.quarterPhase axis1Scaled axis1Scaled.stop = 1 ∧
    Path.Winding.quarterPhase axis2 axis2.start = 2 ∧
      Path.Winding.quarterPhase axis2Scaled axis2Scaled.stop = 2 ∧
    Path.Winding.quarterPhase axis3 axis3.start = 3 ∧
      Path.Winding.quarterPhase axis3Scaled axis3Scaled.stop = 3 := by
  decide

/-- All four independently retained constant-axis and variable-magnitude paths have the same actual signed turns. -/
theorem axis_turns :
    axis0ScaledComparison.traversal.turn = axis0Comparison.traversal.turn ∧
    axis1ScaledComparison.traversal.turn = axis1Comparison.traversal.turn ∧
    axis2ScaledComparison.traversal.turn = axis2Comparison.traversal.turn ∧
    axis3ScaledComparison.traversal.turn = axis3Comparison.traversal.turn :=
  ⟨axis0Comparison.turn_eq_of_positive_scale axis0ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis1Comparison.turn_eq_of_positive_scale axis1ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis2Comparison.turn_eq_of_positive_scale axis2ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis3Comparison.turn_eq_of_positive_scale axis3ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time)⟩

/-- All original axis endpoint raw conventions are preserved for those same independently scanned scaled paths. -/
theorem axis_raw :
    axis0Scaled.doubledWinding = axis0.doubledWinding ∧
    axis1Scaled.doubledWinding = axis1.doubledWinding ∧
    axis2Scaled.doubledWinding = axis2.doubledWinding ∧
    axis3Scaled.doubledWinding = axis3.doubledWinding :=
  ⟨axis0Comparison.raw_eq_of_positive_scale axis0ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis1Comparison.raw_eq_of_positive_scale axis1ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis2Comparison.raw_eq_of_positive_scale axis2ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time),
    axis3Comparison.raw_eq_of_positive_scale axis3ScaledComparison rfl factor factor_positive
      (fun time _ => scaled_readback _ time)⟩

end TestPurelib.Geometry.Rational.TurningScales
