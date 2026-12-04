module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Tactic.QuotientFreeOmega

/-!
# Independent turning of retained sector boundaries

The original four arc preparations supply their same cleared polynomial
edges to the scanner. Composition reads the supplied reductions and retains
the original raw factor four, axis endpoints and reversed comparison caches.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

namespace Comparisons

/-- Independently scan the supplied original preparation at its equal canonical circle index. -/
@[expose] def ofCircle {curve : RationalCurve} (index : Quadrant)
    (same : curve = Circle.circle (base index)) (prepared : Turning.Prepared curve 0 1) :
    Turn.Path.Winding.Comparison prepared.edge 1 := by
  cases same
  exact Circle.comparison (base index) (base_nonzero index) prepared (by decide)

/-- Scan the four original stored edges once, using their actual unit-circle clearance. -/
@[expose] def ofPreparations {boundaries : Boundaries} (preparations : Preparations boundaries) :
    Comparisons preparations :=
  DependentVector.ofFn (fun index => ofCircle index (boundaries.arc_curve index) (preparations.get index))

end Comparisons

namespace Reductions

variable {boundaries : Boundaries} {preparations : Preparations boundaries}

/-- Compose the four supplied original reductions in their retained cyclic order. -/
@[expose] def wholeTurn (reductions : Reductions preparations) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose
    (Turn.Lifted.compose (reductions.get 0).turn (reductions.get 1).turn)
    (Turn.Lifted.compose (reductions.get 2).turn (reductions.get 3).turn)

/-- Read the four actual original polynomial raw programs without changing their normalization. -/
@[expose] def raw (_reductions : Reductions preparations) : Int :=
  ((preparations.get 0).edge.doubledWinding + (preparations.get 1).edge.doubledWinding) +
    ((preparations.get 2).edge.doubledWinding + (preparations.get 3).edge.doubledWinding)

/-- Read the signed cut crossings from the same four supplied comparison caches. -/
@[expose] def crossings (reductions : Reductions preparations) : Int :=
  ((reductions.get 0).1.traversal.crossings + (reductions.get 1).1.traversal.crossings) +
    ((reductions.get 2).1.traversal.crossings + (reductions.get 3).1.traversal.crossings)

/-- Actual canonical circle equations transfer the original loop laws to the supplied nominal curves. -/
private theorem four_laws (firstCurve secondCurve thirdCurve fourthCurve : RationalCurve)
    (firstEq : firstCurve = Circle.circle 1)
    (secondEq : secondCurve = Circle.circle Constants.imaginaryUnit)
    (thirdEq : thirdCurve = Circle.circle (-1))
    (fourthEq : fourthCurve = Circle.circle (-Constants.imaginaryUnit))
    {firstPrepared : Turning.Prepared firstCurve 0 1} {secondPrepared : Turning.Prepared secondCurve 0 1}
    {thirdPrepared : Turning.Prepared thirdCurve 0 1} {fourthPrepared : Turning.Prepared fourthCurve 0 1}
    (first : Turning.Reduction firstPrepared Circle.kernel 1)
    (second : Turning.Reduction secondPrepared Circle.kernel 1)
    (third : Turning.Reduction thirdPrepared Circle.kernel 1)
    (fourth : Turning.Reduction fourthPrepared Circle.kernel 1) :
    Turn.Lifted.compose (Turn.Lifted.compose first.turn second.turn) (Turn.Lifted.compose third.turn fourth.turn) =
        Turn.Lifted.fullTurn first.1.traversal.positive ∧
      (firstPrepared.edge.doubledWinding + secondPrepared.edge.doubledWinding) +
        (thirdPrepared.edge.doubledWinding + fourthPrepared.edge.doubledWinding) = 4 ∧
      (first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings) = 1 := by
  cases firstEq
  cases secondEq
  cases thirdEq
  cases fourthEq
  refine ⟨Circle.unitTurn_eq_fullTurn first second third fourth,
    Circle.unitRaw_eq firstPrepared secondPrepared thirdPrepared fourthPrepared, ?_⟩
  have reading := congrArg Turn.Lifted.winding (Circle.unitTurn_readback first second third fourth)
  have computed := Circle.unitTurn_winding first second third fourth
  change (Circle.unitTurn first second third fourth).winding =
    (first.1.traversal.crossings + second.1.traversal.crossings) +
      (third.1.traversal.crossings + fourth.1.traversal.crossings) at reading
  exact reading.symm.trans computed

/-- The retained original bank has its independently computed full turn, raw reading and crossing count. -/
private theorem laws (reductions : Reductions preparations) :
    reductions.wholeTurn = Turn.Lifted.fullTurn (reductions.get 0).1.traversal.positive ∧
      reductions.raw = 4 ∧ reductions.crossings = 1 :=
  four_laws _ _ _ _
    ((boundaries.arc_curve 0).trans (congrArg Circle.circle (by decide)))
    ((boundaries.arc_curve 1).trans (congrArg Circle.circle (by decide)))
    ((boundaries.arc_curve 2).trans (congrArg Circle.circle (by decide)))
    ((boundaries.arc_curve 3).trans (congrArg Circle.circle (by decide)))
    (reductions.get 0) (reductions.get 1) (reductions.get 2) (reductions.get 3)

/-- The actual original closed arc word has precisely one positive lifted full turn. -/
theorem wholeTurn_eq (reductions : Reductions preparations) :
    reductions.wholeTurn = Turn.Lifted.fullTurn (reductions.get 0).1.traversal.positive :=
  (laws reductions).1

/-- The original raw scanner sum remains four. -/
theorem raw_eq (reductions : Reductions preparations) : reductions.raw = 4 := (laws reductions).2.1

/-- The original half-open cut crossing caches sum to one. -/
theorem crossings_eq (reductions : Reductions preparations) : reductions.crossings = 1 := (laws reductions).2.2

/-- The winding of the actual composed lift is one. -/
theorem winding_eq (reductions : Reductions preparations) : reductions.wholeTurn.winding = 1 := by
  rewrite [reductions.wholeTurn_eq]
  rfl

/-- The original raw normalization agrees with four times the actual retained lifted winding. -/
theorem raw_eq_four_mul (reductions : Reductions preparations) :
    reductions.raw = 4 * reductions.wholeTurn.winding := by
  rewrite [reductions.raw_eq, reductions.winding_eq]
  decide

/-- The independently scanned signed cut count equals the winding of the actual composed lift. -/
theorem crossings_eq_winding (reductions : Reductions preparations) :
    reductions.crossings = reductions.wholeTurn.winding :=
  reductions.crossings_eq.trans reductions.winding_eq.symm

/-- Reverse the same four original comparison caches in descending cyclic order without rescanning. -/
@[expose] def reversedTurn (reductions : Reductions preparations) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison (reductions.get 3).1).turn
      (Turn.Path.Winding.Reversal.ofComparison (reductions.get 2).1).turn)
    (Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison (reductions.get 1).1).turn
      (Turn.Path.Winding.Reversal.ofComparison (reductions.get 0).1).turn)

/-- Reversing the original comparison word inverts its same actual lifted displacement. -/
theorem reversedTurn_eq_inverse (reductions : Reductions preparations) :
    reductions.reversedTurn = reductions.wholeTurn.inverse := by
  unfold reversedTurn wholeTurn
  rewrite [Turn.Lifted.inverse_compose_eq, Turn.Lifted.inverse_compose_eq, Turn.Lifted.inverse_compose_eq]
  exact (Turn.Lifted.compose_comm _ _).trans
    (congrArg₂ Turn.Lifted.compose (Turn.Lifted.compose_comm _ _) (Turn.Lifted.compose_comm _ _))

/-- Construct the signed return correction from a supplied cached lift of this same original word. -/
@[expose] def returnCorrection (reductions : Reductions preparations) (turn : Turn.Lifted (1 : Rational))
    (same : turn = reductions.wholeTurn) :
    Turn.Lifted.Correction turn (Turn.Lifted.zero (reductions.get 0).1.traversal.positive) := by
  have directions := congrArg (fun retained : Turn.Lifted (1 : Rational) => retained.direction)
    (same.trans reductions.wholeTurn_eq)
  exact Turn.Lifted.Correction.ofDirections _ _ directions

/-- The actual return correction is minus one, derived from the independently scanned original winding. -/
theorem returnCorrection_value (reductions : Reductions preparations) (turn : Turn.Lifted (1 : Rational))
    (same : turn = reductions.wholeTurn) : (reductions.returnCorrection turn same).value = -1 := by
  have reading := (reductions.returnCorrection turn same).value_eq
  have winding := (congrArg Turn.Lifted.winding same).trans reductions.winding_eq
  change _ = 0 - turn.winding at reading
  omega0

end Reductions

namespace Original

/-- The original four quadrant boundary curves and their radial occurrences. -/
@[expose] def boundaries : Boundaries := Boundaries.ofQuadrants

/-- The original arc differential caches, constructed from the retained boundary bank. -/
@[expose] def differentials : Differentials boundaries := Differentials.ofCurves boundaries

/-- The original cleared paths, constructed from the same retained differential caches. -/
@[expose] def preparations : Preparations boundaries := Preparations.ofDifferentials differentials

/-- The four independent scans of the same retained original cleared paths. -/
@[expose] def comparisons : Comparisons preparations := Comparisons.ofPreparations preparations

/-- The original scans and their actual circle-kernel pullbacks, retained together. -/
@[expose] def reductions : Reductions preparations := Reductions.ofComparisons comparisons

/-- Each original differential is constructed from its same original arc. -/
theorem differential_eq (index : Quadrant) :
    differentials.get index = Differential.ofCurve (boundaries.curve index 1) :=
  Differentials.ofCurves_get boundaries index

/-- Each original preparation retains its same original differential cache. -/
theorem preparation_differential (index : Quadrant) :
    (preparations.get index).differential = differentials.get index :=
  Preparations.ofDifferentials_differential differentials index

/-- Each original comparison is the independent scan of its retained preparation. -/
theorem comparison_eq (index : Quadrant) :
    comparisons.get index = Comparisons.ofCircle index (boundaries.arc_curve index) (preparations.get index) := by
  dsimp only [comparisons, Comparisons.ofPreparations]
  exact DependentVector.ofFn_get _ index

/-- Each original reduction retains its same independent comparison and scan caches. -/
theorem reduction_comparison (index : Quadrant) :
    (reductions.get index).1 = comparisons.get index :=
  Reductions.ofComparisons_comparison comparisons index

/-- The actual four original reductions compose to one positive full turn. -/
theorem full_turn :
    Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3] =
        Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 1 :=
  reductions.full_turn

end Original

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
