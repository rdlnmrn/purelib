module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Reverse.Ordinary
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat (AccuracyRequest)
open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Strict accuracy for two independent ordinary refinements of an original round trip -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Algebra
open Purelib.Approximation.Rational
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian

/-- Collect the original paired return and grid-change charges at unit refinement. -/
def ordinaryReturnScale {start finish : Canonical} (path : SafePath start finish) (bound : Rational) : Rational :=
  2 * (path.connectionReturnScale bound + 4 * path.reverse.connectionRefinementScale
    (path.connectionAmplification * bound) (path.connectionRefinementScale bound 0))

/-- The ordinary return scale is nonnegative for a nonnegative initial quadrance ceiling. -/
private theorem ordinaryReturnScale_nonnegative {start finish : Canonical} (path : SafePath start finish)
    {bound : Rational} (nonnegative : 0 ≤ bound) : 0 ≤ path.ordinaryReturnScale bound := by
  have added := add_le_add_direct (path.connectionReturnScale_nonnegative nonnegative)
    (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) (path.reverse.connectionRefinementScale_nonnegative
      (mul_nonneg_direct path.connectionAmplification_nonnegative nonnegative)
      (path.connectionRefinementScale_nonnegative nonnegative (Order.Basic.le_refl _))))
  rw [show (0 : Rational) + 0 = 0 by decide +kernel] at added
  exact mul_nonneg_direct (by decide +kernel) added

/-- The retained quarter-radius selection for the ordinary return scale. -/
abbrev ReturnSelection {start finish : Canonical} (path : SafePath start finish) (bound : Rational)
    (request : AccuracyRequest) :=
  Geometric.Search.Selection (path.ordinaryReturnScale bound) 0 request.tolerance

/-- Choose a positive refinement floor for two independent ordinary executions of the original round trip.

The existing whole-path scale uses only the coarse axis selections and
the supplied initial squared-norm ceiling. The forward and backward
ordinary programmes can independently exceed the selected floor.
-/
def selectReturnRefinement {start finish : Canonical} (path : SafePath start finish) (bound : Rational)
    (nonnegative : 0 ≤ bound) (request : AccuracyRequest) : ReturnSelection path bound request :=
  Geometric.Search.Selection.build (path.ordinaryReturnScale bound)
    (path.ordinaryReturnScale_nonnegative nonnegative) 0 request.tolerance request.positive

namespace ReturnSelection

variable {start finish : Canonical} {path : SafePath start finish} {bound : Rational} {request : AccuracyRequest}

/-- The selected dyadic floor is the power of four at the retained search stage. -/
@[expose] def refinement (chosen : ReturnSelection path bound request) : Nat :=
  4 ^ chosen.stage

/-- The selected floor is positive, including an empty path. -/
theorem refinement_positive (chosen : ReturnSelection path bound request) : 0 < chosen.refinement :=
  Nat.pow_pos (by decide +kernel)

/-- The original ordinary return scale at the selected floor strictly pays the request. -/
private theorem scale_lt (chosen : ReturnSelection path bound request) :
    path.ordinaryReturnScale bound / (chosen.refinement : Rational) < request.tolerance := by
  have cast : (chosen.refinement : Rational) = (4 : Rational) ^ chosen.stage := NatCast.pow 4 chosen.stage
  rw [cast, ← quarterRadius, ← chosen.allowance_eq]
  exact chosen.accurate

/-- The two retained ordinary round-trip executions strictly pay the selected request.

The backward execution starts at the actual forward endpoint. Both
refinement arguments may independently exceed the selected floor.
-/
theorem ordinary_return_lt (chosen : ReturnSelection path bound request)
    {forwardRefinement backwardRefinement : Nat} {forwardPositive : 0 < forwardRefinement}
    {backwardPositive : 0 < backwardRefinement} {initial : Vec Canonical 2}
    (forward : path.ConnectionPreparation forwardRefinement forwardPositive initial)
    (backward : path.reverse.ConnectionPreparation backwardRefinement backwardPositive forward.value)
    (bounded : Norm.vector initial ≤ bound) (forwardFloor : chosen.refinement ≤ forwardRefinement)
    (backwardFloor : chosen.refinement ≤ backwardRefinement) :
    Norm.vector (zipWith (· - ·) initial backward.value) < request.tolerance := by
  let floor := min forwardRefinement backwardRefinement
  let scale := path.connectionRefinementScale bound 0
  let reverseScale := path.reverse.connectionRefinementScale (path.connectionAmplification * bound) scale
  have nonnegative := path.ordinaryReturnScale_nonnegative ((Norm.vector_nonnegative initial).trans bounded)
  have selectedPositive := Cast.Order.natCast_pos_direct chosen.refinement_positive
  have floorBound := Nat.le_min.mpr ⟨forwardFloor, backwardFloor⟩
  calc
    _ ≤ 2 * (path.connectionReturnScale bound / (floor : Rational) + 4 * reverseScale / (floor : Rational)) :=
      ordinary_return_le forward backward bound bounded
    _ = path.ordinaryReturnScale bound / (floor : Rational) := by
      unfold ordinaryReturnScale
      change 2 * (path.connectionReturnScale bound / (floor : Rational) + 4 * reverseScale / (floor : Rational)) =
        2 * (path.connectionReturnScale bound + 4 * reverseScale) / (floor : Rational)
      simp only [Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ path.ordinaryReturnScale bound / (chosen.refinement : Rational) :=
      Order.Field.div_le_div_of_nonneg_left_direct nonnegative selectedPositive
        (Cast.Order.natCast_le_direct floorBound)
    _ < request.tolerance := chosen.scale_lt

/-- The same strict request pays the literal two ordinary whole-path factories. -/
theorem prepareConnection_return_lt (chosen : ReturnSelection path bound request)
    (initial : Vec Canonical 2) (bounded : Norm.vector initial ≤ bound)
    (forwardRefinement backwardRefinement : Nat) (forwardFloor : chosen.refinement ≤ forwardRefinement)
    (backwardFloor : chosen.refinement ≤ backwardRefinement) :
    let forward := path.prepareConnection forwardRefinement
      (Nat.lt_of_lt_of_le chosen.refinement_positive forwardFloor) initial
    let backward := path.reverse.prepareConnection backwardRefinement
      (Nat.lt_of_lt_of_le chosen.refinement_positive backwardFloor) forward.value
    Norm.vector (zipWith (· - ·) initial backward.value) < request.tolerance :=
  chosen.ordinary_return_lt _ _ bounded forwardFloor backwardFloor

end ReturnSelection

end Purelib.Curves.Legendre.Paths.SafePath

end
