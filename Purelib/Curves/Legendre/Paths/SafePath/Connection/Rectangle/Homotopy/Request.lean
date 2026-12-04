module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Homotopy
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Comparison.Request
import Purelib.Data.Rat.AccuracyRequest.Scaling
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Selection
import Purelib.Data.Fin.Fold.Max
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Tactic.Ring

open Purelib.Data.Rat (AccuracyRequest)
/-! # Choose a shared refinement that pays a finite sequence of original rectangular replacements -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Connection.Rectangle
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin.Fold.Max (le_maxFin maxFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

namespace RectangularMove

variable {start finish : Canonical} {first last : SafePath start finish} {orientation : Orientation}

/-- Pay the given occurrence on its actual incoming vector at any refinement above its selected floor. -/
private theorem localDifference_lt_of_floor (move : RectangularMove first last orientation)
    (initial : Vec Canonical 2)
    {cached : BoundaryCoarse move.safe} {request : AccuracyRequest} {bound : Rational}
    (bounded : Norm.vector initial ≤ bound)
    (chosen : OrdinaryDepth cached (move.leading.connectionAmplification * bound) request)
    (refinement : Nat) (positive : 0 < refinement) (atFloor : chosen.refinement ≤ refinement) :
    Norm.vector (zipWith (· - ·)
      (move.localPreparation move.horizontalFirst refinement positive initial).value
      (move.localPreparation (!move.horizontalFirst) refinement positive initial).value) < request.tolerance := by
  let entered := (move.leading.prepareConnection refinement positive initial).value
  let allocation := allocateBoundaryFromCoarse cached move.zero move.one chosen.floor entered (boundaryShare request)
  let horizontal := move.localPreparation true refinement positive initial
  let vertical := move.localPreparation false refinement positive initial
  let matched := allocation.prepareBoth
  have arrived := (move.arrival_norm_le refinement positive initial).trans
    (mul_le_mul_of_nonneg_left_direct bounded move.leading.connectionAmplification_nonnegative)
  have paid := ordinaryAtFloor_lt chosen arrived allocation
    (allocateBoundaryFromCoarse_coarse _ _ _ _ _ _) (Nat.le_refl _) horizontal vertical atFloor atFloor
    matched.1 matched.2.val
  cases order : move.horizontalFirst
  · exact (Norm.vector_sub_swap vertical.value horizontal.value).trans_lt paid
  · exact paid

end RectangularMove

namespace RectangularHomotopy

variable {count : Nat} {start finish : Canonical} {first last : SafePath start finish}
  {orientations : Fin count → Orientation}

/-- Select a positive common refinement floor from a bound on the entering quadrance.

The selector uses the actual prefix growth, the ordered suffix budget and
the four original ordinary axis counts of each rectangle. The maximum of
the finitely many dyadic depth floors pays every original move on the
vector arriving there. No Euler step is needed to select the floor.
-/
def selectRefinementOfBound (homotopy : RectangularHomotopy count first last orientations)
    (bound : Rational) (nonnegative : 0 ≤ bound) (request : AccuracyRequest) :
    {floor : Nat // 0 < floor ∧ ∀ (initial : Vec Canonical 2), Norm.vector initial ≤ bound →
      ∀ refinement (positive : 0 < refinement), floor ≤ refinement →
        Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
          (last.prepareConnection refinement positive initial).value) < request.tolerance} :=
  let localRequest := homotopy.localRequest request
  let cached (index : Fin count) := BoundaryCoarse.select (homotopy.move index).safe
  let localBound (index : Fin count) := (homotopy.move index).leading.connectionAmplification * bound
  let choose (index : Fin count) := selectOrdinaryDepth (cached index) (localBound index)
    (mul_nonneg_direct (homotopy.move index).leading.connectionAmplification_nonnegative nonnegative) localRequest
  let floors (index : Fin count) := (choose index).floor
  let depth := maxFin count floors
  ⟨2 ^ depth, Nat.pow_pos (by decide +kernel), fun initial bounded refinement positive later =>
    homotopy.difference_lt_of_local request refinement positive initial (fun index => by
      have indexFloor : (choose index).floor ≤ depth := le_maxFin floors index
      have atFloor : (choose index).refinement ≤ refinement :=
        (Nat.pow_le_pow_right (by decide +kernel : 1 ≤ (2 : Nat)) indexFloor).trans later
      exact ((homotopy.move index).localDifference_lt_of_floor initial bounded (choose index)
        refinement positive atFloor).le)⟩

/-- Select a positive refinement floor from the exact quadrance of the common initial vector. -/
def selectRefinement (homotopy : RectangularHomotopy count first last orientations) (initial : Vec Canonical 2)
    (request : AccuracyRequest) :
    {floor : Nat // 0 < floor ∧ ∀ refinement (positive : 0 < refinement), floor ≤ refinement →
      Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
        (last.prepareConnection refinement positive initial).value) < request.tolerance} :=
  let chosen := homotopy.selectRefinementOfBound (Norm.vector initial) (Norm.vector_nonnegative initial) request
  ⟨chosen.val, chosen.property.1, chosen.property.2 initial (Order.Basic.le_refl _)⟩

/-- Select a floor for any two independent refinements of the two original whole paths.

First compare the two paths at the first actual refinement, then compare
the last path at the two actual refinements. The two scalar selections use
one quarter of the whole request each before either whole path is executed.
-/
def selectIndependentRefinement (homotopy : RectangularHomotopy count first last orientations)
    (initial : Vec Canonical 2) (request : AccuracyRequest) :
    {floor : Nat // 0 < floor ∧ ∀ firstRefinement lastRefinement
      (firstPositive : 0 < firstRefinement) (lastPositive : 0 < lastRefinement),
      floor ≤ firstRefinement → floor ≤ lastRefinement →
      Norm.vector (zipWith (· - ·) (first.prepareConnection firstRefinement firstPositive initial).value
        (last.prepareConnection lastRefinement lastPositive initial).value) < request.tolerance} := by
  let share := request.quarter
  let common := homotopy.selectRefinement initial share
  let stable := last.selectRefinement (Norm.vector initial) (Norm.vector_nonnegative initial) share
  let firstFloor := Data.Nat.Order.le_max_left common.val stable.refinement
  let lastFloor := Data.Nat.Order.le_max_right common.val stable.refinement
  refine ⟨Nat.max common.val stable.refinement, Nat.lt_of_lt_of_le common.property.1 firstFloor, ?_⟩
  intro firstRefinement lastRefinement firstPositive lastPositive firstLater lastLater
  let firstValue := (first.prepareConnection firstRefinement firstPositive initial).value
  let commonValue := (last.prepareConnection firstRefinement firstPositive initial).value
  let lastValue := (last.prepareConnection lastRefinement lastPositive initial).value
  let pathChange := zipWith (· - ·) firstValue commonValue
  let gridChange := zipWith (· - ·) commonValue lastValue
  have split : Norm.vector (zipWith (· - ·) firstValue lastValue) =
      Norm.vector (zipWith (· + ·) pathChange gridChange) := by
    apply Norm.vector_congr
    intro row
    simp only [pathChange, gridChange, zipWith_apply]
    ring1
  have pathPaid : Norm.vector pathChange < share.tolerance :=
    common.property.2 firstRefinement firstPositive (firstFloor.trans firstLater)
  have gridPaid : Norm.vector gridChange < share.tolerance :=
    stable.prepareConnection_difference_lt initial (Order.Basic.le_refl _) firstRefinement lastRefinement
      (lastFloor.trans firstLater) (lastFloor.trans lastLater)
  have combined := Norm.vector_add_le_parameter 1 (by decide +kernel) pathChange gridChange
  rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at combined
  have positive : (0 : Rational) < 2 := by decide +kernel
  calc
    _ ≤ 2 * Norm.vector pathChange + 2 * Norm.vector gridChange := split.trans_le combined
    _ < 2 * share.tolerance + 2 * share.tolerance :=
      add_lt_add_direct (mul_lt_mul_of_pos_left_direct positive pathPaid)
        (mul_lt_mul_of_pos_left_direct positive gridPaid)
    _ = share.tolerance * 4 := by ring1
    _ = request.tolerance := by
      change request.quarter.tolerance * 4 = _
      rw [request.quarter_tolerance]
      exact Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

end RectangularHomotopy

end Purelib.Curves.Legendre.Paths.SafePath

end
