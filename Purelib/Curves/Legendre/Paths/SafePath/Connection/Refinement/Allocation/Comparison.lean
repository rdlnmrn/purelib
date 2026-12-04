module

public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Allocation
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Midpoint
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement.Floor
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Reverse
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Selection
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat (AccuracyRequest)
/-! # Comparison with the original path's locally matched midpoint grids -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Approximation.Rational.Geometric
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open ConnectionPreparation (refinementCharge)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

variable {start finish : Canonical} {path : SafePath start finish}

/-- The same original initial vector contributes zero to either refinement budget. -/
private theorem zero_initial_charge (initial : Vec Canonical 2) (denominator : Rational) :
    Norm.vector (zipWith (· - ·) initial initial) ≤ 4 * 0 / denominator := by
  have zero : Norm.vector (zipWith (· - ·) initial initial) = 0 := by
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg Norm.Basic.normSq ((zipWith_apply _ _ _ row).trans (Basic.sub_self _))).trans
        Norm.Basic.normSq_zero)).trans sumFin_zero
  exact (zero.trans (by simp only [Field.div_eq_mul_inv_direct]; ring1)).le

namespace ConnectionSubdivision

/-- A shared grid floor pays one original axis while retaining both incoming vectors and both caches. -/
private abbrev GridAllowance (floor : Nat) (denominator : Rational) : Prop :=
  ∀ {start finish : Canonical} {axis : AxisSegment start finish} {safe : axis.Safe}
    {firstRefinement lastRefinement : Nat} {initial otherInitial : Vec Canonical 2}
    (first : safe.ConnectionPreparation firstRefinement initial)
    (last : safe.ConnectionPreparation lastRefinement otherInitial),
    0 < floor → floor ≤ firstRefinement → floor ≤ lastRefinement →
    ∀ bound charge, Norm.vector initial ≤ bound →
      Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / denominator →
      Norm.vector (zipWith (· - ·) first.value last.value) ≤
        4 * refinementCharge first.coarse first.amplification safe.connectionRefinementDefectFactor
          (first.amplification * bound) charge / denominator

/-- The original inverse-refinement estimate pays the same ordered accumulation. -/
private theorem linearGridAllowance (floor : Nat) : GridAllowance floor (floor : Rational) := by
  intro start finish axis safe firstRefinement lastRefinement initial otherInitial first last positive earlier later
    bound charge bounded paid
  exact first.value_difference_le_atFloor last positive earlier later bound charge bounded paid

/-- The ordinary cache and the locally subdivided cache obey the same path-scale estimate.

Every original parent grid attains the supplied positive lower floor. The
two original initial vectors may differ by the paid input charge. At each
actual junction the ordinary growth factor pays that difference, and one
product-grid comparison pays the two original positive refinements.
-/
private theorem ordinary_value_le_withGridAllowance {refinement floor : Nat}
    {denominator : Rational} {positive : 0 < refinement}
    {initial otherInitial : Vec Canonical 2}
    (ordinary : path.ConnectionPreparation refinement positive initial)
    (allocated : path.ConnectionSubdivision otherInitial)
    (pay : GridAllowance floor denominator)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ refinement)
    (allocatedFloor : allocated.RefinesAtLeast floor)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (paid : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / denominator) :
    Norm.vector (zipWith (· - ·) ordinary.value allocated.values.1) ≤
      4 * ordinary.refinementScale bound charge / denominator := by
  induction path generalizing initial otherInitial bound charge with
  | nil _ =>
    rw [ConnectionPreparation.nil_value ordinary, nil_value allocated, ConnectionPreparation.refinementScale_nil]
    exact paid
  | cons segment safe remaining prior =>
    let head := ordinary.head
    let whole := allocated.1.whole
    let nextBound := head.amplification * bound
    let factor := safe.connectionRefinementDefectFactor * nextBound
    let localScale := Euler.endpointScale head.coarse factor
    let nextCharge := 2 * (head.amplification * charge + localScale)
    have floorOrder : floor ≤ allocated.1.wholeRefinement ∧
        RefinesAtLeast floor (path := remaining) allocated.2 := allocatedFloor
    have atJunction := pay head whole floorPositive ordinaryFloor
      floorOrder.1 bound charge bounded paid
    have reached := head.prefix_norm_le positive head.count (Nat.le_refl _)
    rw [← head.value_eq] at reached
    have nextBounded := reached.trans (mul_le_mul_of_nonneg_left_direct bounded head.amplification_nonnegative)
    rw [ConnectionPreparation.cons_value ordinary, cons_value allocated, ConnectionPreparation.refinementScale_cons]
    exact prior ordinary.tail allocated.2 floorOrder.2 nextBound nextCharge nextBounded atJunction

/-- The original parent comparison pays its original inverse-refinement allowance at every axis. -/
theorem ordinary_value_le_of_initialBound {refinement floor : Nat} {positive : 0 < refinement}
    {initial otherInitial : Vec Canonical 2}
    (ordinary : path.ConnectionPreparation refinement positive initial)
    (allocated : path.ConnectionSubdivision otherInitial)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ refinement)
    (allocatedFloor : allocated.RefinesAtLeast floor)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (paid : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / (floor : Rational)) :
    Norm.vector (zipWith (· - ·) ordinary.value allocated.values.1) ≤
      4 * ordinary.refinementScale bound charge / (floor : Rational) :=
  ordinary_value_le_withGridAllowance ordinary allocated (linearGridAllowance floor)
    floorPositive ordinaryFloor allocatedFloor bound charge bounded paid

/-- Compare the actual final midpoint execution with an ordinary execution from the same original input.

The given ordinary preparation supplies its own full grid and path scale.
The midpoint factory selects each positive parent and child count from the
actual coarse selectors. The minimum of the requested multiplier and the
ordinary refinement pays a uniform floor on both whole executions.
-/
theorem prepareConnectionSubdivision_ordinary_value_le {refinement : Nat} {positive : 0 < refinement}
    {initial : Vec Canonical 2} (ordinary : path.ConnectionPreparation refinement positive initial)
    (multiplier : Nat) (multiplierPositive : 0 < multiplier) :
    let allocated := path.prepareConnectionSubdivision multiplier multiplierPositive initial
    Norm.vector (zipWith (· - ·) ordinary.value allocated.values.2) ≤
      4 * ordinary.refinementScale (Norm.vector initial) 0 / ((min refinement multiplier : Nat) : Rational) := by
  let allocated := path.prepareConnectionSubdivision multiplier multiplierPositive initial
  let floor := min refinement multiplier
  have floorPositive : 0 < floor := Nat.lt_min.mpr ⟨positive, multiplierPositive⟩
  have atLeast : allocated.RefinesAtLeast floor :=
    (prepareConnectionSubdivision_refinesAtLeast multiplier multiplierPositive).lower (Nat.min_le_right _ _)
  change Norm.vector (zipWith (· - ·) ordinary.value allocated.values.2) ≤ _
  rw [← allocated.values_agree]
  exact ordinary_value_le_of_initialBound ordinary allocated floorPositive (Nat.min_le_left _ _)
    atLeast (Norm.vector initial) 0 (Order.Basic.le_refl _) (zero_initial_charge initial floor)

/-- The ordinary midpoint cache compares with the actual child grids of the locally matched execution.

The ordinary path has the exact two midpoint restrictions of every original
axis. Compare its first and second children at their own cumulative input
values, including the paid incoming charge. The tail starts at the original
allocated parent endpoint, which equals the retained second child endpoint.
-/
private theorem midpoint_value_le_withGridAllowance {refinement floor : Nat}
    {denominator : Rational} {positive : 0 < refinement}
    {initial otherInitial : Vec Canonical 2}
    (ordinary : path.subdivideMidpoints.ConnectionPreparation refinement positive initial)
    (allocated : path.ConnectionSubdivision otherInitial)
    (pay : GridAllowance floor denominator)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ refinement)
    (allocatedFloor : allocated.ChildrenRefineAtLeast floor)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (paid : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / denominator) :
    Norm.vector (zipWith (· - ·) ordinary.value allocated.values.1) ≤
      4 * ordinary.refinementScale bound charge / denominator := by
  induction path generalizing initial otherInitial bound charge with
  | nil point =>
    let original : (SafePath.nil point).ConnectionPreparation refinement positive initial := ordinary
    have values := congrArg₂ (fun first last => Norm.vector (zipWith (· - ·) first last))
      (ConnectionPreparation.nil_value original) (nil_value allocated)
    have scale := congrArg (fun charge : Rational => 4 * charge / denominator)
      (ConnectionPreparation.refinementScale_nil original bound charge).symm
    exact values.trans_le (paid.trans_eq scale)
  | cons segment safe remaining prior =>
    let first := ordinary.head
    let second := ordinary.tail.head
    let firstBound := first.amplification * bound
    let secondBound := second.amplification * firstBound
    let firstCharge := refinementCharge first.coarse first.amplification
      safe.firstHalf.connectionRefinementDefectFactor firstBound charge
    let secondCharge := refinementCharge second.coarse second.amplification
      safe.secondHalf.connectionRefinementDefectFactor secondBound firstCharge
    have grids : floor ≤ allocated.1.firstRefinement ∧ floor ≤ allocated.1.secondRefinement ∧
        ChildrenRefineAtLeast floor (path := remaining) allocated.2 := allocatedFloor
    have firstPaid := pay first allocated.1.first floorPositive ordinaryFloor
      grids.1 bound charge bounded paid
    have firstNorm := first.prefix_norm_le positive first.count (Nat.le_refl _)
    rw [← first.value_eq] at firstNorm
    have firstBounded := firstNorm.trans (mul_le_mul_of_nonneg_left_direct bounded first.amplification_nonnegative)
    have secondPaid := pay second allocated.1.second floorPositive ordinaryFloor
      grids.2.1 firstBound firstCharge firstBounded firstPaid
    have secondNorm := second.prefix_norm_le positive second.count (Nat.le_refl _)
    rw [← second.value_eq] at secondNorm
    have secondBounded := secondNorm.trans
      (mul_le_mul_of_nonneg_left_direct firstBounded second.amplification_nonnegative)
    have seam := (congrArg (fun value => Norm.vector (zipWith (· - ·) second.value value))
      allocated.1.value_eq).trans_le secondPaid
    have tail := prior ordinary.tail.tail allocated.2 grids.2.2 secondBound secondCharge secondBounded seam
    have values := (ConnectionPreparation.cons_value ordinary).trans
      (ConnectionPreparation.cons_value ordinary.tail)
    have scales := (ConnectionPreparation.refinementScale_cons ordinary bound charge).trans
      (ConnectionPreparation.refinementScale_cons ordinary.tail firstBound firstCharge)
    exact (congrArg₂ (fun first last => Norm.vector (zipWith (· - ·) first last)) values
      (cons_value allocated)).trans_le
      (tail.trans_eq (congrArg (fun scale : Rational => 4 * scale / denominator) scales.symm))

/-- The original midpoint comparison pays its inverse-refinement allowance at both children. -/
theorem midpoint_value_le_of_initialBound {refinement floor : Nat} {positive : 0 < refinement}
    {initial otherInitial : Vec Canonical 2}
    (ordinary : path.subdivideMidpoints.ConnectionPreparation refinement positive initial)
    (allocated : path.ConnectionSubdivision otherInitial)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ refinement)
    (allocatedFloor : allocated.ChildrenRefineAtLeast floor)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (paid : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / (floor : Rational)) :
    Norm.vector (zipWith (· - ·) ordinary.value allocated.values.1) ≤
      4 * ordinary.refinementScale bound charge / (floor : Rational) :=
  midpoint_value_le_withGridAllowance ordinary allocated (linearGridAllowance floor)
    floorPositive ordinaryFloor allocatedFloor bound charge bounded paid

end ConnectionSubdivision

/-- Select a floor that pays the original path and its midpoint subdivision on independent ordinary grids.

The original path and its literal midpoint restrictions each use their
pre-execution refinement scale. Their sum keeps the inverse cube of
sixteen and is divided by the square of the chosen floor. The common
intermediate preparation uses the existing midpoint allocation. Its original and child endpoints agree
on its matched grids. The two ordinary executions may independently use
any later refinements on their respective original path owners.
-/
def selectMidpointRefinement (path : SafePath start finish) (initial : Vec Canonical 2)
    (request : AccuracyRequest) :
    {floor : Nat // 0 < floor ∧ ∀ wholeRefinement midpointRefinement
      (wholePositive : 0 < wholeRefinement) (midpointPositive : 0 < midpointRefinement),
      floor ≤ wholeRefinement → floor ≤ midpointRefinement →
      Norm.vector (zipWith (· - ·) (path.prepareConnection wholeRefinement wholePositive initial).value
        (path.subdivideMidpoints.prepareConnection midpointRefinement midpointPositive initial).value) <
          request.tolerance} := by
  let bound := Norm.vector initial
  let parentScale := path.connectionRefinementScale bound 0
  let midpointScale := path.subdivideMidpoints.connectionRefinementScale bound 0
  let scale := 8 * (parentScale + midpointScale) / (16 : Rational) ^ 3
  have parentNonnegative := path.connectionRefinementScale_nonnegative
    (Norm.vector_nonnegative initial) (Order.Basic.le_refl _)
  have midpointNonnegative := path.subdivideMidpoints.connectionRefinementScale_nonnegative
    (Norm.vector_nonnegative initial) (Order.Basic.le_refl _)
  have scaleNonnegative : 0 ≤ scale :=
    Order.Field.div_nonneg_direct (mul_nonneg_direct (by decide +kernel)
      (add_le_add_direct parentNonnegative midpointNonnegative)) (by decide +kernel)
  let selected := Search.Selection.build scale scaleNonnegative 0 request.tolerance request.positive
  let floor : Nat := 2 ^ selected.stage
  have positive : 0 < floor := Nat.pow_pos (by decide +kernel)
  refine ⟨floor, positive, ?_⟩
  intro wholeRefinement midpointRefinement wholePositive midpointPositive wholeLater midpointLater
  let matched := path.prepareConnectionSubdivision floor positive initial
  let whole := path.prepareConnection wholeRefinement wholePositive initial
  let midpoint := path.subdivideMidpoints.prepareConnection midpointRefinement midpointPositive initial
  let denominator := (16 : Rational) ^ 3 * (floor : Rational) ^ 2
  have pay : ConnectionSubdivision.GridAllowance floor denominator := by
    intro start finish axis safe firstRefinement lastRefinement firstInitial lastInitial first last
      floorPositive firstFloor lastFloor amount charge bounded incoming
    exact first.value_difference_le_atFloor_squared last floorPositive firstFloor lastFloor
      amount charge bounded incoming
  have zero := zero_initial_charge initial denominator
  have wholeBound := ConnectionSubdivision.ordinary_value_le_withGridAllowance whole matched pay positive wholeLater
    (ConnectionSubdivision.prepareConnectionSubdivision_refinesAtLeast floor positive)
    bound 0 (Order.Basic.le_refl _) zero
  have midpointBound := ConnectionSubdivision.midpoint_value_le_withGridAllowance midpoint matched pay positive
    midpointLater (ConnectionSubdivision.prepareConnectionSubdivision_childrenRefineAtLeast floor positive)
    bound 0 (Order.Basic.le_refl _) zero
  have wholePaid := wholeBound.trans_eq (congrArg (fun value : Rational => 4 * value / denominator)
    (whole.refinementScale_eq_path bound 0))
  have midpointPaid := midpointBound.trans_eq (congrArg (fun value : Rational => 4 * value / denominator)
    (midpoint.refinementScale_eq_path bound 0))
  have lastPaid := (Norm.vector_sub_swap matched.values.1 midpoint.value).trans_le midpointPaid
  have count : floor ^ 2 = 4 ^ selected.stage := by
    change ((2 : Nat) ^ selected.stage) ^ 2 = _
    rw [← Nat.pow_mul, Nat.mul_comm selected.stage 2, Nat.pow_mul]
  have square : (floor : Rational) ^ 2 = (4 : Rational) ^ selected.stage :=
    (Algebra.NatCast.pow (R := Rational) floor 2).symm.trans
      ((congrArg (fun n : Nat => (n : Rational)) count).trans (Algebra.NatCast.pow (R := Rational) 4 selected.stage))
  calc
    _ ≤ 2 * (Norm.vector (zipWith (· - ·) whole.value matched.values.1) +
        Norm.vector (zipWith (· - ·) matched.values.1 midpoint.value)) :=
      Norm.vector_sub_le_via whole.value matched.values.1 midpoint.value
    _ ≤ 2 * (4 * parentScale / denominator + 4 * midpointScale / denominator) :=
      mul_le_mul_of_nonneg_left_direct (add_le_add_direct wholePaid lastPaid) (by decide +kernel)
    _ = scale / (floor : Rational) ^ 2 := by
      unfold scale denominator
      simp only [Field.div_eq_mul_inv_direct, Field.inv_mul_direct]
      ring1
    _ = quarterRadius scale selected.stage := congrArg (fun value => scale / value) square
    _ < request.tolerance :=
      selected.allowance_eq.symm.trans_lt selected.accurate

end Purelib.Curves.Legendre.Paths.SafePath

end
