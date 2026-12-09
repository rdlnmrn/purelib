module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
public import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Agreement of local moves from independent preparation budgets

Original frame comparisons identify the source and target labels of two
independently prepared fibres. A common small square identifies their actual
continued root programs, so both retained moves respect those comparisons.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)

variable {lowerBound ceiling otherLowerBound otherCeiling : Fraction.Rational}
  {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound ceiling degree}
  {other : Preparation.Budget otherLowerBound otherCeiling degree}
  {a b : Gaussian.Basic.Canonical}
  {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
  {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
  {otherALower : otherLowerBound ≤ Gaussian.Norm.Basic.normSq a}
  {otherBLower : otherLowerBound ≤ Gaussian.Norm.Basic.normSq b}

/-- Equivalent original root programs put their retained centres within three larger preparation radii.

The same parameter is retained on both sides. A finite comparison of the
original names supplies possible samples in their original squares, so the
result changes neither fibre nor its selected label.
-/
theorem centres_close_of_equivalent
    (first : Preparation.Budget.FibreAt budget a aLower) (last : Preparation.Budget.FibreAt other a otherALower)
    (radiusLe : other.radius ≤ budget.radius) (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name) :
    (Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains
        (last.center lastIndex) :=
  Power.Track.centres_close_of_rootEquivalent first.original.1
    (first.frame.owners index).2 (last.frame.owners lastIndex).2 _ _
    budget.radius other.radius budget.radius_positive other.radius_positive
    (first.frame_box index) (last.frame_box lastIndex) budget.radius budget.radius_positive
    (Fraction.Order.Basic.le_refl _) radiusLe equivalent

/-- Actual continued tracks from two retained prepared fibres agree inside their same derivative-small centre box.

The source radicands may differ. Both actual source squares retain their
original budgets and support, while their supplied centre containment puts
both continued programs in one small box at the same target radicand.
-/
private def movedEquivalent_of_centres
    {secondParameter targetParameter : Gaussian.Basic.Canonical}
    {secondLower : otherLowerBound ≤ Gaussian.Norm.Basic.normSq secondParameter}
    {targetNonzero : targetParameter ≠ 0}
    (first : Preparation.Budget.FibreAt budget a aLower)
    (second : Preparation.Budget.FibreAt other secondParameter secondLower)
    (leftLast rightLast : Frame targetNonzero degree)
    (left : Move first.frame leftLast) (right : Move second.frame rightLast)
    (targetLower : lowerBound ≤ Gaussian.Norm.Basic.normSq targetParameter)
    (radiusLe : other.radius ≤ budget.radius)
    (secondUpper : Gaussian.Norm.Basic.normSq secondParameter ≤ budget.upper)
    (index secondIndex : Fin degree.value)
    (centres : (Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains
        (second.center secondIndex)) :
    NamedEquivalent ((leftLast.owners (left.targetIndex index)).value targetNonzero).name
      ((rightLast.owners (right.targetIndex secondIndex)).value targetNonzero).name := by
  let leftRow := left.row index
  let rightRow := right.row secondIndex
  have leftBox := leftRow.initial_eq.trans
    ((congrArg (fun occurrence : Occurrence a degree => occurrence.2.initial.box) leftRow.original_eq).trans
      (first.frame_box index))
  have rightBox := rightRow.initial_eq.trans
    ((congrArg (fun occurrence : Occurrence secondParameter degree => occurrence.2.initial.box)
      rightRow.original_eq).trans (second.frame_box secondIndex))
  have outerNonnegative : 0 ≤ 32 * budget.radius := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le budget.radius_positive.le
  let common := Box.Square.Centered.Affine.centeredSquare (first.center index) (32 * budget.radius) outerNonnegative
  have firstInside : (Box.Square.Centered.Affine.centeredSquare (first.center index) budget.radius
      budget.radius_positive.le).Contains (first.center index) := by
    have inside := (first.frame.owners index).2.initial.box.contains_center
    rewrite [first.frame_box index, Box.CenteredSquare.centeredSquare_center] at inside
    exact inside
  have leftCommon : leftRow.continued.2.initial.box.Refines common := by
    rewrite [leftBox]
    exact Box.CenteredSquare.centeredSquare_refines_of_center_contains budget.radius_positive.le
      budget.radius_positive.le outerNonnegative firstInside (by
        have paid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 32) (by decide)) budget.radius_positive.le
        exact (show budget.radius + budget.radius = 2 * budget.radius by ring1).trans_le paid)
  have rightCommon : rightRow.continued.2.initial.box.Refines common := by
    rewrite [rightBox]
    apply Box.CenteredSquare.centeredSquare_refines_of_center_contains other.radius_positive.le
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le) outerNonnegative centres
    have paid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 32) (by decide)) budget.radius_positive.le
    exact ((Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (3 * budget.radius))
      radiusLe).trans_eq (show 3 * budget.radius + budget.radius = 4 * budget.radius by ring1)).trans paid
  have leftSupported : leftRow.continued.2.initial.box.Refines budget.ambient := by
    rewrite [leftRow.initial_eq, leftRow.original_eq]
    exact first.frame_supported index
  have rightSupported : rightRow.continued.2.initial.box.Refines budget.ambient := by
    rewrite [rightRow.initial_eq, rightRow.original_eq]
    exact second.frame_supportedIn budget secondUpper secondIndex
  have commonSmall : common.diagonalSq <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separationAt targetParameter targetLower) :=
    (Box.Square.Centered.Affine.centeredSquare_diagonalSq _ outerNonnegative).trans_lt
      (budget.radiusExpandedSmallAt targetParameter targetLower)
  let continued := Power.Track.rootEquivalent_of_initial_commonSmall targetNonzero
    (budget.separationAt targetParameter targetLower) leftRow.continued.2 rightRow.continued.2
    leftSupported rightSupported common leftCommon rightCommon commonSmall
  exact leftRow.selected.equivalent.symm.trans (continued.trans rightRow.selected.equivalent)

/-- Equivalent source roots have equivalent moved roots when the first retained radius bounds the second.

The two continued tracks keep their original source squares. Their centres
lie within three larger radii, so both squares fit in the same derivative-small
box. Original target selections transport that operational agreement to the
actual target frame occurrences without rebuilding either move.
-/
private def movedEquivalent_of_radius_le
    (first : Preparation.Budget.FibreAt budget a aLower) (last : Preparation.Budget.FibreAt budget b bLower)
    (otherFirst : Preparation.Budget.FibreAt other a otherALower)
    (otherLast : Preparation.Budget.FibreAt other b otherBLower)
    (left : Move first.frame last.frame) (right : Move otherFirst.frame otherLast.frame)
    (radiusLe : other.radius ≤ budget.radius) (sourceUpper : Gaussian.Norm.Basic.normSq a ≤ budget.upper)
    (index otherIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((otherFirst.frame.owners otherIndex).value otherFirst.original.1).name) :
    NamedEquivalent ((last.frame.owners (left.targetIndex index)).value last.original.1).name
      ((otherLast.frame.owners (right.targetIndex otherIndex)).value otherLast.original.1).name := by
  have centres := centres_close_of_equivalent
    first otherFirst radiusLe index otherIndex equivalent
  exact movedEquivalent_of_centres first otherFirst last.frame otherLast.frame left right bLower radiusLe
    sourceUpper index otherIndex centres

/-- Independently prepared actual moves commute with the same retained source and target frame comparisons.

Each source radicand meets both original budgets' ceilings. The larger
retained radius supplies a common derivative-small box for the two actual
continued tracks; no radius ordering, transport agreement or new preparation
is supplied by the caller. Original target distinguishability identifies the
same stored classification indices.
-/
theorem move_targetIndex_comparison
    (first : Preparation.Budget.FibreAt budget a aLower) (last : Preparation.Budget.FibreAt budget b bLower)
    (otherFirst : Preparation.Budget.FibreAt other a otherALower)
    (otherLast : Preparation.Budget.FibreAt other b otherBLower)
    (left : Move first.frame last.frame) (right : Move otherFirst.frame otherLast.frame)
    (source : Comparison first.frame otherFirst.frame) (target : Comparison last.frame otherLast.frame)
    (sourceUpper : Gaussian.Norm.Basic.normSq a ≤ budget.upper)
    (otherSourceUpper : Gaussian.Norm.Basic.normSq a ≤ other.upper) (index : Fin degree.value) :
    target.target (left.targetIndex index) = right.targetIndex (source.target index) := by
  have identifies (moved : NamedEquivalent
      ((last.frame.owners (left.targetIndex index)).value last.original.1).name
      ((otherLast.frame.owners (right.targetIndex (source.target index))).value otherLast.original.1).name) :
      target.target (left.targetIndex index) = right.targetIndex (source.target index) :=
    otherLast.frame.distinguish _ _ ((target.equivalent (left.targetIndex index)).symm.trans moved)
  cases Fraction.Order.Basic.le_total other.radius budget.radius with
  | inl paid =>
      exact identifies (movedEquivalent_of_radius_le first last otherFirst otherLast left right paid sourceUpper
        index (source.target index) (source.equivalent index))
  | inr paid =>
      exact identifies (movedEquivalent_of_radius_le otherFirst otherLast first last right left paid otherSourceUpper
        (source.target index) index (source.equivalent index).symm).symm

/-- Opposite independently prepared moves undo one another under their same retained endpoint comparisons.

The first budget pays an internal reverse move between its unchanged
endpoint fibres. Its two-move return law and the independent forward-move
comparison identify the supplied opposite move's actual target label.
-/
theorem move_targetIndex_reverse_comparison
    (first : Preparation.Budget.FibreAt budget a aLower) (last : Preparation.Budget.FibreAt budget b bLower)
    (otherFirst : Preparation.Budget.FibreAt other b otherBLower)
    (otherLast : Preparation.Budget.FibreAt other a otherALower)
    (atLeastTwo : 2 ≤ degree.value)
    (left : Move first.frame last.frame) (right : Move otherFirst.frame otherLast.frame)
    (source : Comparison first.frame otherLast.frame) (target : Comparison last.frame otherFirst.frame)
    (sourceUpper : Gaussian.Norm.Basic.normSq b ≤ budget.upper)
    (otherSourceUpper : Gaussian.Norm.Basic.normSq b ≤ other.upper) (index : Fin degree.value) :
    right.targetIndex (target.target (left.targetIndex index)) = source.target index := by
  have small : Gaussian.Norm.Basic.normSq (b - a) < budget.bound := by
    have paid := left.small index
    rewrite [first.bound index] at paid
    exact (Gaussian.Norm.Bounds.normSq_sub_symm b a).trans_lt paid
  let backward := Move.ofFrames atLeastTwo last.frame first.frame last.separated (fun sheet => by
    rewrite [last.bound sheet]
    exact small)
  have compared := move_targetIndex_comparison last first otherFirst otherLast backward right target source
    sourceUpper otherSourceUpper (left.targetIndex index)
  have returned := two_move_return first last atLeastTwo left backward index
  rewrite [returned] at compared
  exact compared.symm

/-- A two-step actual route through a different preparation budget agrees with its original direct transport.

The first move identifies the intermediate retained root with a continued
root in the unchanged original source square. The two actual continuations
to the final radicand therefore fit one derivative-small square, whichever
original radius is larger. Both original budgets and every selected target
index are retained; the radius ordering is decided internally.
-/
theorem move_targetIndex_comp_independent
    {c : Gaussian.Basic.Canonical} {otherCLower : otherLowerBound ≤ Gaussian.Norm.Basic.normSq c}
    (first : Preparation.Budget.FibreAt budget a aLower) (middle : Preparation.Budget.FibreAt other b otherBLower)
    (last : Preparation.Budget.FibreAt other c otherCLower)
    (firstMove : Move first.frame middle.frame) (lastMove : Move middle.frame last.frame)
    (direct : Move first.frame last.frame)
    (targetLower : lowerBound ≤ Gaussian.Norm.Basic.normSq c)
    (sourceUpper : Gaussian.Norm.Basic.normSq a ≤ other.upper)
    (middleUpper : Gaussian.Norm.Basic.normSq b ≤ budget.upper) (index : Fin degree.value) :
    lastMove.targetIndex (firstMove.targetIndex index) = direct.targetIndex index := by
  let firstRow := firstMove.row index
  let middleIndex := firstMove.targetIndex index
  have firstBox := firstRow.initial_eq.trans
    ((congrArg (fun occurrence : Occurrence a degree => occurrence.2.initial.box) firstRow.original_eq).trans
      (first.frame_box index))
  cases Fraction.Order.Basic.le_total other.radius budget.radius with
  | inl radiusLe =>
      have centres := Power.Track.centres_close_of_rootEquivalent middle.original.1
        firstRow.continued.2 (middle.frame.owners middleIndex).2 _ _
        budget.radius other.radius budget.radius_positive other.radius_positive firstBox
        (middle.frame_box middleIndex) budget.radius budget.radius_positive (Fraction.Order.Basic.le_refl _)
        radiusLe firstRow.selected.equivalent
      let equivalent := movedEquivalent_of_centres first middle last.frame last.frame direct lastMove targetLower
        radiusLe middleUpper index middleIndex centres
      exact (last.frame.distinguish _ _ equivalent).symm
  | inr radiusLe =>
      have centres := Power.Track.centres_close_of_rootEquivalent middle.original.1
        (middle.frame.owners middleIndex).2 firstRow.continued.2 _ _
        other.radius budget.radius other.radius_positive budget.radius_positive (middle.frame_box middleIndex)
        firstBox other.radius other.radius_positive (Fraction.Order.Basic.le_refl _) radiusLe
        firstRow.selected.equivalent.symm
      let equivalent := movedEquivalent_of_centres middle first last.frame last.frame lastMove direct otherCLower
        radiusLe sourceUpper middleIndex index centres
      exact last.frame.distinguish _ _ equivalent

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt
