module

public import Purelib.RootIsolation.Power.Frame
public import Purelib.RootIsolation.Power.Frame.Move
public import Purelib.RootIsolation.Power.Bounds
public import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
public import Purelib.RootIsolation.Newton.Restart.Separated.Preparation
import Purelib.RootIsolation.Newton.Restart.Separated.Radius
public import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Track.Separation.Separated
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian.Newton.Box

open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Newton

/-!
# Predictable Newton preparation of complete original power frames

The original global root square has one unit of padding. A positive common
radius is computed from the same derivative and Taylor bounds. One cached
Lipschitz bound serves every materialized original-owner refinement, retaining
their common winding witnesses and predictable Newton squares.
-/

public section

namespace Purelib.RootIsolation.Power.Frame

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Newton.Restart.Separated.Basic
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0} {degree : Nat.Positive.RootDegree}
  {ambient : Box}
  {separation : Derivative.Separation.Basic.Certificate
    (Power.Gaussian.rootPolynomial parameter degree) ambient}

/-- The original power-polynomial root square with one unit of coordinate padding. -/
@[expose] def preparationAmbient (parameter : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) : Box :=
  let radius := Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius
    (Power.Gaussian.rootPolynomial parameter degree)
  Box.symmetric (radius + 1) (by
    have radiusPositive : 0 < radius := Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius_pos
      (Power.Gaussian.rootPolynomial parameter degree)
    have nonnegative := Order.Arithmetic.add_le_add_direct
      radiusPositive.le
      (show (0 : Fraction.Rational) ≤ 1 by decide)
    rewrite [Fraction.Field.zero_add] at nonnegative
    exact nonnegative)

/-- Derivative separation on the same padded root ambient from the original nonzero radicand. -/
@[expose] def preparationSeparation (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree) :=
  Power.Gaussian.DerivativeSeparation.parameterDerivativeSeparation
    (Gaussian.Norm.Basic.normSq parameter) (Gaussian.Norm.Basic.normSq_pos nonzero)
    (Fraction.Order.Basic.le_refl _) degree (preparationAmbient parameter degree)

/-- A common positive radius and materialized Newton preparations of every original frame occurrence.

The original frame remains a parameter. Each stored entry keeps its same
original winding refinement and anchor-driven predictable Newton square.
-/
@[expose] def Preparation (frame : Frame nonzero degree)
    {ambient : Box} (separation : Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient) : Type 1 :=
  (radius : {value : Fraction.Rational // 0 < value ∧ 32 * value ^ 2 <
    Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation}) ×
    Vector.DependentVector fun index =>
      SeparatedRestartInput.Preparation separation (frame.owners index).2 radius.val

namespace Preparation

variable {frame : Frame nonzero degree}

/-- Read the common computed radius retained by all original owner preparations. -/
@[expose] def radius (prepared : Preparation frame separation) : Fraction.Rational := prepared.1.val

/-- The retained common radius is positive. -/
theorem radius_positive (prepared : Preparation frame separation) : 0 < prepared.radius := prepared.1.property.1

/-- Read the same stored preparation of an original frame occurrence. -/
@[expose] def owner (prepared : Preparation frame separation) (index : Fin degree.value) :
    SeparatedRestartInput.Preparation separation (frame.owners index).2 prepared.radius :=
  prepared.2.get index

/-- The common radius keeps every doubled prepared square below the retained uniqueness threshold. -/
theorem radius_small (prepared : Preparation frame separation) :
    32 * prepared.radius ^ 2 <
      Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation :=
  prepared.1.property.2

/-- Materialize original-owner preparations using the same supplied common radius, slope cache and root ambient.

The original support and fixed side margins keep every retained winding
refinement inside the root ambient. The positive radius pays both the
Taylor and uniqueness requests and is reused for every stored owner.
-/
@[expose] def ofRadius (frame : Frame nonzero degree)
    (separation : Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (inner : Box) (supported : ∀ index, (frame.owners index).2.initial.box.Refines inner)
    (lipschitz : Fraction.Rational)
    (lipschitz_eq : lipschitz = Dense.Gaussian.Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (radius : Fraction.Rational) (positive : 0 < radius)
    (small : 32 * radius ^ 2 <
      Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation)
    (leftMargin : ambient.xLower + 2 * radius < inner.xLower)
    (rightMargin : inner.xUpper + 2 * radius < ambient.xUpper)
    (bottomMargin : ambient.yLower + 2 * radius < inner.yLower)
    (topMargin : inner.yUpper + 2 * radius < ambient.yUpper)
    (taylorSmall : 2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial parameter degree) ambient * radius ^ 2) ≤ separation.margin) :
    Preparation frame separation :=
  let owners := Vector.DependentVector.ofFn fun index =>
    SeparatedRestartInput.Preparation.ofTrack
      (by rewrite [Power.Gaussian.rootPolynomial_degree]; exact degree.positive)
      (frame.owners index).2 inner (supported index) lipschitz lipschitz_eq radius positive
      leftMargin rightMargin bottomMargin topMargin taylorSmall
  ⟨⟨radius, positive, small⟩, owners⟩

/-- Automatically prepare all original frame occurrences with one cached slope and common positive radius.

The original support certificate puts every original winding box in its
same global root square. Padding supplies all four strict side margins,
and the computed common radius pays the Taylor request. Each original track
is refined once into a materialized preparation; no frame is re-isolated.
-/
def ofFrame (frame : Frame nonzero degree) (supported : Supported frame) :
    Preparation frame (preparationSeparation nonzero degree) := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let inner := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial
  let ambient := preparationAmbient parameter degree
  let separation := preparationSeparation nonzero degree
  let lipschitz := Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial ambient
  let taylor := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient
  let radius := Restart.Separated.Radius.ofBounds separation.margin taylor
  have taylorPositive := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial ambient
  have positive : 0 < radius := Restart.Separated.Radius.positive separation.margin_pos taylorPositive
  have taylorSmall : 2 * (36 * taylor * radius ^ 2) ≤ separation.margin :=
    Restart.Separated.Radius.taylorSmall separation.margin_pos taylorPositive
  have twiceSmall : 2 * radius < 1 := Restart.Separated.Radius.twice_small
  let rootRadius := Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius polynomial
  have leftMargin : ambient.xLower + 2 * radius < inner.xLower := by
    change -(rootRadius + 1) + 2 * radius < -rootRadius
    have shifted := Order.Arithmetic.add_lt_add_right_direct twiceSmall (-(rootRadius + 1))
    calc
      -(rootRadius + 1) + 2 * radius = 2 * radius + -(rootRadius + 1) := Fraction.Field.add_comm _ _
      _ < 1 + -(rootRadius + 1) := shifted
      _ = -rootRadius := by ring1
  have rightMargin : inner.xUpper + 2 * radius < ambient.xUpper := by
    change rootRadius + 2 * radius < rootRadius + 1
    exact Order.Arithmetic.add_lt_add_left_direct twiceSmall _
  have radiusSmall : 32 * radius ^ 2 <
      Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation :=
    Restart.Separated.Radius.uniquenessSmall separation.margin_pos taylorPositive
  exact ofRadius frame separation inner supported lipschitz rfl radius positive radiusSmall
    leftMargin rightMargin leftMargin rightMargin taylorSmall

/-- Different original winding refinements retain the original frame's positive box separation. -/
theorem sources_separated (prepared : Preparation frame separation) (originalSeparated : InitialSeparated frame)
    (first last : Fin degree.value) (different : first ≠ last) :
    (prepared.owner first).source.box.Separated (prepared.owner last).source.box :=
  (originalSeparated first last different).of_refines
    (Refinement.StrictInterior.refines (prepared.owner first).source_strict_original)
    (Refinement.StrictInterior.refines (prepared.owner last).source_strict_original)

/-- Predictable Newton squares for different original occurrences have a positive coordinate gap.

An overlap would support both positively separated original refinements
in a doubled square below the shared derivative uniqueness threshold.
Their own original refinement programs contradict that small common support.
-/
theorem boxes_separated (prepared : Preparation frame separation) (originalSeparated : InitialSeparated frame)
    (first last : Fin degree.value) (different : first ≠ last) :
    (prepared.owner first).input.centeredBox.Separated (prepared.owner last).input.centeredBox := by
  let left := prepared.owner first
  let right := prepared.owner last
  let leftBox := left.input.centeredBox
  let rightBox := right.input.centeredBox
  by_cases separated : leftBox.Separated rightBox
  · exact separated
  · let point := Box.overlapPoint leftBox rightBox
    have contained := Box.contains_overlapPoint_of_not_separated separated
    have twicePositive := Order.Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide)
      prepared.radius_positive
    let common := Centered.Affine.centeredSquare point (2 * prepared.radius) twicePositive.le
    have leftCommon : leftBox.Refines common := by
      have included := Box.CenteredSquare.centeredSquare_refines_double_at_member left.input.radiusPositive.le
        contained.1
      have same : Centered.Affine.centeredSquare point (2 * left.input.radius)
          (Order.Arithmetic.mul_nonneg_direct (by decide) left.input.radiusPositive.le) = common := by
        apply Box.ext <;> simp only [-eq_self, -iff_self, common, Centered.Affine.centeredSquare,
          left.radius_eq] <;> rfl
      exact same ▸ included
    have rightCommon : rightBox.Refines common := by
      have included := Box.CenteredSquare.centeredSquare_refines_double_at_member right.input.radiusPositive.le
        contained.2
      have same : Centered.Affine.centeredSquare point (2 * right.input.radius)
          (Order.Arithmetic.mul_nonneg_direct (by decide) right.input.radiusPositive.le) = common := by
        apply Box.ext <;> simp only [-eq_self, -iff_self, common, Centered.Affine.centeredSquare,
          right.radius_eq] <;> rfl
      exact same ▸ included
    have leftSource := (Refinement.StrictInterior.refines left.source_strict_prepared).trans leftCommon
    have rightSource := (Refinement.StrictInterior.refines right.source_strict_prepared).trans rightCommon
    have small : common.diagonalSq <
        Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation := by
      have diagonal := Centered.Affine.centeredSquare_diagonalSq point twicePositive.le
      have same : (8 : Fraction.Rational) * (2 * prepared.radius) ^ 2 = 32 * prepared.radius ^ 2 := by ring1
      exact (diagonal.trans same).trans_lt prepared.radius_small
    exact (Track.Separation.Separated.separated_tracks_not_supported_in_small_common_box_of_refines
      (by rewrite [Power.Gaussian.rootPolynomial_degree]; exact degree.positive) separation
      (frame.owners first).2 (frame.owners last).2 left.source right.source
      ((Refinement.StrictInterior.refines left.source_strict_prepared).trans left.input.centeredBox_refines)
      ((Refinement.StrictInterior.refines right.source_strict_prepared).trans right.input.centeredBox_refines)
      (prepared.sources_separated originalSeparated first last different) common leftSource rightSource small).elim

set_option genInjectivity false in
/-- Both saved root comparisons for a single prepared frame occurrence. -/
structure RowComparisons (originalApprox preparedApprox : Sequence.ApproximationData)
    (originalName preparedName : CoherentNamed) : Type where
  /-- The saved comparison of the two exact retained complete root approximations. -/
  rawComparison : NamedEquivalent originalApprox.toNamed preparedApprox.toNamed
  /-- The saved division-safe comparison at the same original frame index. -/
  agreement : NamedEquivalent originalName.name preparedName.name

/-- A prepared occurrence with the actual endpoint caches and both retained root comparisons.

The original bounded frame position and continued occurrence remain its
owners. The two reducible numerical caches stay in Type zero. The raw
comparison reads their exact saved approximations; the division-safe
agreement keeps its original endpoint names and comparison composition.
-/
@[expose] def Row (prepared : Preparation frame separation) (bound : Fraction.Rational)
    (index : Fin degree.value) : Type :=
  (continued : {occurrence : Occurrence parameter degree //
    occurrence.2.initial.box = (prepared.owner index).input.centeredBox ∧
      occurrence.2.initial.clearance.bound = bound ∧ occurrence.1 = occurrence.2.initial.box}) ×
  (caches : Track.Cache (frame.owners index).2 × Track.Cache continued.val.2) ×
  RowComparisons caches.1.approximation.val caches.2.approximation.val
    ((frame.owners index).value nonzero) (continued.val.value nonzero)

namespace Row

variable {prepared : Preparation frame separation} {bound : Fraction.Rational} {index : Fin degree.value}

/-- The continued occurrence and its retained box, clearance bound and ambient identities. -/
@[expose] def continued (row : Row prepared bound index) := row.1

/-- The actual numerical cache of the same original bounded frame occurrence. -/
@[expose] def originalCache (row : Row prepared bound index) := row.2.1.1

/-- The actual numerical cache of the same retained continued occurrence. -/
@[expose] def preparedCache (row : Row prepared bound index) := row.2.1.2

/-- The saved comparison of the two exact retained complete root approximations. -/
@[expose] def rawComparison (row : Row prepared bound index) := row.2.2.rawComparison

/-- The saved division-safe comparison at the same original frame index. -/
@[expose] def agreement (row : Row prepared bound index) := row.2.2.agreement

end Row

/-- A positive common boundary margin and all materialized prepared root programs of the same original frame. -/
@[expose] def Realization (prepared : Preparation frame separation) : Type 1 :=
  (bound : {value : Fraction.Rational // 0 < value}) × Vector.DependentVector (Row prepared bound.val)

namespace Realization

variable {prepared : Preparation frame separation}

/-- Read the common positive boundary margin retained by all prepared root programs. -/
@[expose] def bound (realized : Realization prepared) : Fraction.Rational := realized.1.val

/-- The same retained boundary margin is strictly positive. -/
theorem bound_positive (realized : Realization prepared) : 0 < realized.bound := realized.1.property

/-- Read a materialized prepared root and its original program agreement at the same original frame index. -/
@[expose] def row (realized : Realization prepared) (index : Fin degree.value) : Row prepared realized.bound index :=
  realized.2.get index

/-- Every materialized root starts on its same original-owner preparation's predictable Newton square. -/
theorem row_box (realized : Realization prepared) (index : Fin degree.value) :
    (realized.row index).continued.val.2.initial.box = (prepared.owner index).input.centeredBox :=
  (realized.row index).continued.property.1

/-- Every materialized root keeps exactly the same retained common boundary margin. -/
theorem row_bound (realized : Realization prepared) (index : Fin degree.value) :
    (realized.row index).continued.val.2.initial.clearance.bound = realized.bound :=
  (realized.row index).continued.property.2.1

/-- Every retained prepared root has its original initial square as its complete track ambient. -/
theorem row_ambient (realized : Realization prepared) (index : Fin degree.value) :
    (realized.row index).continued.val.1 = (realized.row index).continued.val.2.initial.box :=
  (realized.row index).continued.property.2.2

/-- Classify an occurrence through the original frame and its same retained prepared owner vector. -/
def selectFromOwners (realized : Realization prepared)
    (owners : Data.Vector (Occurrence parameter degree) degree.value)
    (owners_eq : ∀ index, owners index = (realized.row index).continued.val)
    (occurrence : Occurrence parameter degree) :
    Purelib.Riemann.RootContinuation.RootOwnerFrames.NameSelection
      (fun index => ((owners index).value nonzero).name) (occurrence.value nonzero).name := by
  let selected := frame.select occurrence
  have agreement : NamedEquivalent (occurrence.value nonzero).name
      ((realized.row selected.index).continued.val.value nonzero).name :=
    selected.equivalent.trans (realized.row selected.index).agreement
  rewrite [← owners_eq selected.index] at agreement
  exact ⟨selected.index, agreement⟩

/-- Retain the actual prepared roots as a complete frame with the same original degree indices.

The stored owner vector reads the materialized tracks. Classification uses
the original frame once and transports its result through the corresponding
stored agreement; it constructs no second isolation or preparation bank.
-/
@[expose] def toFrame (realized : Realization prepared) : Frame nonzero degree :=
  let owners := Vector.Basic.vectorOfFn fun index => (realized.row index).continued.val
  { owners := owners
    distinguish := fun first last equivalent => by
      have firstEq : owners first = (realized.row first).continued.val := Vector.Basic.vectorOfFn_apply _ _
      have lastEq : owners last = (realized.row last).continued.val := Vector.Basic.vectorOfFn_apply _ _
      rewrite [firstEq, lastEq] at equivalent
      exact frame.distinguish first last
        ((realized.row first).agreement.trans (equivalent.trans (realized.row last).agreement.symm))
    select := selectFromOwners realized owners (fun index => Vector.Basic.vectorOfFn_apply _ index) }

/-- The complete prepared frame reads the actual stored root at the same original index. -/
theorem toFrame_owner (realized : Realization prepared) (index : Fin degree.value) :
    realized.toFrame.owners index = (realized.row index).continued.val := Vector.Basic.vectorOfFn_apply _ _

/-- The same materialized frame retains each prepared root's exact initial square as its ambient. -/
theorem toFrame_ambient (realized : Realization prepared) (index : Fin degree.value) :
    (realized.toFrame.owners index).1 = (realized.toFrame.owners index).2.initial.box := by
  rewrite [realized.toFrame_owner index]
  exact realized.row_ambient index

/-- The complete prepared frame retains positive separation of its actual root boxes. -/
theorem toFrame_separated (realized : Realization prepared) (originalSeparated : InitialSeparated frame) :
    InitialSeparated realized.toFrame := by
  intro first last different
  rewrite [realized.toFrame_owner first, realized.toFrame_owner last, realized.row_box first, realized.row_box last]
  exact prepared.boxes_separated originalSeparated first last different

/-- Every original prepared-frame occurrence keeps the same common positive boundary margin. -/
theorem toFrame_bound (realized : Realization prepared) (index : Fin degree.value) :
    (realized.toFrame.owners index).2.initial.clearance.bound = realized.bound := by
  rewrite [realized.toFrame_owner index]
  exact realized.row_bound index

/-- Read the exact coordinate midpoint of the same stored prepared root's initial square. -/
@[expose] def center (realized : Realization prepared) (index : Fin degree.value) : Gaussian.Basic.Canonical :=
  (realized.row index).continued.val.2.initial.box.center

/-- The cached prepared centre is the Newton update at the same original refinement anchor. -/
theorem center_eq_newton (realized : Realization prepared) (index : Fin degree.value) :
    realized.center index = Newton.Box.Anchor.anchorNewtonCenter
      (Power.Gaussian.rootPolynomial parameter degree) (prepared.owner index).input.source :=
  (congrArg Box.center (realized.row_box index)).trans
    (Box.CenteredSquare.centeredSquare_center _ _ _)

/-- The stored centre stays within one preparation radius of its same retained original winding anchor.

The original restart's residual and derivative margin bound its actual
Newton displacement. Its anchor and radius identities transport that bound
to the unchanged source refinement and cached prepared centre.
-/
theorem center_near_source (realized : Realization prepared) (index : Fin degree.value) :
    Gaussian.Norm.Basic.normSq (realized.center index - (prepared.owner index).source.box.anchor) ≤
      prepared.radius ^ 2 := by
  rewrite [realized.center_eq_newton index, ← (prepared.owner index).anchor_eq]
  exact (prepared.owner index).input.displacementSmall.trans_eq
    (congrArg (fun radius : Fraction.Rational => radius ^ 2) (prepared.owner index).radius_eq)

/-- Each actual stored prepared root box is the common-radius square at its cached coordinate midpoint. -/
theorem toFrame_box (realized : Realization prepared) (index : Fin degree.value) :
    (realized.toFrame.owners index).2.initial.box =
      Centered.Affine.centeredSquare (realized.center index) prepared.radius
        prepared.radius_positive.le := by
  let owner := prepared.owner index
  let newtonCenter := Newton.Box.Anchor.anchorNewtonCenter
    (Power.Gaussian.rootPolynomial parameter degree) owner.input.source
  have inputBox : owner.input.centeredBox =
      Centered.Affine.centeredSquare newtonCenter prepared.radius prepared.radius_positive.le := by
    apply Box.ext <;>
      simp only [-eq_self, -iff_self, Restart.Separated.Basic.SeparatedRestartInput.centeredBox,
        Centered.Affine.centeredSquare, owner.radius_eq] <;> rfl
  have rowBox := (realized.row_box index).trans inputBox
  have midpoint : realized.center index = newtonCenter := (congrArg Box.center rowBox).trans
    (Box.CenteredSquare.centeredSquare_center newtonCenter prepared.radius prepared.radius_positive.le)
  rewrite [realized.toFrame_owner index, midpoint]
  exact rowBox

/-- An actual local move between equally prepared frames keeps matched square centres within three common radii.

The continued target root retains the same original source square. Its
stored target classification compares the two actual target root programs,
so finite initial-box sampling bounds their cached centres directly.
-/
theorem move_centers_close (left : Realization prepared)
    {target : Gaussian.Basic.Canonical} {targetNonzero : target ≠ 0} {targetFrame : Frame targetNonzero degree}
    {targetAmbient : Box} {targetSeparation : Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial target degree) targetAmbient}
    {targetPrepared : Preparation targetFrame targetSeparation} (right : Realization targetPrepared)
    (sameRadius : prepared.radius = targetPrepared.radius) (move : Move left.toFrame right.toFrame)
    (index : Fin degree.value) :
    (Centered.Affine.centeredSquare (left.center index) (3 * prepared.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) prepared.radius_positive.le)).Contains
        (right.center (move.targetIndex index)) := by
  let row := move.row index
  have leftBox := row.initial_eq.trans
    ((congrArg (fun occurrence : Occurrence parameter degree => occurrence.2.initial.box) row.original_eq).trans
      (left.toFrame_box index))
  have rightBox := right.toFrame_box (move.targetIndex index)
  have radiusTransport :
      Centered.Affine.centeredSquare (right.center (move.targetIndex index)) targetPrepared.radius
        targetPrepared.radius_positive.le =
      Centered.Affine.centeredSquare (right.center (move.targetIndex index)) prepared.radius
        prepared.radius_positive.le := by
    apply Box.ext <;> simp only [-eq_self, -iff_self, Centered.Affine.centeredSquare, sameRadius] <;> rfl
  exact Power.Track.centres_close_of_rootEquivalent targetNonzero row.continued.2
    (right.toFrame.owners (move.targetIndex index)).2 _ _ prepared.radius prepared.radius
    prepared.radius_positive prepared.radius_positive leftBox (rightBox.trans radiusTransport)
    prepared.radius prepared.radius_positive (Fraction.Order.Basic.le_refl _) (Fraction.Order.Basic.le_refl _)
    row.selected.equivalent

/-- Transport the actual complete prepared frame through a radicand displacement below its same common margin.

The source frame is materialized once from its stored root programs. Its
proved positive separation and the common bound pay every original row of
the existing finite transport and target-frame matching constructor.
-/
def move (realized : Realization prepared) (atLeastTwo : 2 ≤ degree.value)
    (originalSeparated : InitialSeparated frame) {target : Gaussian.Basic.Canonical} {targetNonzero : target ≠ 0}
    (last : Frame targetNonzero degree)
    (small : Gaussian.Norm.Basic.normSq (parameter - target) < realized.bound) : Move realized.toFrame last :=
  let first := realized.toFrame
  Move.ofFrames atLeastTwo first last (realized.toFrame_separated originalSeparated) (fun index => by
    rewrite [realized.toFrame_bound index]
    exact small)

end Realization

/-- Materialize one prepared root with the same common clearance and retained elimination.

The original winding refinement links both actual root programs. Its
clearance certificate consumes the supplied cached scalar bound, so this
entry does not recompute the common Taylor or linearization budgets.
-/
def realizeOwner (prepared : Preparation frame separation) (input : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree)) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial parameter degree) degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    (majorant : Fraction.Rational) (majorantPositive : 0 < majorant)
    (majorant_eq : majorant = Newton.Box.Square.Bounds.separatedNewtonLinearizationMajorant
      (Power.Gaussian.rootPolynomial parameter degree) ambient prepared.radius)
    (bound : Fraction.Rational) (boundPositive : 0 < bound)
    (bound_eq : bound = Square.Separated.separatedNewtonDominanceMargin
      separation prepared.radius ^ 2 / (4 * majorant))
    (index : Fin degree.value) : Row prepared bound index := by
  let owner := prepared.owner index
  have majorantUpper : ∀ point : Gaussian.Basic.Canonical,
      Box.Boundary.OnBoxBoundary owner.input.centeredBox point →
      Gaussian.Norm.Basic.normSq
        ((Newton.Box.Linearization.newtonLinearization
          (Power.Gaussian.rootPolynomial parameter degree) owner.input.source).eval point) ≤ majorant := by
    intro point boundary
    have sameMajorant := (congrArg (fun radius =>
      Newton.Box.Square.Bounds.separatedNewtonLinearizationMajorant
        (Power.Gaussian.rootPolynomial parameter degree) ambient radius)
      owner.radius_eq).trans majorant_eq.symm
    exact (Newton.Box.Square.Bounds.newtonLinearization_boundary_le_majorant
      owner.input.sourceRefines owner.input.radiusPositive boundary).trans_eq sameMajorant
  let originalClearance :=
    Clearance.Box.Boundary.Newton.Square.Separated.separatedNewtonSquareBoundaryClearanceWithMajorant
      input.degreeAtLeastTwo owner.input.newton owner.input.sourceRefines owner.input.radiusPositive
      owner.input.centeredBox_refines owner.input.displacementSmall owner.input.taylorSmall
      majorant majorantPositive majorantUpper
  have sameBound : originalClearance.bound = bound := by
    have exactBound :=
      Clearance.Box.Boundary.Newton.Square.Separated.separatedNewtonSquareBoundaryClearanceWithMajorant_bound
      input.degreeAtLeastTwo owner.input.newton owner.input.sourceRefines owner.input.radiusPositive
      owner.input.centeredBox_refines owner.input.displacementSmall owner.input.taylorSmall
      majorant majorantPositive majorantUpper
    exact exactBound.trans ((congrArg (fun radius =>
      Square.Separated.separatedNewtonDominanceMargin
        separation radius ^ 2 / (4 * majorant)) owner.radius_eq).trans bound_eq.symm)
  let clearance : Clearance.Box.Boundary.Basic.BoundaryClearance
      (Power.Gaussian.rootPolynomial parameter degree) owner.input.centeredBox :=
    { bound := bound
      positive := boundPositive
      lower := fun point boundary => by
        rewrite [← sameBound]
        exact originalClearance.lower point boundary }
  let fresh := owner.track input elimination clearance
  let continued : Occurrence parameter degree := ⟨owner.input.centeredBox, fresh⟩
  let originalOccurrence := frame.owners index
  let originalCache := Track.Cache.prepare originalOccurrence.2
  let preparedCache := Track.Cache.prepare continued.2
  let originalRaw := CoherentNamed.ofApproximation originalCache.tail.val
  let originalValue := Track.prepareRoot nonzero originalOccurrence.2 originalCache.tail.val
    originalCache.tail_eq originalRaw rfl
  let preparedRaw := CoherentNamed.ofApproximation preparedCache.tail.val
  let preparedValue := Track.prepareRoot nonzero continued.2 preparedCache.tail.val
    preparedCache.tail_eq preparedRaw rfl
  let commonApproximation := CoherentRoot.approximation owner.commonTrack
  let rawComparison := owner.equivalent_of_values input elimination clearances continued.2
    (owner.track_initial_box input elimination clearance)
    ⟨originalCache.approximation.val, originalCache.approximation_eq⟩
    ⟨preparedCache.approximation.val, preparedCache.approximation_eq⟩ ⟨commonApproximation, rfl⟩
  let left := Track.root_equivalent_named_of_values nonzero originalOccurrence.2
    ⟨originalCache.approximation.val, originalCache.approximation_eq⟩ originalCache.baseIndex
    originalCache.tail.val originalCache.tail.property originalRaw rfl originalValue.val originalValue.property
  let right := Track.root_equivalent_named_of_values nonzero continued.2
    ⟨preparedCache.approximation.val, preparedCache.approximation_eq⟩ preparedCache.baseIndex
    preparedCache.tail.val preparedCache.tail.property preparedRaw rfl preparedValue.val preparedValue.property
  let actualAgreement := left.trans (rawComparison.trans right.symm)
  let agreement := actualAgreement.transport (congrArg CoherentNamed.name originalValue.property)
    (congrArg CoherentNamed.name preparedValue.property)
  exact ⟨⟨continued, owner.track_initial_box input elimination clearance,
    owner.track_initial_clearance input elimination clearance,
    (owner.track_initial_box input elimination clearance).symm⟩,
    ⟨originalCache, preparedCache⟩, ⟨rawComparison, agreement⟩⟩

/-- Construct all same original prepared root programs with one common cached margin and elimination.

The common positive boundary margin and linearization majorant are computed
once outside the entry-producing function. Every stored track retains the
same original occurrence index and whole-program agreement certificate.
-/
def realize (prepared : Preparation frame separation) (atLeastTwo : 2 ≤ degree.value) : Realization prepared := by
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let elimination := input.elimination
  let clearances := Clearance.Box.Line.Elimination.Provider.AxisClearances.canonical elimination
  let majorant := Newton.Box.Square.Bounds.separatedNewtonLinearizationMajorant
    (Power.Gaussian.rootPolynomial parameter degree) ambient prepared.radius
  have majorantPositive : 0 < majorant :=
    Newton.Box.Square.Bounds.separatedNewtonLinearizationMajorant_pos _ _ prepared.radius_positive
  let margin := Square.Separated.separatedNewtonDominanceMargin
    separation prepared.radius
  let first := prepared.owner ⟨0, degree.positive⟩
  have marginPositive : 0 < margin := by
    have positive := Square.Separated.separatedNewtonDominanceMargin_pos
      separation first.input.radiusPositive first.input.taylorSmall
    have same : margin = Square.Separated.separatedNewtonDominanceMargin
        separation first.input.radius :=
      (congrArg (fun radius => Square.Separated.separatedNewtonDominanceMargin
        separation radius) first.radius_eq).symm
    rewrite [same]
    exact positive
  let bound := margin ^ 2 / (4 * majorant)
  have boundPositive : 0 < bound := Fraction.Order.Field.div_pos_direct
    (Order.Arithmetic.pow_pos_direct marginPositive 2)
    (Order.Arithmetic.mul_pos_direct (by decide) majorantPositive)
  let rows := Vector.DependentVector.ofFn
    (realizeOwner prepared input elimination clearances majorant majorantPositive rfl bound boundPositive rfl)
  exact ⟨⟨bound, boundPositive⟩, rows⟩

end Preparation

end Purelib.RootIsolation.Power.Frame
