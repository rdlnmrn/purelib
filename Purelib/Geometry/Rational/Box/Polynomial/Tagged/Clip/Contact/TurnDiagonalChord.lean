module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonal
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnLift
import Purelib.Data.Rat.Interval.Harmonic
import Purelib.Data.Rat.Interval.SplitTransport.Affine
-- The face comparison uses the original supported port evaluator.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsRefinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Reversible radial transport of an original adjacent-turn midpoint chord -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (observed : AtDepth cell depth)

set_option genInjectivity false in
/-- A radial anchor retains the actual source and target splits and the two common support points. -/
public structure ChordAnchor where
  /-- The inner endpoint of the supported radial deformation. -/
  lower : Rational
  /-- The radius of the original midpoint chord. -/
  sourceRadius : Rational
  /-- The radius of the refined original boundary representative. -/
  targetRadius : Rational
  /-- The outer endpoint of the supported radial deformation. -/
  upper : Rational

/-- Both actual splits occupy the strict interior of a positive radial support band. -/
@[expose] public def ChordAnchor.Proper (datum : ChordAnchor) : Prop :=
  0 < datum.lower ∧ datum.lower < datum.sourceRadius ∧ datum.lower < datum.targetRadius ∧
    datum.sourceRadius < datum.upper ∧ datum.targetRadius < datum.upper ∧ datum.upper < 1

/-- Decide whether each of the displayed actual anchor comparisons holds. -/
public instance (datum : ChordAnchor) : Decidable datum.Proper := by
  unfold ChordAnchor.Proper
  infer_instance

/-- Normalize exactly the original port's two walls and its two actual root representatives. -/
private def portAnchor {box : Box} (port : ContactPort model box) (normalize : Rational → Rational)
    (steps : Nat) : ChordAnchor :=
  let lo := normalize port.bracket.interval.lower
  let hi := normalize port.bracket.interval.upper
  ⟨min lo hi, normalize (rootMidpoint port.bracket.interval),
    normalize (rootMidpoint (port.refinedBracket steps).interval), max lo hi⟩

/-- At an original outer side, use the exact shared root bracket and its same finite refined marker. -/
public def sideAnchor (axis : Axis) (steps : Nat) : ChordAnchor :=
  match axis with
  | .x => portAnchor (observed.sidePort .x) (outwardParameter observed.turn.horizontal observed.turn.keptCorner) steps
  | .y => portAnchor (observed.sidePort .y) (outwardParameter observed.turn.vertical observed.turn.keptCorner) steps

/-- Form the shared original diagonal data using the already computed chord face radii. -/
private def diagonalData (steps : Nat) (x y : ChordAnchor) : ChordAnchor :=
  let old := Interval.Harmonic.diagonal x.sourceRadius y.sourceRadius
  let new := rootMidpoint (observed.turn.diagonalBracket steps).interval
  ⟨min old new / 2, old, new, (1 + max old new) / 2⟩

/-- The original chord and the refined nonlinear cut use the same original diagonal ray. -/
public def diagonalAnchor (steps : Nat) : ChordAnchor :=
  observed.diagonalData steps (observed.sideAnchor .x steps) (observed.sideAnchor .y steps)

set_option genInjectivity false in
/-- The checked three-anchor profile on the actual original leaf and requested bisection depth. -/
public structure ChordProfile (steps : Nat) where
  /-- Cache the two properly supported splits on the actual horizontal crossed face. -/
  horizontal : {a : ChordAnchor // a.Proper}
  /-- The horizontal data reads its original directed port. -/
  horizontal_eq : horizontal.val = observed.sideAnchor .x steps
  /-- Cache the two properly supported splits on the actual vertical crossed face. -/
  vertical : {a : ChordAnchor // a.Proper}
  /-- The vertical data reads its original directed port. -/
  vertical_eq : vertical.val = observed.sideAnchor .y steps
  /-- Cache the common properly supported original diagonal sample. -/
  diagonal : {a : ChordAnchor // a.Proper}
  /-- The diagonal sample uses the exact original chord and nonlinear root bracket. -/
  diagonal_eq : diagonal.val = observed.diagonalAnchor steps

set_option genInjectivity false in
/-- Finite preparation returns its checked original anchors or the actual failed comparisons. -/
public inductive ChordProfileCheck (steps : Nat)
  | ready (profile : ChordProfile observed steps)
  | unresolved (horizontal vertical diagonal : ChordAnchor)
      (horizontal_eq : horizontal = observed.sideAnchor .x steps)
      (vertical_eq : vertical = observed.sideAnchor .y steps)
      (diagonal_eq : diagonal = observed.diagonalAnchor steps)
      (failed : ¬ (horizontal.Proper ∧ vertical.Proper ∧ diagonal.Proper))

/-- Check and cache the three actual source and target anchors before transporting the original chord. -/
public def checkChordProfile (steps : Nat) : ChordProfileCheck observed steps :=
  let horizontal := observed.sideAnchor .x steps
  let vertical := observed.sideAnchor .y steps
  let diagonal := observed.diagonalData steps horizontal vertical
  if ready : horizontal.Proper ∧ vertical.Proper ∧ diagonal.Proper then
    .ready ⟨⟨horizontal, ready.1⟩, rfl, ⟨vertical, ready.2.1⟩, rfl, ⟨diagonal, ready.2.2⟩, rfl⟩
  else .unresolved horizontal vertical diagonal rfl rfl rfl ready

namespace ChordProfile

open Interval.Harmonic (between)
open Interval.SplitTransport

variable {observed} {steps : Nat} (profile : ChordProfile observed steps)

/-- Read either actual retained outer-face source and target anchor. -/
private def side : Axis → {a : ChordAnchor // a.Proper}
  | .x => profile.horizontal
  | .y => profile.vertical

/-- The cached anchor is the exact original retained outer-face calculation. -/
private theorem side_readback (axis : Axis) : (profile.side axis).val = observed.sideAnchor axis steps := by
  cases axis
  · exact profile.horizontal_eq
  · exact profile.vertical_eq

/-- The actual supported splits on a ray between its outer face and the common diagonal. -/
public def anchor (axis : Axis) (fraction : Rational) : ChordAnchor :=
  let start := (profile.side axis).val
  let last := profile.diagonal.val
  ⟨between start.lower last.lower fraction,
    between start.sourceRadius last.sourceRadius fraction, between start.targetRadius last.targetRadius fraction,
    between start.upper last.upper fraction⟩

/-- Every ray retains strictly supported source and target splits. -/
public theorem anchor_proper (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    (profile.anchor axis fraction).Proper := by
  have side := (profile.side axis).property
  have diag := profile.diagonal.property
  have high : 0 < (profile.side axis).val.upper := (side.1.trans side.2.1).trans side.2.2.2.1
  have highDiag : 0 < profile.diagonal.val.upper := (diag.1.trans diag.2.1).trans diag.2.2.2.1
  refine ⟨Harmonic.positive side.1 diag.1 within,
    Harmonic.strict side.1 diag.1 side.2.1 diag.2.1 within,
    Harmonic.strict side.1 diag.1 side.2.2.1 diag.2.2.1 within,
    Harmonic.strict (side.1.trans side.2.1) (diag.1.trans diag.2.1) side.2.2.2.1 diag.2.2.2.1 within,
    Harmonic.strict (side.1.trans side.2.2.1) (diag.1.trans diag.2.2.1) side.2.2.2.2.1 diag.2.2.2.2.1 within, ?_⟩
  exact (Harmonic.strict high highDiag side.2.2.2.2.2 diag.2.2.2.2.2 within).trans_eq
    (Harmonic.stationary (by decide +kernel) _)

/-- The original source radius lies on the same midpoint chord in the two original normalized coordinates. -/
public theorem source_equation (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    let h := (observed.sideAnchor .x steps).sourceRadius
    let v := (observed.sideAnchor .y steps).sourceRadius
    let r := (profile.anchor axis fraction).sourceRadius
    match axis with
    | .x => r * h⁻¹ + (fraction * r) * v⁻¹ = 1
    | .y => r * v⁻¹ + (fraction * r) * h⁻¹ = 1 := by
  have h : 0 < (observed.sideAnchor .x steps).sourceRadius :=
    (congrArg ChordAnchor.sourceRadius profile.horizontal_eq) ▸
      profile.horizontal.property.1.trans profile.horizontal.property.2.1
  have v : 0 < (observed.sideAnchor .y steps).sourceRadius :=
    (congrArg ChordAnchor.sourceRadius profile.vertical_eq) ▸
      profile.vertical.property.1.trans profile.vertical.property.2.1
  unfold anchor
  dsimp only
  rw [profile.side_readback, profile.diagonal_eq]
  unfold diagonalAnchor diagonalData
  dsimp only
  cases axis
  · exact Harmonic.chord_equation h v within
  · have symmetric (x y : Rational) : Harmonic.diagonal x y = Harmonic.diagonal y x := by
      unfold Harmonic.diagonal
      apply congrArg (fun p : Rational => p⁻¹)
      ring1
    rw [symmetric]
    exact Harmonic.chord_equation v h within

/-- The refined profile lies on the two literal segments through the retained original root observations. -/
public theorem target_weights (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    let start := (observed.sideAnchor axis steps).targetRadius
    let last := (observed.diagonalAnchor steps).targetRadius
    let r := (profile.anchor axis fraction).targetRadius
    ∃ a b : Rational, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * start + b * last = r ∧ b * last = fraction * r := by
  have first := (profile.side axis).property
  have final := profile.diagonal.property
  have actual := Harmonic.affine_weights (first.1.trans first.2.2.1) (final.1.trans final.2.2.1) within
  dsimp only at actual
  change ∃ a b : Rational, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
    a * (observed.sideAnchor axis steps).targetRadius + b * (observed.diagonalAnchor steps).targetRadius =
      between (profile.side axis).val.targetRadius profile.diagonal.val.targetRadius fraction ∧
        b * (observed.diagonalAnchor steps).targetRadius =
          fraction * between (profile.side axis).val.targetRadius profile.diagonal.val.targetRadius fraction
  rw [← profile.side_readback, ← profile.diagonal_eq]
  exact ⟨_, _, actual.1.1, actual.1.2.1, actual.1.2.2, actual.2.1, actual.2.2⟩

/-- The closed radial support is the same domain for forward and reverse transport. -/
private def span (a : ChordAnchor) (proper : a.Proper) : Bounds :=
  ⟨a.lower, a.upper, (proper.2.1.trans proper.2.2.2.1).le⟩

/-- Rescale the two portions of the original ray, using exactly the same radial band in both directions. -/
private def rescale (a : ChordAnchor) (reverse : Bool) (proper : a.Proper) (radius : Rational) : Rational :=
  if (span a proper).Contains radius then
    if reverse then onBounds (span a proper) a.targetRadius a.sourceRadius radius
    else onBounds (span a proper) a.sourceRadius a.targetRadius radius
  else radius

/-- Transport the original midpoint chord toward the actual sampled nonlinear boundary on the same physical ray. -/
public def move (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1)
    (radius : Rational) : Rational :=
  rescale (profile.anchor axis fraction) false (profile.anchor_proper axis within) radius

/-- Reverse the same supported radial move. -/
public def moveBack (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1)
    (radius : Rational) : Rational :=
  rescale (profile.anchor axis fraction) true (profile.anchor_proper axis within) radius

/-- Containment on the displayed radial band persists in either direction. -/
private theorem rescale_inside (a : ChordAnchor) (proper : a.Proper) {radius : Rational}
    (within : (span a proper).Contains radius) (reverse : Bool) :
    (span a proper).Contains (rescale a reverse proper radius) := by
  unfold rescale
  rw [ite_eq_left within]
  cases reverse
  · exact onBounds_inside _ ⟨proper.2.1, proper.2.2.2.1⟩ ⟨proper.2.2.1, proper.2.2.2.2.1⟩ within
  · exact onBounds_inside _ ⟨proper.2.2.1, proper.2.2.2.2.1⟩ ⟨proper.2.1, proper.2.2.2.1⟩ within

/-- Forward and reverse are exact inverses on every original angular ray. -/
public theorem move_inverse (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1)
    (radius : Rational) :
    profile.moveBack axis within (profile.move axis within radius) = radius ∧
      profile.move axis within (profile.moveBack axis within radius) = radius := by
  let a := profile.anchor axis fraction
  have proper : a.Proper := profile.anchor_proper axis within
  let support := span a proper
  have source : support.lower < a.sourceRadius ∧ a.sourceRadius < support.upper :=
    ⟨proper.2.1, proper.2.2.2.1⟩
  have target : support.lower < a.targetRadius ∧ a.targetRadius < support.upper :=
    ⟨proper.2.2.1, proper.2.2.2.2.1⟩
  change rescale a true proper (rescale a false proper radius) = radius ∧
    rescale a false proper (rescale a true proper radius) = radius
  by_cases inside : support.Contains radius
  · have forward : rescale a false proper radius = onBounds support a.sourceRadius a.targetRadius radius := by
      unfold rescale
      rw [ite_eq_left inside]
      rfl
    have backward : rescale a true proper radius = onBounds support a.targetRadius a.sourceRadius radius := by
      unfold rescale
      rw [ite_eq_left inside]
      rfl
    constructor
    · rw [forward]
      unfold rescale
      rw [ite_eq_left (onBounds_inside support source target inside)]
      exact onBounds_reverse support source target
    · rw [backward]
      unfold rescale
      rw [ite_eq_left (onBounds_inside support target source inside)]
      exact onBounds_reverse support target source
  · have unchanged (reverse : Bool) : rescale a reverse proper radius = radius := by
      unfold rescale
      rw [ite_eq_right inside]
    exact ⟨(congrArg (rescale a true proper) (unchanged false)).trans (unchanged true),
      (congrArg (rescale a false proper) (unchanged true)).trans (unchanged false)⟩

/-- The displayed original chord split is carried to the corresponding nonlinear sample profile. -/
public theorem move_source (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    let a := profile.anchor axis fraction
    profile.move axis within a.sourceRadius = a.targetRadius := by
  let a := profile.anchor axis fraction
  have proper : a.Proper := profile.anchor_proper axis within
  have inside : (span a proper).Contains a.sourceRadius :=
    ⟨proper.2.1.le, proper.2.2.2.1.le⟩
  unfold move rescale
  dsimp only
  rw [ite_eq_left inside]
  exact (onBounds_readback (target := a.targetRadius) (span a proper) ⟨proper.2.1, proper.2.2.2.1⟩).2.2

/-- At angular fraction one the supported data from both sectors is the same actual diagonal anchor. -/
public theorem anchor_diagonal (axis : Axis) :
    profile.anchor axis 1 = observed.diagonalAnchor steps := by
  have side := (profile.side axis).property
  have diag := profile.diagonal.property
  unfold anchor
  dsimp only
  rw [(Harmonic.endpoints side.1 diag.1).2,
    (Harmonic.endpoints (side.1.trans side.2.1) (diag.1.trans diag.2.1)).2,
    (Harmonic.endpoints (side.1.trans side.2.2.1) (diag.1.trans diag.2.2.1)).2,
    (Harmonic.endpoints ((side.1.trans side.2.1).trans side.2.2.2.1)
      ((diag.1.trans diag.2.1).trans diag.2.2.2.1)).2]
  exact profile.diagonal_eq

/-- At angular fraction zero the supported data is exactly the original face's retained port data. -/
public theorem anchor_side (axis : Axis) :
    profile.anchor axis 0 = observed.sideAnchor axis steps := by
  have side := (profile.side axis).property
  have diag := profile.diagonal.property
  unfold anchor
  dsimp only
  rw [(Harmonic.endpoints side.1 diag.1).1,
    (Harmonic.endpoints (side.1.trans side.2.1) (diag.1.trans diag.2.1)).1,
    (Harmonic.endpoints (side.1.trans side.2.2.1) (diag.1.trans diag.2.2.1)).1,
    (Harmonic.endpoints ((side.1.trans side.2.1).trans side.2.2.2.1)
      ((diag.1.trans diag.2.1).trans diag.2.2.2.1)).1]
  exact profile.side_readback axis

/-- Transporting the proof of the same anchor leaves its executable rescaling unchanged. -/
private theorem rescale_congr {first last : ChordAnchor} (same : first = last) (reverse : Bool)
    (firstProper : first.Proper) (lastProper : last.Proper) (radius : Rational) :
    rescale first reverse firstProper radius = rescale last reverse lastProper radius := by
  cases same
  rfl

/-- Both sector maps agree on the identical original diagonal, including the whole radial support. -/
public theorem move_diagonal (within : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1) (radius : Rational) :
    profile.move .x within radius = profile.move .y within radius ∧
      profile.moveBack .x within radius = profile.moveBack .y within radius := by
  have same := (profile.anchor_diagonal .x).trans (profile.anchor_diagonal .y).symm
  exact ⟨rescale_congr same false _ _ radius, rescale_congr same true _ _ radius⟩

/-- The selected original corner and the untouched opposite face remain fixed in both directions. -/
public theorem move_ends (axis : Axis) {fraction : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    profile.move axis within 0 = 0 ∧ profile.move axis within 1 = 1 ∧
      profile.moveBack axis within 0 = 0 ∧ profile.moveBack axis within 1 = 1 := by
  let a := profile.anchor axis fraction
  have proper : a.Proper := profile.anchor_proper axis within
  have near : ¬ (span a proper).Contains 0 := fun inside => proper.1.2 inside.1
  have far : ¬ (span a proper).Contains 1 := fun inside => proper.2.2.2.2.2.2 inside.2
  have first (reverse : Bool) : rescale a reverse proper 0 = 0 := by
    unfold rescale
    rw [ite_eq_right near]
  have last (reverse : Bool) : rescale a reverse proper 1 = 1 := by
    unfold rescale
    rw [ite_eq_right far]
  exact ⟨first false, last false, first true, last true⟩

/-- The endpoint-sector forward maps identify the same original physical diagonal point. -/
public theorem point_diagonal (within : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1) (radius : Rational) :
    observed.turn.sectorPoint .x 1 (profile.move .x within radius) =
      observed.turn.sectorPoint .y 1 (profile.move .y within radius) := by
  rw [observed.turn.sectorPoint_diagonal, observed.turn.sectorPoint_diagonal, (profile.move_diagonal within radius).1]

/-- Each supported move retains the original unit radial domain. -/
public theorem unit_inside (axis : Axis) {fraction radius : Rational}
    (within : 0 ≤ fraction ∧ fraction ≤ 1) (loc : 0 ≤ radius ∧ radius ≤ 1) :
    (0 ≤ profile.move axis within radius ∧ profile.move axis within radius ≤ 1) ∧
      (0 ≤ profile.moveBack axis within radius ∧ profile.moveBack axis within radius ≤ 1) := by
  let a := profile.anchor axis fraction
  have proper : a.Proper := profile.anchor_proper axis within
  let support := span a proper
  change (0 ≤ rescale a false proper radius ∧ rescale a false proper radius ≤ 1) ∧
    (0 ≤ rescale a true proper radius ∧ rescale a true proper radius ≤ 1)
  by_cases inside : support.Contains radius
  · have forward := rescale_inside a proper inside false
    have backward := rescale_inside a proper inside true
    exact ⟨⟨proper.1.le.trans forward.1, forward.2.trans proper.2.2.2.2.2.le⟩,
      ⟨proper.1.le.trans backward.1, backward.2.trans proper.2.2.2.2.2.le⟩⟩
  · unfold rescale
    rw [ite_eq_right inside, ite_eq_right inside]
    exact ⟨loc, loc⟩

/-- The supported rescaling takes each original chord side to its corresponding sampled side. -/
private theorem rescale_sides (a : ChordAnchor) (proper : a.Proper) (radius : Rational) :
    (radius ≤ a.sourceRadius ↔ rescale a false proper radius ≤ a.targetRadius) ∧
      (a.sourceRadius ≤ radius ↔ a.targetRadius ≤ rescale a false proper radius) := by
  unfold rescale
  by_cases inside : (span a proper).Contains radius
  · rw [ite_eq_left inside]
    exact onBounds_sides _ ⟨proper.2.1, proper.2.2.2.1⟩ ⟨proper.2.2.1, proper.2.2.2.2.1⟩
  · rw [ite_eq_right inside]
    by_cases early : radius < a.lower
    · have old := early.trans proper.2.1
      have new := early.trans proper.2.2.1
      exact ⟨⟨fun _ => new.le, fun _ => old.le⟩,
        ⟨fun after => False.elim (old.2 after), fun after => False.elim (new.2 after)⟩⟩
    · have late : a.upper < radius :=
        Arithmetic.lt_of_not_ge_direct fun high => inside ⟨Arithmetic.le_of_not_gt_direct early, high⟩
      have old := proper.2.2.2.1.trans late
      have new := proper.2.2.2.2.1.trans late
      exact ⟨⟨fun before => False.elim (old.2 before), fun before => False.elim (new.2 before)⟩,
        ⟨fun _ => new.le, fun _ => old.le⟩⟩

/-- Each original ray has exact directed mask readback off its retained nonlinear and sampled uncertainty band.

The band is the hull of the same ray's actual original root enclosure
and the target profile radius. The original midpoint chord marks the
same retained side for either admitted corner polarity.
-/
public theorem clip_iff (axis : Axis) {fraction radius : Rational} (within : 0 ≤ fraction ∧ fraction ≤ 1)
    (loc : 0 ≤ radius ∧ radius ≤ 1)
    (clear :
      let t := profile.move axis within radius
      let a := profile.anchor axis fraction
      let root := observed.turn.sectorBracket axis within steps
      t < min a.targetRadius root.interval.lower ∨ max a.targetRadius root.interval.upper < t) :
    let a := profile.anchor axis fraction
    clipValue model (observed.turn.sectorPoint axis fraction (profile.move axis within radius)) ≤ 0 ↔
      if observed.turn.keptCorner then radius ≤ a.sourceRadius else a.sourceRadius ≤ radius := by
  let a := profile.anchor axis fraction
  let t := profile.move axis within radius
  let bracket := observed.turn.sectorBracket axis within steps
  let point := observed.turn.sectorPoint axis fraction t
  have proper : a.Proper := profile.anchor_proper axis within
  have original := observed.turn.sectorBracket_signs axis within (profile.unit_inside axis within loc).1 steps
  have sides : (radius ≤ a.sourceRadius ↔ t ≤ a.targetRadius) ∧ (a.sourceRadius ≤ radius ↔ a.targetRadius ≤ t) :=
    rescale_sides a proper radius
  change t < min a.targetRadius bracket.interval.lower ∨ max a.targetRadius bracket.interval.upper < t at clear
  change clipValue model point ≤ 0 ↔
    if observed.turn.keptCorner then radius ≤ a.sourceRadius else a.sourceRadius ≤ radius
  rcases clear with before | after
  · have old := before.trans_le (Basic.min_le_left _ _)
    have neg := original.1 (before.trans_le (Basic.min_le_right _ _))
    have located := sides.1.mpr old.le
    have other : ¬ a.sourceRadius ≤ radius := fun onRight => old.2 (sides.2.mp onRight)
    cases kept : observed.turn.keptCorner
    · change orientedValue observed.turn.keptCorner (clipValue model point) < 0 at neg
      rw [kept] at neg
      change -(clipValue model point) < 0 at neg
      have pos := Arithmetic.neg_lt_neg_direct neg
      rw [neg_zero, neg_neg] at pos
      exact ⟨fun n => False.elim (pos.2 n), fun right => False.elim (other right)⟩
    · change orientedValue observed.turn.keptCorner (clipValue model point) < 0 at neg
      rw [kept] at neg
      exact ⟨fun _ => located, fun _ => neg.le⟩
  · have old := (Basic.le_max_left _ _).trans_lt after
    have pos := original.2 ((Basic.le_max_right _ _).trans_lt after)
    have located := sides.2.mpr old.le
    have other : ¬ radius ≤ a.sourceRadius := fun onLeft => old.2 (sides.1.mp onLeft)
    cases kept : observed.turn.keptCorner
    · change 0 < orientedValue observed.turn.keptCorner (clipValue model point) at pos
      rw [kept] at pos
      change 0 < -(clipValue model point) at pos
      have neg := Arithmetic.neg_lt_neg_direct pos
      rw [neg_zero, neg_neg] at neg
      exact ⟨fun _ => located, fun _ => neg.le⟩
    · change 0 < orientedValue observed.turn.keptCorner (clipValue model point) at pos
      rw [kept] at pos
      exact ⟨fun n => False.elim (pos.2 n), fun left => False.elim (other left)⟩

/-- A supported scalar rescaling commutes with its exact physical supported port map. -/
private theorem aligns_face {box : Box} {pivot : Axis} (direction : TurnDirection model box pivot)
    (kept : Bool) (port : ContactPort model box) (steps : Nat)
    (properLeaf : (axisSpan pivot box).lower < (axisSpan pivot box).upper)
    (physical : port.bracket.interval.Refines (axisSpan pivot box))
    (proper : (portAnchor port (outwardParameter direction kept) steps).Proper) (radius : Rational) :
    outward direction kept (rescale (portAnchor port (outwardParameter direction kept) steps) false proper radius) =
      port.lift steps (outward direction kept radius) := by
  let a := portAnchor port (outwardParameter direction kept) steps
  let support := span a proper
  let band := port.bracket.interval
  let origin := direction.corner kept
  let slope := direction.corner (!kept) - origin
  let affine := fun r => origin + slope * r
  let n := outwardParameter direction kept
  let before := rootMidpoint band
  let after := rootMidpoint (port.refinedBracket steps).interval
  have known : ∀ r : Rational, outward direction kept r = affine r := outward_affine direction kept
  have recover {position : Rational} (inside : band.Contains position) : affine (n position) = position :=
    (known _).symm.trans ((outwardParameter_readback direction kept
      ⟨physical.1.trans inside.1, inside.2.trans physical.2⟩).2)
  have recoveredLow := recover (position := band.lower) ⟨le_rfl, band.valid⟩
  have recoveredHigh := recover (position := band.upper) ⟨band.valid, le_rfl⟩
  have recoveredFrom := recover (position := before) ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have depthInside := port.refinedBracket_within steps
  have recoveredTo := recover (position := after)
    ⟨depthInside.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans depthInside.2⟩
  have opposite : direction.cornerUpper (!kept) = !direction.cornerUpper kept := by
    unfold TurnDirection.cornerUpper
    cases kept <;> cases direction.rising <;> rfl
  have different : origin < direction.corner (!kept) ∨ direction.corner (!kept) < origin := by
    unfold origin TurnDirection.corner
    rw [opposite]
    cases direction.cornerUpper kept
    · exact .inl properLeaf
    · exact .inr properLeaf
  have old : support.lower < a.sourceRadius ∧ a.sourceRadius < support.upper :=
    ⟨proper.2.1, proper.2.2.2.1⟩
  have boundary (r : Rational) :
      port.lift steps r = if band.Contains r then onBounds band before after r else r := by
    unfold ContactPort.lift ContactPort.onBand
    rfl
  have agree (test : band.Contains (affine radius) ↔ support.Contains radius)
      (mapped : onBounds band (affine a.sourceRadius) (affine a.targetRadius) (affine radius) =
        affine (onBounds support a.sourceRadius a.targetRadius radius)) :
      affine (rescale a false proper radius) = port.lift steps (affine radius) := by
    rw [boundary]
    unfold rescale
    by_cases inside : support.Contains radius
    · rw [ite_eq_left inside, ite_eq_left (test.mpr inside)]
      change affine (onBounds support a.sourceRadius a.targetRadius radius) = onBounds band before after (affine radius)
      exact mapped.symm.trans (congrArg₂ (fun first last => onBounds band first last (affine radius))
        recoveredFrom recoveredTo)
    · rw [ite_eq_right inside, ite_eq_right (fun actual => inside (test.mp actual))]
  rw [known, known]
  rcases different with forward | reverse
  · have positive : 0 < slope := Arithmetic.sub_pos_direct forward
    have order : n band.lower ≤ n band.upper :=
      (affine_le (start := origin) positive).mp ((recoveredLow.trans_le band.valid).trans_eq recoveredHigh.symm)
    have lo : band.lower = affine support.lower := by
      change band.lower = affine (min (n band.lower) (n band.upper))
      rw [Basic.min_eq_left order, recoveredLow]
    have hi : band.upper = affine support.upper := by
      change band.upper = affine (max (n band.lower) (n band.upper))
      rw [Basic.max_eq_right order, recoveredHigh]
    apply agree
    · unfold Bounds.Contains
      rw [lo, hi]
      exact ⟨fun measured => ⟨(affine_le positive).mp measured.1, (affine_le positive).mp measured.2⟩,
        fun measured => ⟨(affine_le positive).mpr measured.1, (affine_le positive).mpr measured.2⟩⟩
    · exact onBounds_affine support band origin slope positive lo hi _ _ _
  · have negative : slope < 0 := Arithmetic.sub_neg_direct reverse
    have order : n band.upper ≤ n band.lower :=
      (affine_le_reverse (start := origin) negative).mp ((recoveredLow.trans_le band.valid).trans_eq recoveredHigh.symm)
    have lo : band.lower = affine support.upper := by
      change band.lower = affine (max (n band.lower) (n band.upper))
      rw [Basic.max_eq_left order, recoveredLow]
    have hi : band.upper = affine support.lower := by
      change band.upper = affine (min (n band.lower) (n band.upper))
      rw [Basic.min_eq_right order, recoveredHigh]
    apply agree
    · unfold Bounds.Contains
      rw [lo, hi]
      exact ⟨fun measured => ⟨(affine_le_reverse negative).mp measured.2, (affine_le_reverse negative).mp measured.1⟩,
        fun measured => ⟨(affine_le_reverse negative).mpr measured.2, (affine_le_reverse negative).mpr measured.1⟩⟩
    · exact onBounds_affine_reverse support band origin slope negative lo hi old

/-- On each crossed original face, the endpoint sector lift agrees pointwise with the existing keyed port lift. -/
public theorem move_face (axis : Axis) (within : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) (radius : Rational) :
    let port := observed.sidePort axis
    observed.turn.sectorPoint axis 0 (profile.move axis within radius) =
      port.point (port.lift steps (axis.read (observed.turn.sectorPoint axis 0 radius))) := by
  have a := profile.anchor_side axis
  have use (proper : (observed.sideAnchor axis steps).Proper) :
      profile.move axis within radius = rescale (observed.sideAnchor axis steps) false proper radius :=
    rescale_congr a false _ proper radius
  dsimp only
  rw [observed.turn.sectorPoint_side, observed.turn.sectorPoint_side]
  cases axis
  · have normal : (observed.sideAnchor .x steps).Proper := (profile.anchor_side .x) ▸ profile.anchor_proper .x within
    have located : (observed.sidePort .x).bracket.interval.Refines (axisSpan .x cell.sample.box) := by
      unfold sidePort
      dsimp only
      rw [observed.horizontal_eq]
      exact observed.turn.bracket_within .x depth
    rw [use normal]
    exact congrArg (observed.sidePort .x).point
      (aligns_face observed.turn.horizontal observed.turn.keptCorner (observed.sidePort .x) steps
        observed.turn.proper.1 located normal radius)
  · have normal : (observed.sideAnchor .y steps).Proper := (profile.anchor_side .y) ▸ profile.anchor_proper .y within
    have located : (observed.sidePort .y).bracket.interval.Refines (axisSpan .y cell.sample.box) := by
      unfold sidePort
      dsimp only
      rw [observed.vertical_eq]
      exact observed.turn.bracket_within .y depth
    rw [use normal]
    exact congrArg (observed.sidePort .y).point
      (aligns_face observed.turn.vertical observed.turn.keptCorner (observed.sidePort .y) steps
        observed.turn.proper.2 located normal radius)

/-- The forward transport reads the moved physical point on the same actual original ray. -/
public def forward {point : Canonical} (coordinate : SectorCoordinates observed.turn point) : Canonical :=
  observed.turn.sectorPoint coordinate.full coordinate.fraction
    (profile.move coordinate.full coordinate.fractionInside coordinate.time)

/-- The reverse transport reads the inverse physical point on the same actual original ray. -/
public def backward {point : Canonical} (coordinate : SectorCoordinates observed.turn point) : Canonical :=
  observed.turn.sectorPoint coordinate.full coordinate.fraction
    (profile.moveBack coordinate.full coordinate.fractionInside coordinate.time)

/-- Retain the original sector and angular parameter as the exact coordinate of the transported point. -/
public def forwardCoordinates {point : Canonical} (coordinate : SectorCoordinates observed.turn point) :
    SectorCoordinates observed.turn (profile.forward coordinate) :=
  ⟨coordinate.full, coordinate.fraction, profile.move coordinate.full coordinate.fractionInside coordinate.time,
    coordinate.fractionInside, (profile.unit_inside coordinate.full coordinate.fractionInside coordinate.timeInside).1,
    rfl⟩

/-- Retain the same original sector and angle during reverse transport. -/
public def backwardCoordinates {point : Canonical} (coordinate : SectorCoordinates observed.turn point) :
    SectorCoordinates observed.turn (profile.backward coordinate) :=
  ⟨coordinate.full, coordinate.fraction, profile.moveBack coordinate.full coordinate.fractionInside coordinate.time,
    coordinate.fractionInside, (profile.unit_inside coordinate.full coordinate.fractionInside coordinate.timeInside).2,
    rfl⟩

/-- Both transports restore the same original physical point through the retained original coordinate. -/
public theorem point_inverse {point : Canonical} (coordinate : SectorCoordinates observed.turn point) :
    profile.backward (profile.forwardCoordinates coordinate) = point ∧
      profile.forward (profile.backwardCoordinates coordinate) = point := by
  have scalar := profile.move_inverse coordinate.full coordinate.fractionInside coordinate.time
  exact ⟨(congrArg (observed.turn.sectorPoint coordinate.full coordinate.fraction) scalar.1).trans coordinate.readback,
    (congrArg (observed.turn.sectorPoint coordinate.full coordinate.fraction) scalar.2).trans coordinate.readback⟩

end ChordProfile

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth
