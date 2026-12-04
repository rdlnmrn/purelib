module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
public import Purelib.Data.Rat.Geometric.Depth
public import Purelib.Data.Rat.Grid.CentralThird
public import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Radius
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs.Radius
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
public import Mathlib.Algebra.Field.Defs
import Mathlib.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Whole-path half-plane resolution from original clearance

The original positive clearance gives a finite signed-chain resolution
radius. Central-third subdivision retains each actual scanner certificate,
strict whole-cell half-plane and common parameter rather than discarding
that geometric path data into an endpoint phase formula.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Resolution

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Grid
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Events.Resolution.Basic (CauchyEventResolution)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- A sufficiently narrow subinterval is resolved by the finite event
scanner and therefore has its original strict half-plane resolution.

The supplied refinement and strict width bound control the retained sample radius. The finite event scanner supplies the
retained resolution on the same two interval endpoints. -/
@[expose] public def ofRefinedWidth
    {edge : PolynomialEdge}
    {root interval : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower <
      min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap)) :
    Resolution edge interval := by
  have radius : Data.Rat.Interval.Radius.sampleRadiusSq interval interval.lower <
      Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap :=
    Data.Rat.Interval.Radius.Partition.radius_lt_of_width_lt proper widthSmall
  exact Resolution.cell
    (Dense.Rational.CauchyIndex.Events.Resolution.cauchyEventResolutionOfRefinedRadiusSq clearance.swap refines radius)

/-- Retain the actual strict half-plane resolutions at a supplied central-third subdivision depth.

The supplied depth bounds the geometric contraction of the original width. Each successor retains the original
central-third cut and retains its left and right resolutions at that same original path parameter. -/
@[expose] public def atDepth
    {edge : PolynomialEdge} {root : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (fuel : Nat) (interval : Data.Rat.Interval.Bounds)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (sufficient : (2 / 3 : Fraction.Rational) ^ fuel *
      (interval.upper - interval.lower) <
        min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap)) :
    Resolution edge interval := open Purelib.Algebra.Field
      in by
  induction fuel generalizing interval with
  | zero =>
      exact ofRefinedWidth clearance refines proper
        (by
            simpa only [pow_zero, Fraction.Field.one_mul]
              using sufficient)
  | succ fuel inductionHypothesis =>
      let cut := CentralThird.centralLower
        interval.lower interval.upper
      have bounds := CentralThird.centralBounds proper
      have cutLower : interval.lower < cut := by
        simpa only [cut] using bounds.1
      have cutUpper : cut < interval.upper := by
        exact (by simpa only [cut] using bounds.2.1.trans bounds.2.2)
      let leftInterval : Data.Rat.Interval.Bounds :=
        { lower := interval.lower
          upper := cut
          valid := cutLower.le }
      let rightInterval : Data.Rat.Interval.Bounds :=
        { lower := cut
          upper := interval.upper
          valid := cutUpper.le }
      have leftRefines : leftInterval.Refines root :=
        ⟨refines.1, cutUpper.le.trans refines.2⟩
      have rightRefines : rightInterval.Refines root :=
        ⟨refines.1.trans cutLower.le, refines.2⟩
      have widthPositive : 0 < interval.upper - interval.lower :=
        Arithmetic.sub_pos_direct proper
      have leftContraction :
          leftInterval.upper - leftInterval.lower ≤
            (2 / 3 : Fraction.Rational) *
              (interval.upper - interval.lower) := by
        dsimp only [leftInterval, cut]
        simp only [CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq,
          Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct
            (show (1 / 3 : Fraction.Rational) ≤ 2 / 3 by decide)
            widthPositive.le
        calc
          interval.lower + (interval.upper - interval.lower) / 3 -
                interval.lower =
              (1 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := by
            rw [ExplicitField.div_eq_mul_inv,
              ExplicitField.div_eq_mul_inv]
            ring1
          _ ≤ (2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := scaled
      have rightContraction :
          rightInterval.upper - rightInterval.lower =
            (2 / 3 : Fraction.Rational) *
              (interval.upper - interval.lower) := by
        dsimp only [rightInterval, cut]
        simp only [CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq,
          Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled : (3 : Fraction.Rational) *
            ((interval.upper - interval.lower) / 3) =
              interval.upper - interval.lower := by
          rw [Fraction.Field.mul_comm]
          exact Fraction.Field.div_mul_cancel_of_ne
            (interval.upper - interval.lower) 3 (by decide)
        rw [CentralThird.sub_add_eq_twice_of_three_mul
          interval.lower interval.upper
          ((interval.upper - interval.lower) / 3) scaled]
        rw [ExplicitField.div_eq_mul_inv,
          ExplicitField.div_eq_mul_inv]
        ring1
      have powerNonnegative : 0 ≤ (2 / 3 : Fraction.Rational) ^ fuel :=
        Arithmetic.pow_nonneg_direct (by decide) fuel
      have leftSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
          (leftInterval.upper - leftInterval.lower) <
            min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap) := by
        calc
          (2 / 3 : Fraction.Rational) ^ fuel *
              (leftInterval.upper - leftInterval.lower) ≤
              (2 / 3 : Fraction.Rational) ^ fuel *
                ((2 / 3 : Fraction.Rational) *
                  (interval.upper - interval.lower)) :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct
              leftContraction powerNonnegative
          _ = (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
              (interval.upper - interval.lower) := by
            rw [pow_succ]
            ring1
          _ < min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap) :=
            sufficient
      have rightSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
          (rightInterval.upper - rightInterval.lower) <
            min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap) := by
        rw [rightContraction]
        calc
          (2 / 3 : Fraction.Rational) ^ fuel *
              ((2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower)) =
              (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
                (interval.upper - interval.lower) := by
            rw [pow_succ]
            ring1
          _ < min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap) :=
            sufficient
      exact .split cut cutLower cutUpper
        (inductionHypothesis leftInterval leftRefines cutLower leftSufficient)
        (inductionHypothesis rightInterval rightRefines cutUpper rightSufficient)

/-- Construct the original whole-path resolution from its explicit positive clearance certificate.

The positive signed-chain radius determines a retained target width and geometric depth. Applying the same depth-indexed
subdivision yields a retained resolution for the original proper interval. -/
@[expose] public def ofClearance
    {edge : PolynomialEdge} {root : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (proper : root.lower < root.upper) :
    Resolution edge root := open Purelib.Algebra.Field in by
  let leafWidth := min 1
    (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap)
  have leafWidthPositive : 0 < leafWidth :=
    Fraction.Order.Basic.lt_min (by decide)
      (Radius.signedChainResolutionRadiusSq_pos edge.imagPart edge.realPart clearance.swap)
  let depth := Data.Rat.Geometric.Depth.geometricDepth
    (root.upper - root.lower) (leafWidth / 2)
  have geometric : (2 / 3 : Fraction.Rational) ^ depth *
      (root.upper - root.lower) ≤ leafWidth / 2 := by
    simpa only [depth] using Data.Rat.Geometric.Depth.geometricDepth_sufficient
      (width := root.upper - root.lower) (epsilon := leafWidth / 2)
      (Arithmetic.sub_pos_direct proper).le
      (Fraction.Order.Field.div_pos_direct leafWidthPositive (by decide))
  have halfBelow : leafWidth / 2 < leafWidth := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Fraction.Rational) < 1 by decide) leafWidthPositive
    rw [ExplicitField.div_eq_mul_inv]
    have halfInverse : (2 : Fraction.Rational)⁻¹ = 1 / 2 := by
      rw [ExplicitField.div_eq_mul_inv]
      exact (Fraction.Field.one_mul _).symm
    rw [halfInverse]
    simpa only [Fraction.Field.mul_comm,
      Fraction.Field.one_mul] using scaled
  exact atDepth clearance depth root ⟨le_rfl, le_rfl⟩ proper
    (by simpa only [leafWidth] using geometric.trans_lt halfBelow)

/-- Retain successful event scans before subdividing unresolved cells to the supplied depth.

Each successful branch stores the actual original scanner certificate.
Unresolved cells retain their original central-third cut and both child
resolutions. At depth zero the same restricted clearance supplies the
existing total resolution, so an unsuccessful finite attempt proves no
obstruction and discards no successful child resolution.
-/
@[expose] def scanAtDepth (fuel : Nat)
    {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper) : Resolution edge interval :=
  match Events.Prepare.cauchyEventResolution?
      edge.realPart edge.imagPart interval with
  | some certificate => .cell certificate
  | none =>
      match fuel with
      | 0 => ofClearance clearance proper
      | fuel + 1 => by
          let cut := CentralThird.centralLower interval.lower interval.upper
          have bounds := CentralThird.centralBounds proper
          have afterStart : interval.lower < cut := bounds.1
          have beforeStop : cut < interval.upper := bounds.2.1.trans bounds.2.2
          let leftInterval : Data.Rat.Interval.Bounds := ⟨interval.lower, cut, afterStart.le⟩
          let rightInterval : Data.Rat.Interval.Bounds := ⟨cut, interval.upper, beforeStop.le⟩
          have leftRefines : leftInterval.Refines interval :=
            ⟨Fraction.Order.Basic.le_refl _, beforeStop.le⟩
          have rightRefines : rightInterval.Refines interval :=
            ⟨afterStart.le, Fraction.Order.Basic.le_refl _⟩
          exact .split cut afterStart beforeStop
            (scanAtDepth fuel (clearance.restrict leftRefines) afterStart)
            (scanAtDepth fuel (clearance.restrict rightRefines) beforeStop)
termination_by structural fuel

/-- A successful event scan is adopted as the exact original whole-cell certificate at every supplied depth. -/
theorem scanAtDepth_of_resolved (fuel : Nat)
    {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper)
    (certificate : CauchyEventResolution
      edge.realPart edge.imagPart interval)
    (resolved : Events.Prepare.cauchyEventResolution?
      edge.realPart edge.imagPart interval = some certificate) :
    scanAtDepth fuel clearance proper = .cell certificate := by
  rewrite [scanAtDepth.eq_def, resolved]
  rfl

/-- An unresolved depth-zero attempt uses the existing total construction with the same original clearance. -/
theorem scanAtDepth_zero_of_unresolved
    {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper)
    (unresolved : Events.Prepare.cauchyEventResolution?
      edge.realPart edge.imagPart interval = none) :
    scanAtDepth 0 clearance proper = ofClearance clearance proper := by
  rewrite [scanAtDepth, unresolved]
  rfl

/-- Independently scan the original cleared path, retaining early successes before the clearance-derived depth.

The same positive signed-chain radius determines the finite refinement
depth. Successful original event certificates stop their own branch;
only unresolved cells are subdivided or use the existing total fallback.
No desired winding or endpoint phase enters the procedure.
-/
@[expose] def scan
    {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper) : Resolution edge interval :=
  let leafWidth := min 1 (Radius.signedChainResolutionRadiusSq edge.imagPart edge.realPart clearance.swap)
  let depth := Data.Rat.Geometric.Depth.geometricDepth
    (interval.upper - interval.lower) (leafWidth / 2)
  scanAtDepth depth clearance proper

section Leaves

open Purelib.Data.List

set_option genInjectivity false in
/-- The retained certificate of one original resolved cell.

An event payload keeps the scanner certificate itself. A geometric payload
keeps the actual strict half-plane and its proved original raw-index formula.
-/
inductive LeafPayload (edge : PolynomialEdge) (interval : Data.Rat.Interval.Bounds) where
  /-- The original scanner's whole-cell certificate. -/
  | event (certificate : CauchyEventResolution edge.realPart edge.imagPart interval)
  /-- The original geometric half-plane and its raw-index proof. -/
  | geometric (cell : HalfPlane edge interval)
      (raw : Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
        quarterPhase edge interval.upper - quarterPhase edge interval.lower + 4 * cell.crossings)

constructive_injectivity LeafPayload

namespace LeafPayload

/-- Read the original strict half-plane of this resolved cell. -/
@[expose] def halfPlane {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (payload : LeafPayload edge interval) : HalfPlane edge interval :=
  match payload with
  | .event certificate => Winding.halfPlane certificate
  | .geometric geometry _ => geometry

/-- Reconstruct the same single-cell resolution from its retained payload. -/
@[expose] def toResolution {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (payload : LeafPayload edge interval) : Resolution edge interval :=
  match payload with
  | .event certificate => .cell certificate
  | .geometric geometry raw => .geometric geometry raw

end LeafPayload

/-- One original resolved leaf retains its actual bounds and certified cell payload. -/
abbrev Leaf (edge : PolynomialEdge) :=
  (interval : Data.Rat.Interval.Bounds) × LeafPayload edge interval

namespace Leaf

/-- Read the same certified half-plane as its original cover-leaf view. -/
@[expose] def coverLeaf {edge : PolynomialEdge} (leaf : Leaf edge) : Cover.Leaf edge :=
  ⟨leaf.1, leaf.2.halfPlane⟩

end Leaf

/-- Materialize the original ordered resolved leaves without rerunning any event scanner.

The supplied root endpoints and retained split cuts materialize the bounds
once. Each original certified whole-cell payload and both child pointers
remain retained inputs. No original constructor interval-pointer reuse is
asserted by this bound-indexed structural reader.
-/
def leaves {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (resolution : Resolution edge interval) : List (Leaf edge) :=
  match resolution with
  | .cell certificate => [⟨interval, .event certificate⟩]
  | .geometric geometry raw => [⟨interval, .geometric geometry raw⟩]
  | .split _ _ _ left right => leaves left ++ leaves right

/-- The original resolved cell retains its same whole-cell certificate in the displayed leaf. -/
theorem leaves_cell {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (certificate : CauchyEventResolution edge.realPart edge.imagPart interval) :
    leaves (.cell certificate) = [⟨interval, .event certificate⟩] := Eq.trans rfl rfl

/-- A geometric cell retains its same whole-cell half-plane and raw proof in the displayed leaf. -/
theorem leaves_geometric {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (cell : HalfPlane edge interval)
    (raw : Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
      quarterPhase edge interval.upper - quarterPhase edge interval.lower + 4 * cell.crossings) :
    leaves (.geometric cell raw) = [⟨interval, .geometric cell raw⟩] := Eq.trans rfl rfl

/-- The original resolved split retains the left occurrences before the same right occurrences. -/
theorem leaves_split {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (cut : Fraction.Rational) (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
    (left : Resolution edge ⟨interval.lower, cut, afterStart.le⟩)
    (right : Resolution edge ⟨cut, interval.upper, beforeStop.le⟩) :
    leaves (.split cut afterStart beforeStop left right) = left.leaves ++ right.leaves := Eq.trans rfl rfl

/-- The same resolved occurrence inventory gives exactly the original cover's ordered half-plane leaves.

The two views preserve each actual cell's original strict-sign payload and
the same split order. Their bounds are the same supplied root endpoints and
retained cuts; no successful event or sign checker is rerun.
-/
theorem leaves_cover {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (resolution : Resolution edge interval) : resolution.leaves.map Leaf.coverLeaf = resolution.cover.leaves := by
  induction resolution with
  | cell certificate =>
      rewrite [leaves_cell]
      change _ = (Cover.cell (halfPlane certificate)).leaves
      rewrite [Cover.leaves_cell]
      rfl
  | geometric cell raw =>
      rewrite [leaves_geometric]
      change _ = (Cover.cell cell).leaves
      rewrite [Cover.leaves_cell]
      rfl
  | split cut afterStart beforeStop left right leftIH rightIH =>
      rewrite [leaves_split, Map.map_append, leftIH, rightIH]
      dsimp only [cover]
      exact (Cover.leaves_split _ _ _ _ _).symm

/-- Every actual resolved leaf of a proper original interval has its genuine strict endpoint ordering. -/
theorem leaves_proper {edge : PolynomialEdge} {interval : Data.Rat.Interval.Bounds}
    (resolution : Resolution edge interval) (proper : interval.lower < interval.upper) :
    ∀ leaf ∈ resolution.leaves, leaf.1.lower < leaf.1.upper := by
  induction resolution with
  | @cell interval certificate =>
      intro leaf member
      rewrite [leaves_cell] at member
      have same : leaf = ⟨interval, .event certificate⟩ :=
        (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      cases same
      exact proper
  | @geometric interval cell raw =>
      intro leaf member
      rewrite [leaves_geometric] at member
      have same : leaf = ⟨interval, .geometric cell raw⟩ :=
        (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      cases same
      exact proper
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      intro leaf member
      rewrite [leaves_split] at member
      rcases Membership.mem_append.mp member with first | last
      · exact leftIH afterStart leaf first
      · exact rightIH beforeStop leaf last

end Leaves

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Resolution
