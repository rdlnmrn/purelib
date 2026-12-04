module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeWidth
-- The refinement proof reads the exact scaled interval of the retained clock cell.
public import Purelib.Data.Rat.Interval.Arithmetic.IndexedSum
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Data.Rat.Interval.Arithmetic.Width

/-! # Common original tube cells for independently refined signed contact readings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper)
open Interval.Arithmetic (finSum finSum_contains finSum_width)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (Tube checkFiber value pivotSpan point)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

set_option genInjectivity false in
/-- One actual successful original root attempt attached to its fixed original clock tag. -/
public structure ContactFiberSample (time : Rational) (rootDepth : Nat) where
  /-- The exact original signed bracket at this clock. -/
  bracket : Bracket (value piece time) 0
  /-- The original pivot enclosure stays inside the contact leaf. -/
  within : bracket.interval.Refines (pivotSpan piece)
  /-- The actual original checker supplies this very bracket. -/
  checked : checkFiber piece time rootDepth = .bracketed bracket within

/-- At one original clock and depth, two successful retained samples have the same original checked bracket. -/
public theorem ContactFiberSample.same {time : Rational} {rootDepth : Nat}
    (first last : ContactFiberSample piece time rootDepth) : first = last := by
  let bracketOf : ContactPiece.Clock.FiberCheck piece time rootDepth →
      Option (Bracket (value piece time) 0)
    | .bracketed bracket _ => some bracket
    | .unresolved .. => none
  have equal : first.bracket = last.bracket :=
    Option.some.inj (congrArg bracketOf (first.checked.symm.trans last.checked))
  cases first
  cases last
  cases equal
  rfl

/-- Extract a successful sample from an actual retained root attempt. -/
public def contactFiberSample? {time : Rational} {rootDepth : Nat}
    (retained : ContactPiece.Clock.FiberCheck piece time rootDepth)
    (readback : retained = checkFiber piece time rootDepth) : Option (ContactFiberSample piece time rootDepth) :=
  match retained with
  | .bracketed bracket within => some ⟨bracket, within, readback.symm⟩
  | .unresolved .. => none

/-- Original interval indices retain their actual root samples at the selected finite depth. -/
public abbrev ContactDyadicSamples (span : Bounds) (clockDepth rootDepth : Nat) :=
  (index : Fin (2 ^ clockDepth)) →
    ContactFiberSample piece (ClockCell.dyadicCell span clockDepth index).start rootDepth

variable {piece} in
/-- The original physical sample tag is the midpoint of its retained signed root bracket. -/
@[expose] public def ContactFiberSample.midpointTag {time : Rational} {rootDepth : Nat}
    (sample : ContactFiberSample piece time rootDepth) : Canonical :=
  ContactPiece.Clock.point piece time (midpoint sample.bracket.interval)

variable {piece} in
/-- A root tag stays in the original contact leaf on an admitted portion of its clock. -/
public theorem ContactFiberSample.midpointTag_inside {time : Rational} {rootDepth : Nat}
    (sample : ContactFiberSample piece time rootDepth) {clock : piece.Clock}
    (inside : (clock.fullSpan piece).Contains time) :
    cell.sample.box.Contains sample.midpointTag :=
  ContactPiece.Clock.point_inside piece clock inside
    ⟨sample.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans sample.within.2⟩

variable {piece} in
/-- Every exact retained midpoint tag of a contained dyadic span stays in the original contact leaf. -/
public theorem contactDyadicTag_inside {clock : piece.Clock} {span : Bounds}
    (within : span.Refines (clock.fullSpan piece))
    {clockDepth rootDepth : Nat} (samples : ContactDyadicSamples piece span clockDepth rootDepth)
    (index : Fin (2 ^ clockDepth)) : cell.sample.box.Contains (samples index).midpointTag := by
  let part := ClockCell.dyadicPart span clockDepth index
  have inside : (clock.fullSpan piece).Contains (ClockCell.dyadicCell span clockDepth index).start := by
    rw [ClockCell.dyadicCell_eq_part]
    have contained := ClockCell.dyadicPart_refines span clockDepth index
    exact ⟨within.1.trans contained.1, part.valid.trans (contained.2.trans within.2)⟩
  exact (samples index).midpointTag_inside inside

/-- The actual signed geodesic term at the retained finite root tag. -/
@[expose] public def contactSampleTurning (height : Sparse Rational 2) (grid : Quadrature)
    {time : Rational} {rootDepth : Nat}
    (sample : ContactFiberSample piece time rootDepth) : Rational :=
  contactClockTurning height piece grid sample.midpointTag

/-- The signed sum of all original indexed clock weights and their finite root evaluations. -/
@[expose] public def contactDyadicTurning (height : Sparse Rational 2) (grid : Quadrature)
    (span : Bounds)
    (clockDepth rootDepth : Nat) (samples : ContactDyadicSamples piece span clockDepth rootDepth) : Rational :=
  sumFin fun index => (ClockCell.dyadicCell span clockDepth index).signedLength *
    contactSampleTurning piece height grid (samples index)

/-- The complete original central tube grid with its original ordered clock indices. -/
public abbrev ContactCentralTubes (clock : piece.Clock) (clockDepth rootDepth : Nat) :=
  (index : Fin (2 ^ clockDepth)) → Tube piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth

/-- Sum the signed ranges of the actual original central tube cells. -/
public def contactCentralTubeEnclosure (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat) (tubes : ContactCentralTubes piece clock clockDepth rootDepth) : Bounds :=
  finSum fun index => contactTubeCellEnclosure piece height grid clock clockDepth rootDepth index (tubes index)

/-- The common central enclosure is paid by the actual original finite tube allowance. -/
public theorem contactCentralTubeEnclosure_width_le (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (clockDepth rootDepth : Nat)
    (tubes : ContactCentralTubes piece clock clockDepth rootDepth) :
    (contactCentralTubeEnclosure piece height grid clock clockDepth rootDepth tubes).width ≤
      contactTubeCentralAllowance piece height grid clock clockDepth rootDepth := by
  rw [contactCentralTubeEnclosure, finSum_width]
  exact contactTubeCentral_width_le piece height grid clock clockDepth rootDepth tubes

/-- Future samples use the exact original descendant indices of each retained common clock tube. -/
private theorem contactChild_sum_paid (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (base extra rootDepth laterRoot : Nat) (deeper : rootDepth ≤ laterRoot)
    (tubes : ContactCentralTubes piece clock base rootDepth)
    (samples : ContactDyadicSamples piece (clock.span piece) (base + extra) laterRoot) (parent : Fin (2 ^ base)) :
    (contactTubeCellEnclosure piece height grid clock base rootDepth parent (tubes parent)).Contains
      (sumFin fun child =>
        let index := ClockCell.dyadicChildIndex base extra parent child
        (ClockCell.dyadicCell (clock.span piece) (base + extra) index).signedLength *
          contactSampleTurning piece height grid (samples index)) := by
  let span := clock.span piece
  let window := ClockCell.dyadicPart span base parent
  let tube := tubes parent
  let index := ClockCell.dyadicChildIndex base extra parent
  let mass (child : Fin (2 ^ extra)) := (ClockCell.dyadicCell span (base + extra) (index child)).signedLength
  let reading (child : Fin (2 ^ extra)) := contactSampleTurning piece height grid (samples (index child))
  have covers : window.Refines (clock.fullSpan piece) := by
    have refined := ClockCell.dyadicPart_refines span base parent
    exact ⟨refined.1, refined.2.trans piece.exitClock.valid⟩
  let range := (contactTubeTurningRange height grid clock covers tube).val
  have sameMass (child : Fin (2 ^ extra)) : mass child = (ClockCell.dyadicCell window extra child).signedLength := by
    unfold mass index window
    rw [ClockCell.dyadicCell_signedLength, ClockCell.dyadicCell_signedLength, ClockCell.dyadicPart_child]
  have massNonneg (child : Fin (2 ^ extra)) : 0 ≤ mass child := by
    rw [sameMass, ClockCell.dyadicCell_signedLength]
    exact Bounds.width_nonneg _
  have len : sumFin mass = window.width :=
    (sumFin_congr sameMass).trans (ClockCell.sumFin_dyadicLength window extra)
  have inside (child : Fin (2 ^ extra)) : range.Contains (reading child) := by
    let fine := ClockCell.dyadicPart span (base + extra) (index child)
    let time := (ClockCell.dyadicCell span (base + extra) (index child)).start
    have start : time = fine.lower := by
      unfold time fine
      rw [ClockCell.dyadicCell_eq_part]
    have refined := ClockCell.dyadicChild_refines span base extra parent child
    have located : window.Contains time := start.symm ▸ ⟨refined.1, fine.valid.trans refined.2⟩
    let observed := samples (index child)
    have retained := tube.contains_bracket clock covers located deeper observed.bracket observed.within
      observed.checked ⟨Interval.Bisection.lower_le_midpoint _, Interval.Bisection.midpoint_le_upper _⟩
    exact (contactTubeTurningRange height grid clock covers tube).property _ retained
  have first := sumFin_le (fun child => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (inside child).1 (massNonneg child))
  have last := sumFin_le (fun child => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (inside child).2 (massNonneg child))
  rw [sumFin_mul_right, len] at first last
  change (Interval.Arithmetic.scale window.width range).Contains (sumFin fun child => mass child * reading child)
  exact ⟨(Basic.min_le_left _ _).trans first, last.trans (Basic.le_max_right _ _)⟩

/-- An independently refined original signed reading lies in the retained common central enclosure. -/
public theorem contactDyadicTurning_enclosed (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (base extra rootDepth laterRoot : Nat) (deeper : rootDepth ≤ laterRoot)
    (tubes : ContactCentralTubes piece clock base rootDepth)
    (samples : ContactDyadicSamples piece (clock.span piece) (base + extra) laterRoot) :
    (contactCentralTubeEnclosure piece height grid clock base rootDepth tubes).Contains
      (contactDyadicTurning piece height grid (clock.span piece) (base + extra) laterRoot samples) := by
  rw [contactDyadicTurning, ClockCell.sumFin_dyadicChildren]
  exact finSum_contains _ _ (contactChild_sum_paid piece height grid clock base extra rootDepth laterRoot
    deeper tubes samples)

/-- Two independently refined original central schedules agree up to the same retained tube allowance. -/
public theorem contactDyadicTurning_sub_le (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (base extra₁ extra₂ rootDepth firstRoot lastRoot : Nat) (firstDeeper : rootDepth ≤ firstRoot)
    (lastDeeper : rootDepth ≤ lastRoot) (tubes : ContactCentralTubes piece clock base rootDepth)
    (first : ContactDyadicSamples piece (clock.span piece) (base + extra₁) firstRoot)
    (last : ContactDyadicSamples piece (clock.span piece) (base + extra₂) lastRoot) :
    Fraction.abs (contactDyadicTurning piece height grid (clock.span piece) (base + extra₁) firstRoot first -
      contactDyadicTurning piece height grid (clock.span piece) (base + extra₂) lastRoot last) ≤
      contactTubeCentralAllowance piece height grid clock base rootDepth :=
  (Bounds.abs_sub_le_width
    (contactDyadicTurning_enclosed piece height grid clock base extra₁ rootDepth firstRoot firstDeeper tubes first)
    (contactDyadicTurning_enclosed piece height grid clock base extra₂ rootDepth lastRoot lastDeeper tubes last)).trans
    (contactCentralTubeEnclosure_width_le piece height grid clock base rootDepth tubes)

end Purelib.Geometry.Surfaces.Implicit.Graph
