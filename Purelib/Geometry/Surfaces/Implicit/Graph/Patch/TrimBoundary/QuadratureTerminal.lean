module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Quadrature
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Rate
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # A terminal clock allowance for the original retained trim quadrature -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {slopes : Slopes patch trim}
variable {request : ReadingRequest patch trim} {firstClock : Bool} {solve : Bounds}
  {direction : SolveDirection patch trim firstClock}

/-- A strict sign of the same original rational interval has a unique orientation. -/
private theorem sameSign {range : Bounds} (first last : StrictSign range) : first = last := by
  cases first <;> cases last
  · rfl
  · rename_i positive negative
    exact ((positive.trans_le range.valid).trans negative).2 le_rfl |>.elim
  · rename_i negative positive
    exact ((positive.trans_le range.valid).trans negative).2 le_rfl |>.elim
  · rfl

/-- Compute both magnitude ceilings once from the shared original polynomial jets and solve sign. -/
public def SolveDirection.prepareRates (direction : SolveDirection patch trim firstClock)
    (request : ReadingRequest patch trim) :
    RateBounds patch direction.secants request.graphJet request.trimJet firstClock direction.signed :=
  RateBounds.ofJets patch direction.secants request.graphJet request.trimJet firstClock direction.signed

/-- Identical original secants and clocks give identical rate ceilings. -/
private theorem rateBounds_read (request : ReadingRequest patch trim)
    {left right : SecantRanges trim box} {before after : Bool}
    (secants : left = right) (clock : before = after)
    (first : StrictSign (patch.trimSlopeRange left (solvingAxis normal before)))
    (last : StrictSign (patch.trimSlopeRange right (solvingAxis normal after))) :
    let old := RateBounds.ofJets patch left request.graphJet request.trimJet before first
    let new := RateBounds.ofJets patch right request.graphJet request.trimJet after last
    old.geodesic = new.geodesic ∧ old.connection = new.connection := by
  cases secants
  cases clock
  cases sameSign first last
  exact ⟨rfl, rfl⟩

namespace Sample

variable {time : Rational} {inside : (box.axis (clockAxis normal firstClock)).Contains time}

/-- Both cached signed terms obey the rate ceilings for this original chart and clock. -/
public theorem terms_le (sample : Sample direction request solve time inside) :
    let rates := direction.prepareRates request
    Fraction.abs sample.terms.geodesic ≤ rates.geodesic ∧
      Fraction.abs sample.terms.connection ≤ rates.connection := by
  let frame := direction.clockSlice time inside
  let sign := frame.solvingAxis_eq.symm ▸ frame.orientation
  let observedRates := RateBounds.ofJets patch frame.ranges request.graphJet request.trimJet frame.boundaryClock sign
  let tag := sample.retained.first
  have bounded := observedRates.rates_le tag.point tag.point_inside request.period frame.boundaryForward
  have readback := rateBounds_read request (direction.clockSlice_ranges time inside)
    (direction.clockSlice_clock time inside) sign direction.signed
  dsimp only
  rw [sample.geodesic_eq, sample.connection_eq, tag.differential_read]
  exact ⟨bounded.1.trans_eq readback.1, bounded.2.trans_eq readback.2⟩

end Sample

/-- A nonnegative cell mass and an already bounded tail give the corresponding weighted sum bound. -/
private theorem weighted_cons_le {weight head tail width ceiling : Rational} (nonnegative : 0 ≤ weight)
    (first : Fraction.abs head ≤ ceiling) (last : Fraction.abs tail ≤ width * ceiling) :
    Fraction.abs (weight * head + tail) ≤ (weight + width) * ceiling := by
  have paid : Fraction.abs (weight * head) ≤ weight * ceiling := by
    rw [abs_mul_direct, abs_of_nonnegative nonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct first nonnegative
  exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct paid last).trans_eq (by ring1))

namespace Reading

/-- Weight the actual signed totals by the full length of the same retained original clock cells. -/
public theorem totals_le {cells : List ClockCell} (reading : Reading direction request solve cells)
    {total : TurningTerms} (success : reading.totals = some total)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish) :
    let rates := direction.prepareRates request
    Fraction.abs total.geodesic ≤ ClockCell.lengthSum cells * rates.geodesic ∧
      Fraction.abs total.connection ≤ ClockCell.lengthSum cells * rates.connection := by
  induction reading generalizing total with
  | done =>
    rw [totals_done] at success
    cases success
    change Fraction.abs ((0 : Rational) + 0) ≤ 0 * _ ∧ Fraction.abs (0 : Rational) ≤ 0 * _
    rw [Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
    exact ⟨by decide +kernel, by decide +kernel⟩
  | stopped failure =>
    rw [totals_stopped failure] at success
    cases success
  | @next cell tail inside sample rest ih =>
    rw [totals_next] at success
    cases known : rest.totals with
    | none =>
      rw [known] at success
      cases success
    | some saved =>
      rw [known] at success
      cases success
      have lower := sample.terms_le
      have upper := ih known (fun next member => ordered next (List.mem_cons_of_mem _ member))
      have nonnegative := Arithmetic.sub_nonneg_direct (ordered cell List.mem_cons_self)
      have single (value : Rational) : ClockCell.taggedReading [cell] (fun _ => value) = cell.signedLength * value := by
        change cell.signedLength * value + 0 = cell.signedLength * value
        ring1
      change _ ≤ (cell.signedLength + ClockCell.lengthSum tail) * _ ∧
        _ ≤ (cell.signedLength + ClockCell.lengthSum tail) * _
      constructor
      · rw [TurningTerms.geodesic, single, single]
        change Fraction.abs (cell.signedLength * sample.terms.angular + saved.angular +
          (cell.signedLength * sample.terms.connection + saved.connection)) ≤ _
        rw [show cell.signedLength * sample.terms.angular + saved.angular +
          (cell.signedLength * sample.terms.connection + saved.connection) =
            cell.signedLength * sample.terms.geodesic + saved.geodesic by
          unfold TurningTerms.geodesic
          ring1]
        exact weighted_cons_le nonnegative lower.1 upper.1
      · change Fraction.abs (ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) +
          saved.connection) ≤ _
        rw [single]
        exact weighted_cons_le nonnegative lower.2 upper.2

/-- A completed original reading within a bracket pays its signed totals using the bracket's width. -/
public theorem totals_le_within (span exit : Bounds) (inside : span.Refines exit)
    (reading : Reading direction request solve (ClockCell.dyadic span request.clockDepth))
    {total : TurningTerms} (success : reading.totals = some total) :
    let rates := direction.prepareRates request
    Fraction.abs total.geodesic ≤ exit.width * rates.geodesic ∧
      Fraction.abs total.connection ≤ exit.width * rates.connection := by
  have paid := reading.totals_le success (ClockCell.dyadic_ordered span request.clockDepth)
  rw [(ClockCell.dyadic_chain span request.clockDepth).lengthSum] at paid
  let rates := direction.prepareRates request
  have width : span.width ≤ exit.width := Arithmetic.sub_le_sub_direct inside.2 inside.1
  exact ⟨paid.1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct width rates.geodesic_nonneg),
    paid.2.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct width rates.connection_nonneg)⟩

end Reading

namespace Adjacent.CentralReading

variable {observed : Observation slopes} {saved : Adjacent observed} {exit : Bounds}
variable {original : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit}

/-- The omitted terminal clock width pays both signed contributions with the original rate ceilings. -/
public def terminalAllowance (_central : CentralReading saved request firstClock original) : Rational × Rational :=
  let rates := (slopes.forClock firstClock).prepareRates request
  (exit.width * rates.geodesic, exit.width * rates.connection)

/-- Every completed retained quadrature inside the terminal bracket fits the two recorded allowances. -/
public theorem terminalTotals_le (central : CentralReading saved request firstClock original)
    (span : Bounds) (inside : span.Refines exit)
    (terminal : Reading (slopes.forClock firstClock) request solve (ClockCell.dyadic span request.clockDepth))
    {total : TurningTerms} (success : terminal.totals = some total) :
    Fraction.abs total.geodesic ≤ central.terminalAllowance.1 ∧
      Fraction.abs total.connection ≤ central.terminalAllowance.2 := by
  exact terminal.totals_le_within span exit inside success

end Adjacent.CentralReading

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
