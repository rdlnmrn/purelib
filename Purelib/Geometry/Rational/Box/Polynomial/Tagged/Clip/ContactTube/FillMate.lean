module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Tactic.Ring

/-! # Common kept edge cuts and exact flux cancellation across original leaf mates -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell other : ClipCell model source} {depth otherDepth : Nat}
variable (piece : ContactPiece cell depth) (mate : ContactPiece other otherDepth)

/-- The original selected side retains the kept interval ending at its actual rational port marker. -/
public def portKeptSpan (exit : Bool) : Bounds :=
  let port := piece.port exit
  let span := axisSpan port.axis cell.sample.box
  let crossing := Bisection.midpoint port.bracket.interval
  let within := piece.port_within exit
  if port.rising then ⟨span.lower, crossing, within.1.trans (lower_le_midpoint _)⟩
  else ⟨crossing, span.upper, (midpoint_le_upper _).trans within.2⟩

/-- The actual finite port marker belongs to its retained kept interval in both orientations. -/
public theorem portKeptSpan_marker (exit : Bool) :
    (piece.portKeptSpan exit).Contains (Bisection.midpoint (piece.port exit).bracket.interval) := by
  unfold portKeptSpan
  dsimp only
  split
  · exact ⟨(piece.port_within exit).1.trans (lower_le_midpoint _), le_rfl⟩
  · exact ⟨le_rfl, (midpoint_le_upper _).trans (piece.port_within exit).2⟩

private theorem marker_eq (same : (piece.port true).key = (mate.port false).key) :
    Bisection.midpoint (piece.port true).bracket.interval = Bisection.midpoint (mate.port false).bracket.interval := by
  have lower := congrArg ContactPort.Key.lower same
  have upper := congrArg ContactPort.Key.upper same
  change (piece.port true).bracket.interval.lower = (mate.port false).bracket.interval.lower at lower
  change (piece.port true).bracket.interval.upper = (mate.port false).bracket.interval.upper at upper
  unfold Bisection.midpoint
  rw [lower, upper]

/-- Two exact original mates share the intersection of their kept edge intervals.

The common rational endpoint marker belongs to each original interval.
Taking their intersection handles unequal intervals while retaining each
original side outside the shared cut for further assembly.
-/
public def sharedPortSpan (same : (piece.port true).key = (mate.port false).key) : Bounds :=
  let a := piece.portKeptSpan true
  let b := mate.portKeptSpan false
  let mid := Bisection.midpoint (piece.port true).bracket.interval
  have first : a.Contains mid := piece.portKeptSpan_marker true
  have last : b.Contains mid := by
    unfold mid
    rw [marker_eq piece mate same]
    exact mate.portKeptSpan_marker false
  ⟨max a.lower b.lower, min a.upper b.upper, (Basic.max_le first.1 last.1).trans (Basic.le_min first.2 last.2)⟩

/-- Every point of the matched edge interval lies in both original kept edge cuts. -/
public theorem sharedPortSpan_contains_iff (same : (piece.port true).key = (mate.port false).key)
    (parameter : Rational) :
    (sharedPortSpan piece mate same).Contains parameter ↔
      (piece.portKeptSpan true).Contains parameter ∧ (mate.portKeptSpan false).Contains parameter := by
  let a := piece.portKeptSpan true
  let b := mate.portKeptSpan false
  change max a.lower b.lower ≤ parameter ∧ parameter ≤ min a.upper b.upper ↔ _
  exact ⟨fun inside =>
    ⟨⟨(Basic.le_max_left _ _).trans inside.1, inside.2.trans (Basic.min_le_left _ _)⟩,
      ⟨(Basic.le_max_right _ _).trans inside.1, inside.2.trans (Basic.min_le_right _ _)⟩⟩,
    fun inside => ⟨Basic.max_le inside.1.1 inside.2.1, Basic.le_min inside.1.2 inside.2.2⟩⟩

/-- A signed physical box-side coefficient reads its original points on the common increasing pivot tags. -/
public def portFlux (exit : Bool) (part : Bounds) (clockDepth : Nat) (coefficient : Canonical → Rational) : Rational :=
  let port := piece.port exit
  let forward := match port.axis with | .x => !port.upper | .y => port.upper
  orientedValue forward (ClockCell.taggedReading (ClockCell.dyadic part clockDepth)
    (fun parameter => coefficient (port.point parameter)))

/-- The exact source and mate readings cancel on the same shared original edge cut.

Both sides use the identical pivot partition and coefficient. The
literal port key identifies all the physical tags, and opposite box
faces account for the opposite signs.
-/
public theorem sharedPortFlux_cancel (same : (piece.port true).key = (mate.port false).key)
    (opposite : (mate.port false).upper = !(piece.port true).upper)
    (clockDepth : Nat) (coefficient : Canonical → Rational) :
    let shared := sharedPortSpan piece mate same
    piece.portFlux true shared clockDepth coefficient + mate.portFlux false shared clockDepth coefficient = 0 := by
  let a := piece.port true
  let b := mate.port false
  let shared := sharedPortSpan piece mate same
  have axis := (a.direction_eq_of_key_eq b same).1
  have clock : a.clock = b.clock := congrArg ContactPort.Key.clock same
  have points (parameter : Rational) : a.point parameter = b.point parameter := by
    unfold ContactPort.point
    rw [axis, clock]
  let first := ClockCell.taggedReading (ClockCell.dyadic shared clockDepth)
    (fun parameter => coefficient (a.point parameter))
  let last := ClockCell.taggedReading (ClockCell.dyadic shared clockDepth)
    (fun parameter => coefficient (b.point parameter))
  have retained : first = last := ClockCell.taggedReading_congr _ (fun interval _ => congrArg coefficient (points _))
  change orientedValue (match a.axis with | .x => !a.upper | .y => a.upper) first +
    orientedValue (match b.axis with | .x => !b.upper | .y => b.upper) last = 0
  change b.upper = !a.upper at opposite
  rw [retained, ← axis, opposite]
  cases a.axis <;> cases a.upper <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

set_option genInjectivity false in
/-- Split an original kept port at the two endpoints of one retained shared part.

The unmatched before and after keep their original endpoints. Either may
have zero width, including when the two original kept intervals coincide.
-/
public structure PortSplit (span shared : Bounds) where
  /-- The shared interval lies in this occurrence's original kept interval. -/
  within : shared.Refines span

namespace PortSplit

variable {span shared : Bounds} (saved : PortSplit span shared)

/-- The retained lower part of the original kept side outside the shared interior. -/
public def before : Bounds := ⟨span.lower, shared.lower, saved.within.1⟩

/-- The retained upper part of the original kept side outside the shared interior. -/
public def after : Bounds := ⟨shared.upper, span.upper, saved.within.2⟩

/-- The three retained parts cover exactly the original kept side, including shared cut endpoints. -/
public theorem contains_iff (parameter : Rational) :
    span.Contains parameter ↔
      (saved.before.Contains parameter ∨ shared.Contains parameter ∨ saved.after.Contains parameter) := by
  constructor
  · intro inside
    cases Basic.le_total parameter shared.lower with
    | inl lower => exact .inl ⟨inside.1, lower⟩
    | inr above =>
      cases Basic.le_total parameter shared.upper with
      | inl upper => exact .inr (.inl ⟨above, upper⟩)
      | inr below => exact .inr (.inr ⟨below, inside.2⟩)
  · intro located
    rcases located with lower | both | upper
    · exact ⟨lower.1, lower.2.trans (shared.valid.trans saved.within.2)⟩
    · exact ⟨saved.within.1.trans both.1, both.2.trans saved.within.2⟩
    · exact ⟨(saved.within.1.trans shared.valid).trans upper.1, upper.2⟩

/-- The original side's ordered samples include a separately retained common tagged interval. -/
public def cells (depth : Nat) : List ClockCell :=
  ClockCell.dyadic saved.before depth ++ ClockCell.dyadic shared depth ++ ClockCell.dyadic saved.after depth

/-- The split samples form an exact forward chain of the full original side. -/
public theorem chain (depth : Nat) : ClockCell.Chain span.lower span.upper (saved.cells depth) :=
  ((ClockCell.dyadic_chain saved.before depth).append (ClockCell.dyadic_chain shared depth)).append
    (ClockCell.dyadic_chain saved.after depth)

/-- The split allocates exactly the original side length to its two retained pieces and the common cut. -/
public theorem width : saved.before.width + shared.width + saved.after.width = span.width := by
  change (shared.lower - span.lower) + (shared.upper - shared.lower) +
    (span.upper - shared.upper) = span.upper - span.lower
  ring1

end PortSplit

/-- Split the original source kept side at the exact common mate cut. -/
public theorem sourcePortSplit (same : (piece.port true).key = (mate.port false).key) :
    PortSplit (piece.portKeptSpan true) (sharedPortSpan piece mate same) :=
  let shared := sharedPortSpan piece mate same
  let contained := sharedPortSpan_contains_iff piece mate same
  ⟨((contained shared.lower).mp ⟨le_rfl, shared.valid⟩).1.1,
    ((contained shared.upper).mp ⟨shared.valid, le_rfl⟩).1.2⟩

/-- Split the original mate kept side at the very same shared original cut. -/
public theorem matePortSplit (same : (piece.port true).key = (mate.port false).key) :
    PortSplit (mate.portKeptSpan false) (sharedPortSpan piece mate same) :=
  let shared := sharedPortSpan piece mate same
  let contained := sharedPortSpan_contains_iff piece mate same
  ⟨((contained shared.lower).mp ⟨le_rfl, shared.valid⟩).2.1,
    ((contained shared.upper).mp ⟨shared.valid, le_rfl⟩).2.2⟩

/-- Use the original oriented port coefficient on the full retained split chain. -/
public def splitPortFlux (exit : Bool) {shared : Bounds} (saved : PortSplit (piece.portKeptSpan exit) shared)
    (depth : Nat) (coefficient : Canonical → Rational) : Rational :=
  let port := piece.port exit
  let forward := match port.axis with | .x => !port.upper | .y => port.upper
  orientedValue forward (ClockCell.taggedReading (saved.cells depth)
    (fun parameter => coefficient (port.point parameter)))

/-- The oriented split flux includes the exact original common tags and both actual unmatched portions. -/
public theorem splitPortFlux_eq (exit : Bool) {shared : Bounds} (saved : PortSplit (piece.portKeptSpan exit) shared)
    (depth : Nat) (coefficient : Canonical → Rational) :
    piece.splitPortFlux exit saved depth coefficient =
      piece.portFlux exit saved.before depth coefficient + piece.portFlux exit shared depth coefficient +
        piece.portFlux exit saved.after depth coefficient := by
  unfold splitPortFlux PortSplit.cells portFlux ClockCell.taggedReading
  dsimp only
  simp only [Purelib.Data.List.Map.map_append]
  simp only [Purelib.Data.List.Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  cases (piece.port exit).axis <;> cases (piece.port exit).upper <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The two full split side fluxes cancel their common tags and keep exactly their unmatched contributions. -/
public theorem splitPortFlux_cancel (same : (piece.port true).key = (mate.port false).key)
    (opposite : (mate.port false).upper = !(piece.port true).upper)
    (depth : Nat) (coefficient : Canonical → Rational) :
    let first := sourcePortSplit piece mate same
    let last := matePortSplit piece mate same
    piece.splitPortFlux true first depth coefficient + mate.splitPortFlux false last depth coefficient =
      piece.portFlux true first.before depth coefficient + piece.portFlux true first.after depth coefficient +
        (mate.portFlux false last.before depth coefficient + mate.portFlux false last.after depth coefficient) := by
  dsimp only
  rw [splitPortFlux_eq, splitPortFlux_eq]
  have cancel := sharedPortFlux_cancel piece mate same opposite depth coefficient
  dsimp only at cancel
  let first := sourcePortSplit piece mate same
  let last := matePortSplit piece mate same
  let rest := piece.portFlux true first.before depth coefficient + piece.portFlux true first.after depth coefficient +
    (mate.portFlux false last.before depth coefficient + mate.portFlux false last.after depth coefficient)
  calc
    _ = rest + (piece.portFlux true (sharedPortSpan piece mate same) depth coefficient +
        mate.portFlux false (sharedPortSpan piece mate same) depth coefficient) := by
      dsimp only [rest, first, last]
      ring1
    _ = rest := by rw [cancel, add_zero]

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece
