module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillWindow
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Exact shared pivot cuts of adjacent original affine fillings -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- The filled part of the original pivot interval at a retained chord endpoint. -/
@[expose] public def keptPivotSpan (crossing : Rational)
    (inside : (pivotSpan piece).Contains crossing) : Bounds :=
  if (piece.port false).rising then ⟨(pivotSpan piece).lower, crossing, inside.1⟩
  else ⟨crossing, (pivotSpan piece).upper, inside.2⟩

/-- Within the original pivot interval, the exact cut reads the side selected by the original orientation. -/
public theorem keptPivotSpan_contains_iff {crossing pivot : Rational} (inside : (pivotSpan piece).Contains crossing)
    (pivotInside : (pivotSpan piece).Contains pivot) :
    (keptPivotSpan piece crossing inside).Contains pivot ↔
      (if (piece.port false).rising then pivot ≤ crossing else crossing ≤ pivot) := by
  unfold keptPivotSpan
  cases direction : (piece.port false).rising
  · rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    exact ⟨fun kept => kept.1, fun kept => ⟨kept, pivotInside.2⟩⟩
  · rw [ite_eq_left (rfl : true = true)]
    exact ⟨fun kept => kept.2, fun kept => ⟨pivotInside.1, kept⟩⟩

/-- The entering face of an affine filling uses its exact original first pivot cut. -/
public theorem filled_first_cut {window : Bounds} {first last pivot : Rational}
    (firstInside : (pivotSpan piece).Contains first) (pivotInside : (pivotSpan piece).Contains pivot) :
    filled piece window first last (point piece window.lower pivot) ↔
      (keptPivotSpan piece first firstInside).Contains pivot := by
  have kept := keptPivotSpan_contains_iff piece firstInside pivotInside
  have reads := read_point piece window.lower pivot
  unfold filled
  dsimp only
  rw [reads.1, reads.2]
  rw [show first + ((window.lower - window.lower) / window.width) * (last - first) = first by
    rw [show window.lower - window.lower = 0 by ring1, Fraction.Field.zero_div_direct]
    ring1]
  exact kept.symm

/-- The leaving face of a positive-width affine filling uses its exact original last pivot cut. -/
public theorem filled_last_cut {window : Bounds} {first last pivot : Rational} (positive : 0 < window.width)
    (lastInside : (pivotSpan piece).Contains last) (pivotInside : (pivotSpan piece).Contains pivot) :
    filled piece window first last (point piece window.upper pivot) ↔
      (keptPivotSpan piece last lastInside).Contains pivot := by
  have kept := keptPivotSpan_contains_iff piece lastInside pivotInside
  have reads := read_point piece window.upper pivot
  have unit : window.width / window.width = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne', one_mul]
  unfold filled
  dsimp only
  rw [reads.1, reads.2]
  change (if (piece.port false).rising then pivot ≤ first + (window.width / window.width) * (last - first)
    else first + (window.width / window.width) * (last - first) ≤ pivot) ↔ _
  rw [unit, show first + 1 * (last - first) = last by ring1]
  exact kept.symm

/-- The positive pivot reading on the exact original cut, with its actual saved tags. -/
@[expose] public def cutReading (time crossing : Rational) (inside : (pivotSpan piece).Contains crossing)
    (clockDepth : Nat) (coefficient : Canonical → Rational) : Rational :=
  ClockCell.taggedReading (ClockCell.dyadic (keptPivotSpan piece crossing inside) clockDepth)
    (fun pivot => coefficient (point piece time pivot))

/-- Read the kept cut in the oriented boundary of the forward clock window.

At the upper clock end the cut points toward the kept pivot face. The
lower clock end uses its reverse. Both use the same increasing-pivot
sample cells, so matching never retags a source or mate side.
-/
@[expose] public def directedCut (exiting : Bool) (time crossing : Rational)
    (inside : (pivotSpan piece).Contains crossing)
    (clockDepth : Nat) (coefficient : Canonical → Rational) : Rational :=
  let forward := cutReading piece time crossing inside clockDepth coefficient
  let leaving := orientedValue (!(piece.port false).rising) forward
  if exiting then leaving else -leaving

/-- Two original neighboring filled windows share one exact retained cut, whose opposite fluxes cancel.

The same original root bracket supplies both incident chord endpoints.
The two directions share one pivot support, one physical coefficient and
one increasing-pivot quadrature, including nonrational-root enclosures.
-/
public theorem adjacent_filled_cut_cancel {first last : Bounds} (join : first.upper = last.lower)
    (firstPositive : 0 < first.width) (firstPivot lastPivot : Rational)
    (shared : Bracket (value piece first.upper) 0) (within : shared.interval.Refines (pivotSpan piece))
    (clockDepth : Nat) (coefficient : Canonical → Rational) :
    let crossing := Bisection.midpoint shared.interval
    let placement : (pivotSpan piece).Contains crossing :=
      ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
    (∀ pivot, (pivotSpan piece).Contains pivot →
      (filled piece first firstPivot crossing (point piece first.upper pivot) ↔
        filled piece last crossing lastPivot (point piece last.lower pivot))) ∧
    directedCut piece true first.upper crossing placement clockDepth coefficient +
      directedCut piece false last.lower crossing placement clockDepth coefficient = 0 := by
  let crossing := Bisection.midpoint shared.interval
  let placement : (pivotSpan piece).Contains crossing :=
    ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  constructor
  · intro pivot inside
    exact (filled_last_cut piece firstPositive placement inside).trans (filled_first_cut piece placement inside).symm
  · change directedCut piece true first.upper crossing placement clockDepth coefficient +
      directedCut piece false last.lower crossing placement clockDepth coefficient = 0
    rw [join]
    unfold directedCut
    dsimp only
    rw [ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    ring1

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
