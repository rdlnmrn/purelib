module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Segment
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Geometric bounds for exact zeros of two sampled sections -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {initial terminal : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {domain : Interval} {proper : box.Proper}
  {start : SegmentSplit initial first last domain} {finish : SegmentSplit terminal first last domain}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}

/-- The affine blend exposes its two nonnegative coefficients on the original unit clock. -/
private theorem weighted (a b time : Rational) : value a b time = (1 - time) * a + time * b := by
  unfold value
  ring1

/-- A bound enclosing both endpoints encloses the entire affine blend. -/
public theorem value_between {a b lower upper time : Rational}
    (insideTime : 0 ≤ time ∧ time ≤ 1) (first : lower ≤ a ∧ a ≤ upper)
    (last : lower ≤ b ∧ b ≤ upper) : lower ≤ value a b time ∧ value a b time ≤ upper := by
  have left := Arithmetic.sub_nonneg_direct insideTime.2
  rw [weighted]
  constructor
  · calc
      lower = (1 - time) * lower + time * lower := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct first.1 left)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct last.1 insideTime.1)
  · calc
      _ ≤ (1 - time) * upper + time * upper := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct first.2 left)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct last.2 insideTime.1)
      _ = upper := by ring1

/-- Original endpoint wall signs give a root throughout the unit blend interval.

The same common walk serves every blend time. Each of the four sign
witnesses refers to the exact original split at the corresponding wall.
-/
public def segmentRootOfWalls (shared : SegmentSplit.Common start finish)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal) (time : Rational)
    (insideTime : 0 ≤ time ∧ time ≤ 1)
    (firstLow : source.affineValue (start.locateClock proper domain.lower ⟨Basic.le_refl _, domain.valid⟩) < 0)
    (lastLow : target.affineValue (finish.locateClock proper domain.lower ⟨Basic.le_refl _, domain.valid⟩) < 0)
    (firstHigh : 0 ≤ source.affineValue (start.locateClock proper domain.upper ⟨domain.valid, Basic.le_refl _⟩))
    (lastHigh : 0 ≤ target.affineValue (finish.locateClock proper domain.upper ⟨domain.valid, Basic.le_refl _⟩)) :
    SegmentRoot source target shared proper time := by
  apply segmentRoot shared sourceFaces targetFaces time
  · rw [segmentValue_eq source target start finish proper time domain.lower ⟨Basic.le_refl _, domain.valid⟩]
    exact (value_between insideTime ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
      ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩).2.trans_lt (Basic.max_lt firstLow lastLow)
  · rw [segmentValue_eq source target start finish proper time domain.upper ⟨domain.valid, Basic.le_refl _⟩]
    exact (value_between insideTime ⟨firstHigh, Basic.le_max_left _ _⟩
      ⟨lastHigh, Basic.le_max_right _ _⟩).1

namespace SegmentRoot

variable {shared : SegmentSplit.Common start finish} {time : Rational}

/-- The residual of the original polynomial at an exact blend zero is paid by the two original leaf errors.

The coefficients are the same nonnegative weights used in the blend.
Both Taylor allowances are read at the actual retained locations.
-/
public theorem polynomial_residual_le (root : SegmentRoot source target shared proper time)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal) (insideTime : 0 ≤ time ∧ time ≤ 1) :
    ratAbs (equation.eval (Box.segmentPoint first last root.clock)) ≤
      (1 - time) * FaceValueRange.remainderBound equation (initial.leaves.get root.initialLocation.1) +
        time * FaceValueRange.remainderBound equation (terminal.leaves.get root.terminalLocation.1) := by
  let exactValue := equation.eval (Box.segmentPoint first last root.clock)
  let a := source.affineValue root.initialLocation
  let b := target.affineValue root.terminalLocation
  have residual : value (a - exactValue) (b - exactValue) time = -exactValue := by
    calc
      _ = value a b time - exactValue := by unfold value; ring1
      _ = -exactValue := by rw [root.zero_atLocations sourceFaces targetFaces]; ring1
  have weightedResidual := (weighted (a - exactValue) (b - exactValue) time).symm.trans residual
  have nonnegative := Arithmetic.sub_nonneg_direct insideTime.2
  calc
    ratAbs exactValue = ratAbs (-exactValue) := (abs_neg_direct _).symm
    _ = ratAbs ((1 - time) * (a - exactValue) + time * (b - exactValue)) :=
      congrArg ratAbs weightedResidual.symm
    _ ≤ ratAbs ((1 - time) * (a - exactValue)) + ratAbs (time * (b - exactValue)) := abs_add_le_direct _ _
    _ = (1 - time) * ratAbs (a - exactValue) + time * ratAbs (b - exactValue) := by
      rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative nonnegative, abs_of_nonnegative insideTime.1]
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (source.abs_affineValue_sub_equation_le root.initialLocation) nonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (target.abs_affineValue_sub_equation_le root.terminalLocation) insideTime.1)

end SegmentRoot

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
