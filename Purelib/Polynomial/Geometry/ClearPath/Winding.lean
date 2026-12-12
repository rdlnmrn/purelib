module
public import Purelib.Polynomial.Geometry.ClearPath.Reverse
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Tactic.QuotientFreeOmega

public import Purelib.Polynomial.Geometry.ClearPath
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Gaussian.Path.Box.Sides
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Data.Gaussian.Cast.Imaginary
import Purelib.Data.Gaussian.Constants
import Purelib.Geometry.Rational.Affine.Axis
import Purelib.Polynomial.Winding.Polygon.Subdivision

/-! Raw winding of exact clear segments and paths. -/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding

open Purelib.Data

namespace ClearSegment

open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)

open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- The raw integer winding of the polynomial along the original cleared segment. -/
@[expose] def rawWinding {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {start finish :
  Basic.Canonical}
    (_segment : ClearSegment polynomial ambient start finish) : Int :=
  (Path.Segment.segment polynomial start finish).doubledWinding

/-- The original cleared segment's raw winding computed from its horizontal or vertical polynomial edge. -/
@[expose] def coordinateWinding {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
    Box} {start finish :
  Basic.Canonical}
    (segment : ClearSegment polynomial ambient start finish) : Int :=
  match segment with
  | .horizontal left right y _ _ _ _ _ => (Path.Box.Sides.horizontalEdge polynomial y left right).doubledWinding
  | .vertical x left right _ _ _ _ _ => (Path.Box.Sides.verticalEdge polynomial x left right).doubledWinding

/-- Affine-segment and axis-edge formulas give the same original cleared-segment winding. -/
theorem rawWinding_eq_coordinateWinding {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
    Box} {start
  finish : Basic.Canonical}
    (segment : ClearSegment polynomial ambient start finish) : rawWinding segment = coordinateWinding
      segment := by
  cases segment with
  | horizontal left right y leftLower leftUpper _ _ clearance =>
      have nonzero := ClearSegment.horizontal_eval_ne_zero clearance left leftLower leftUpper
      have formula := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial (Cast.Imaginary.horizontalBase y)
        Constants.horizontalDirection left right
        (by simpa only [Affine.Axis.line_horizontal] using nonzero)
      simpa only [rawWinding, coordinateWinding, Path.Box.Sides.horizontalEdge, Affine.Axis.line_horizontal] using
        formula
  | vertical x left right leftLower leftUpper _ _ clearance =>
      have nonzero := ClearSegment.vertical_eval_ne_zero clearance left leftLower leftUpper
      have formula := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial (Cast.Winding.verticalBase x)
        Constants.imaginaryUnit left right
        (by simpa only [Affine.Axis.line_vertical] using nonzero)
      simpa only [rawWinding, coordinateWinding, Path.Box.Sides.verticalEdge, Affine.Axis.line_vertical] using formula

end ClearSegment

namespace ClearPath

open _root_.Purelib.Polynomial.Geometry (ClearPath)
open _root_.Purelib.Polynomial.Geometry.ClearPath (GaussianPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Sum the original cleared segments' raw integer windings in path order.

The empty path contributes zero, and each step retains its original segment and exact tail. -/
@[expose] def rawWinding {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} :
    {start finish : Basic.Canonical} → ClearPath polynomial ambient start finish → Int
  | _, _, .nil _ => 0
  | _, _, .cons head tail => ClearSegment.rawWinding head + rawWinding tail

end ClearPath

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathClosure

open Purelib.Data

namespace ClearSegment

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearSegment (rawWinding rawWinding_eq_coordinateWinding)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Reversing the original cleared segment negates its raw winding. -/
theorem rawWinding_reverse {polynomial : Basic.GaussianPolynomial} {ambient : Geometry.Rational.Box} {start
  finish : Basic.Canonical}
    (segment : ClearSegment polynomial ambient start finish) :
    rawWinding (BranchCutLifts.ClearSegment.reverse segment) = -rawWinding segment := by
  rw [rawWinding_eq_coordinateWinding, rawWinding_eq_coordinateWinding]
  cases segment <;> exact Dense.Rational.CauchyIndex.Basic.cauchyIndex2_reverse _ _ _ _

end ClearSegment

namespace ClearPath

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearSegment (rawWinding)
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Appending original cleared paths adds their raw windings in order.

The original segment and tail order is unchanged. Direct integer associativity
combines their contributions across the retained common endpoint. -/
theorem rawWinding_append {polynomial : Basic.GaussianPolynomial} {ambient : Geometry.Rational.Box} :
    ∀ {start middle finish : Basic.Canonical} (first : ClearPath polynomial ambient start middle)
      (second : ClearPath polynomial ambient middle finish),
      PreparedPathWinding.ClearPath.rawWinding (first.append second) =
        PreparedPathWinding.ClearPath.rawWinding first +
          PreparedPathWinding.ClearPath.rawWinding second
  | _, _, _, .nil _, _ => (Int.Arithmetic.zero_add _).symm
  | _, _, _, .cons head tail, second => by
      change PreparedPathWinding.ClearSegment.rawWinding head +
        PreparedPathWinding.ClearPath.rawWinding (tail.append second) = _
      rw [rawWinding_append tail second]
      exact (Int.Arithmetic.add_assoc _ _ _).symm

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Reversing an original cleared path negates its total raw winding.

The reversed segment order and each original segment's negated winding combine through exact finite path concatenation.
-/
theorem rawWinding_reverse {polynomial : Basic.GaussianPolynomial} {ambient : Geometry.Rational.Box} :
    ∀ {start finish : Basic.Canonical} (path : ClearPath polynomial ambient start finish),
      PreparedPathWinding.ClearPath.rawWinding
        (BranchCutLifts.ClearPath.reverse path) =
          -PreparedPathWinding.ClearPath.rawWinding path
  | _, _, .nil _ => rfl
  | _, _, .cons head tail => by
      change PreparedPathWinding.ClearPath.rawWinding
        ((BranchCutLifts.ClearPath.reverse tail).append
        (.cons (BranchCutLifts.ClearSegment.reverse head) (.nil _))) = _
      rw [rawWinding_append, rawWinding_reverse tail]
      change -PreparedPathWinding.ClearPath.rawWinding tail +
        (PreparedPathWinding.ClearSegment.rawWinding
          (BranchCutLifts.ClearSegment.reverse head) + 0) =
        -(PreparedPathWinding.ClearSegment.rawWinding head +
          PreparedPathWinding.ClearPath.rawWinding tail)
      rw [ClearSegment.rawWinding_reverse head]
      omega

end ClearPath

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathClosure
