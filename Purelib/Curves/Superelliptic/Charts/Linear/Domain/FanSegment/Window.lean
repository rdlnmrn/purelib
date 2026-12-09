module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.NativePiece
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# A native path segment directly from the original reciprocal cut bank

Three consecutive original cells give both potential signed contacts of
the middle one. Their whole native programs are prepared once. Both
junction attempts retain their exact original scope and results.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (Path)
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical}

set_option genInjectivity false in
/-- The three actual neighboring interval programs and both exact junction outcomes. -/
structure Window (saved : LinearCharts curve degree) (prepared : Prepared saved first last) where
  /-- The preceding original interval. -/ before : Cell prepared
  /-- The original middle interval. -/ middle : Cell prepared
  /-- The following original interval. -/ after : Cell prepared
  /-- Consecutive lower and upper endpoints agree at the entrance. -/ entrance : before.val.upper = middle.val.lower
  /-- Consecutive lower and upper endpoints agree at the exit. -/ exit : middle.val.upper = after.val.lower
  /-- The actual previous whole native program. -/
  beforePath : ClockPath saved (side first last before.val) before.firstPoint before.lastPoint
  /-- The actual middle whole native program. -/
  middlePath : ClockPath saved (side first last middle.val) middle.firstPoint middle.lastPoint
  /-- The actual next whole native program. -/
  afterPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint
  /-- The computed entrance contact or exact reason this endpoint has no transverse signed contact. -/
  incoming : PSum (Cell.Junction saved before middle entrance beforePath middlePath)
    (before.lastPoint = 0 ∨ side first last before.val = side first last middle.val)
  /-- The computed exit contact or exact reason this endpoint has no transverse signed contact. -/
  outgoing : PSum (Cell.Junction saved middle after exit middlePath afterPath)
    (middle.lastPoint = 0 ∨ side first last middle.val = side first last after.val)

/-- Build both signed junction attempts on three actual successive intervals of the supplied cut bank.

The original bounded index selects the next two actual consecutive
positions. The same middle native program is retained by both junction
computations and by any resulting native path.
-/
def prepareWindow (saved : LinearCharts curve degree) (prepared : Prepared saved first last)
    (index : Fin (prepared.val.intervals.length - 2)) : Window saved prepared := by
  let pos := index.val
  have enough : pos + 2 < prepared.val.intervals.length := by
    have bound := index.isLt
    change pos < prepared.val.intervals.length - 2 at bound
    omega0
  have firstBound : pos < prepared.val.intervals.length := by omega0
  have nextBound : pos + 1 < prepared.val.intervals.length := by omega0
  let before : Cell prepared := ⟨prepared.val.intervals[pos]'firstBound, List.getElem_mem firstBound⟩
  let middle : Cell prepared := ⟨prepared.val.intervals[pos + 1]'nextBound, List.getElem_mem nextBound⟩
  let after : Cell prepared := ⟨prepared.val.intervals[pos + 2]'enough, List.getElem_mem enough⟩
  have entrance : before.val.upper = middle.val.lower := prepared.val.consecutive pos nextBound
  have exit : middle.val.upper = after.val.lower := prepared.val.consecutive (pos + 1) enough
  let beforePath := Cell.clockPath saved prepared before
  let middlePath := Cell.clockPath saved prepared middle
  let afterPath := Cell.clockPath saved prepared after
  exact ⟨before, middle, after, entrance, exit, beforePath, middlePath, afterPath,
    Cell.prepareJunction saved before middle entrance beforePath middlePath,
    Cell.prepareJunction saved middle after exit middlePath afterPath⟩

namespace Window

variable {prepared : Prepared saved first last}

/-- A native path for this original middle interval keeps its actual signed endpoints and full physical reading. -/
abbrev Native (window : Window saved prepared) :=
  (entrance : ChartPath.Contact) × (exit : ChartPath.Contact) ×
    {path : ChartPath.NativePath saved entrance [exit] // ∀ time : UnitParameter,
      ((path.step 0).reading time).ordinate =
        (⟨1, Affine.line first (last - first) (window.middle.sourceTime time).val⟩ : GaussianLine)}

/-- The two signed junction attempts yield the native path for the original middle interval when both cross.

When either endpoint stays in its face or meets the true apex, the
existing window keeps both original program values and both junction
outcomes for a separate continuation at that exact endpoint.
-/
def nativePath (saved : LinearCharts curve degree) {prepared : Prepared saved first last}
    (window : Window saved prepared) :
    PSum (Native window)
      ((window.before.lastPoint = 0 ∨ side first last window.before.val = side first last window.middle.val) ∨
        (window.middle.lastPoint = 0 ∨ side first last window.middle.val = side first last window.after.val)) :=
  match window.incoming, window.outgoing with
  | .inl incoming, .inl outgoing =>
    let retained := Cell.interiorPiece saved window.before window.middle window.after window.entrance window.exit
      window.beforePath window.middlePath window.afterPath incoming outgoing
    .inl ⟨incoming.1, outgoing.1, ⟨Path.cons retained.val (.nil _ True.intro), retained.property⟩⟩
  | .inr first, _ => .inr (.inl first)
  | _, .inr last => .inr (.inr last)

end Window

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared
