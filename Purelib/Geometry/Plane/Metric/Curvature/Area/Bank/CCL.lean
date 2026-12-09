module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Process
public import Purelib.Integration.Cell.CCL
public import Purelib.Data.CCL.Name.Boxed.Low
public import Purelib.Geometry.CCL.Prefix.RealInterval
public import Purelib.Data.CCL.Name.Boxed.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Progressive.Cursor.Request
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Data.Gaussian.RationalEmbedding

/-! Persistent CCL readings of physical curvature integrals on reachable banks. -/

public section
namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

open Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic (ChannelCursor)
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration
open Purelib.Data.CCL.Progressive.Cursor
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Data.Gaussian
open Purelib.Geometry.Projective
open Purelib.Data.CCL.Name.Boxed.Low (IntervalCheck checkInterval)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}
    {factor : Rational} {nonnegative : 0 ≤ factor} {root : Box} {allowance : Rational}
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)

/-- The original reachable frontiers overlap because their physical bank intervals are nested. -/
theorem bounds_overlap : (process admitted bounds initial).toBoundProcess.Coherent := by
  intro first last
  change (integralBound first.val.bank.cells).Overlaps (integralBound last.val.bank.cells)
  rw [← first.val.bank.bound_original, ← last.val.bank.bound_original]
  rcases Reachable.bound_comparable admitted bounds initial first last with earlier | later
  · exact Interval.overlaps_of_common first.val.bank.signed_contains (earlier.contains first.val.bank.signed_contains)
  · exact Interval.overlaps_of_common (later.contains last.val.bank.signed_contains) last.val.bank.signed_contains

/-- Start a persistent integral cursor at a physical bank, using its original cells, cached bound and request. -/
@[expose] def cursor (saved : Reachable admitted bounds initial) : ChannelCursor :=
  (process admitted bounds initial).cursorOfBounds (fun s => s.val.bank.bound)
    (fun s => s.val.bank.bound_original) (bounds_overlap admitted bounds initial) saved

/-- Independent reachable frontiers give the same integral to every requested finite bit accuracy. -/
def cursorLaw (first last : Reachable admitted bounds initial) :
    BitLaw (cursor admitted bounds initial first).channel (cursor admitted bounds initial last).channel :=
  BitLaw.ofEquivalent ((cursor admitted bounds initial first).channel.rebaseEquivalent last)

open Purelib.Geometry.CCL.Prefix (RealInterval)
open Purelib.Data.CCL.Encoding.Parser.Semantics.Prefix (Represented)

/-- Request common canonical bits directly from the signed integral enclosure cached in the physical bank. -/
def canonicalPrefix (saved : Reachable admitted bounds initial) (count : Nat) :
    let bound := saved.val.bank.bound
    RealInterval.Result (RealInterval.initial ⟨bound.lower, bound.upper, bound.valid⟩) count :=
  (RealInterval.initial _).request count

/-- Every integral value admitted by the saved bank has the exact raw word of its retained interval cursor. -/
theorem prefix_represents (saved : Reachable admitted bounds initial)
    (prefixCursor : RealInterval ⟨saved.val.bank.bound.lower, saved.val.bank.bound.upper, saved.val.bank.bound.valid⟩)
    {value : Basic.Canonical}
    (possible : (cursor admitted bounds initial saved).channel.name.process.Possible saved value) :
    Represented prefixCursor.sample.word value := by
  obtain ⟨x, inside, rfl⟩ := possible
  exact prefixCursor.represented inside

/-- A paid cylinder for the bank's common prefix encloses all its admitted signed integral readings. -/
theorem integral_mem_box (saved : Reachable admitted bounds initial)
    (prefixCursor : RealInterval ⟨saved.val.bank.bound.lower, saved.val.bank.bound.upper, saved.val.bank.bound.valid⟩)
    {target : Box} (cover : Purelib.Data.CCL.Name.Boxed.Cover prefixCursor.sample.word target)
    {value : Basic.Canonical}
    (possible : (cursor admitted bounds initial saved).channel.name.process.Possible saved value) :
    target.Contains value :=
  cover.contains (prefix_represents admitted bounds initial saved prefixCursor possible)

/-- Check a canonical low-unary prefix for every integral reading admitted by the saved physical bank. -/
@[expose] def checkLow (saved : Reachable admitted bounds initial) (depth : Nat) :
    let bound := saved.val.bank.bound
    IntervalCheck ⟨bound.lower, bound.upper, bound.valid⟩ depth
      ((cursor admitted bounds initial saved).channel.name.process.Possible saved) :=
  checkInterval _ depth _ (by
    rintro _ ⟨x, inside, rfl⟩
    exact ⟨x, inside, rfl⟩)

/-- Every tail admitted after any sequence of bit and accuracy requests reconstructs a real reading
in the original saved integral interval. A separately refined bank pays the comparison with its own
signed curvature sum using the two actual cached widths. -/
theorem cursor_signed (saved other : Reachable admitted bounds initial)
    (reading : Purelib.Data.CCL.Progressive.Cursor.Request.State
      (cursor admitted bounds initial saved).channel.name.process saved)
    {tail : Basic.Canonical} (possible : SemanticMode.possible reading.machine.mode tail) :
    ∃ x, saved.val.bank.bound.Contains x ∧
      (Image.Machine.image reading.machine tail).Equivalent (Line.Proj.affine (RationalEmbedding.realPoint x)) ∧
      (x - other.val.bank.signed) ^ 2 ≤ saved.val.bank.bound.width ^ 2 + other.val.bank.bound.width ^ 2 := by
  obtain ⟨value, ⟨x, inside, rfl⟩, same⟩ := reading.exact.exact possible
  exact ⟨x, inside, same, Reachable.difference_sq_le_widths admitted bounds initial saved other x
    other.val.bank.signed inside other.val.bank.signed_contains⟩

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On
