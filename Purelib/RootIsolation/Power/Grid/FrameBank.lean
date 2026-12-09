module

public import Purelib.RootIsolation.Grid.FrameBank
public import Purelib.RootIsolation.Power.Frame

/-!
# Retained complete power-root frames on the original grid

The shared finite vertex-bank constructor retains one complete original
power-root frame at each exact grid coordinate. Each entry carries its
same nonzero-radicand certificate. Later frame queries use the retained
entry bank and preserve the original polynomial and displayed power degree.
-/

public section

namespace Purelib.RootIsolation.Power.Grid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence

/-- The shared vertex bank retaining complete original power-root frames at its same exact polynomial grid points. -/
abbrev FrameBank {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
    (grid : ClearGrid polynomial ambient) (degree : Nat.Positive.RootDegree) :=
  RootIsolation.Grid.FrameBank grid (fun point => Frame.Realization (polynomial.eval point) degree)

namespace FrameBank

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}

/-- Materialize every original grid vertex's complete power-root frame once from its same retained clear lines. -/
@[expose] def ofGrid (grid : ClearGrid polynomial ambient) (degree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ degree.value) : FrameBank grid degree :=
  RootIsolation.Grid.FrameBank.build grid (fun _ nonzero => Frame.Realization.ofParameter nonzero degree atLeastTwo)

/-- Read the same original nonzero-radicand certificate retained at the queried grid vertex. -/
theorem nonzero (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) : polynomial.eval point ≠ 0 := (frames.frameAt point member).1

/-- Read the same complete original occurrence frame at a retained grid vertex. -/
@[expose] def rootFrame (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) : Frame (frames.nonzero point member) degree :=
  (frames.frameAt point member).2.val

/-- Equal original grid coordinates read the same cached root-program name at every retained sheet index. -/
theorem rootFrame_name_congr (frames : FrameBank grid degree) {first last : Gaussian.Basic.Canonical}
    (same : first = last) (firstMember : FromStates.ContainsVertex grid first)
    (lastMember : FromStates.ContainsVertex grid last) (index : Fin degree.value) :
    (((frames.rootFrame first firstMember).owners index).value (frames.nonzero first firstMember)).name =
      (((frames.rootFrame last lastMember).owners index).value (frames.nonzero last lastMember)).name := by
  cases same
  rfl

/-- Different original grid-fibre occurrences retain positively separated initial winding boxes. -/
theorem rootFrame_separated (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) : Frame.InitialSeparated (frames.rootFrame point member) :=
  (frames.frameAt point member).separated

/-- Every original vertex occurrence remains supported in the same coefficient-computed root square. -/
theorem rootFrame_supported (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) : Frame.Supported (frames.rootFrame point member) :=
  (frames.frameAt point member).supported

/-- Classifying a retained original vertex occurrence returns its same original finite power-root index. -/
theorem select_self (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) (index : Fin degree.value) :
    ((frames.rootFrame point member).select ((frames.rootFrame point member).owners index)).index = index :=
  Frame.select_self _ index

/-- Compare an original root program with its actual selected occurrence in the same retained vertex frame. -/
def compare (frames : FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid point) (occurrence : Occurrence (polynomial.eval point) degree) :
    NamedEquivalent (occurrence.value (frames.nonzero point member)).name
      (((frames.rootFrame point member).owners ((frames.rootFrame point member).select occurrence).index).value
        (frames.nonzero point member)).name := ((frames.rootFrame point member).select occurrence).equivalent

end FrameBank

end Purelib.RootIsolation.Power.Grid
