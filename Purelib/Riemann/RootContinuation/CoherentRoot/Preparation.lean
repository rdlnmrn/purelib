module

public import Purelib.Riemann.RootContinuation.CoherentRoot.PointSeparation
import Purelib.Riemann.RootContinuation.CoherentRoot.Comparison
public import Purelib.RootIsolation.Track.Approximation.Process.Apart
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Geometry.Rational.Box.Point
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Division on a winding-track root using a separated original box. -/

public section
namespace Purelib.Riemann.RootContinuation.CoherentRoot

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation
open Track.Approximation.Process

variable {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}

/-- Use the actual cached zero-exclusion state and its squared gap for the original winding-track denominator. -/
def PointSeparation.prepareZero {root : CertifiedName track} {start : Nat} (saved : PointSeparation root 0 start)
    (input : FTA.Squarefree.Input polynomial) : Division.Prepared (refiningName track input) := by
  have nested : saved.current.box.Refines track.initial.box := by
    rw [saved.current_eq, ← root.stateAt_zero_box]
    exact root.stateAt_refines (Nat.zero_le _)
  let state : (toRefiningProcess track).State := ⟨saved.current, fun h => nested.contains h⟩
  exact prepareWithFloor track input state (saved.separation.gap ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct saved.separation.positive 2) fun inside => by
      simpa only [Basic.sub_zero] using saved.separation.lower inside (Box.Point.pointBox_contains 0)

/-- Prepare the original cached root name for division when zero is a polynomial nonroot.

A separated initial state uses its own coordinate margin. If it contains zero, the polynomial exclusion
selects an actual later state of the same winding track. Division retains the resulting box process. -/
def CertifiedName.prepareNonzero (root : CertifiedName track) (input : FTA.Squarefree.Input polynomial)
    (nonroot : polynomial.eval 0 ≠ 0) : Division.Prepared root.value := by
  let start := (refiningName track input).name.state
  let prepared := prepareNonroot track input start nonroot
  exact prepared.transport (root.refiningName_equivalent input)

end Purelib.Riemann.RootContinuation.CoherentRoot
