module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordSchedule
-- Read the exact original bracket adoption and its clock-only transports.

/-! # Adjacent retained midpoint tags on the original dyadic chord schedule -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.List
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)

namespace FrameDyadic

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {span : Bounds} {depth rootDepth : Nat}
variable (samples : ContactDyadicSamples piece span depth rootDepth)
variable (endpoint : Σ resolution : Nat, ContactFiberSample piece span.upper resolution)

/-- The initial affine chord reads the exact original current scheduled midpoint. -/
public theorem cellAt_firstTag (index : Fin (2 ^ depth)) :
    (cellAt samples endpoint index).first.midpointTag = (samples index).midpointTag :=
  tagCast (startClock span depth index) (samples index)

/-- The other affine endpoint is the exact original next scheduled midpoint or the retained finish. -/
public theorem cellAt_lastTag (index : Fin (2 ^ depth)) :
    (cellAt samples endpoint index).last.midpointTag =
      if next : index.val + 1 < 2 ^ depth then (samples ⟨index.val + 1, next⟩).midpointTag
      else endpoint.2.midpointTag := by
  unfold cellAt
  by_cases following : index.val + 1 < 2 ^ depth
  · rw [dite_eq_left following, dite_eq_left following]
    exact tagCast _ (samples ⟨index.val + 1, following⟩)
  · rw [dite_eq_right following, dite_eq_right following]
    exact tagCast _ endpoint.2

end FrameDyadic

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- Central cell termination uses the genuine first original terminal sample with its exact retained root depth. -/
public theorem centralChordEnd_tag : saved.centralChordEnd.2.midpointTag =
    (saved.terminal.samples ⟨0, Nat.pow_pos (by decide +kernel)⟩).midpointTag :=
  FrameDyadic.tagCast (saved.terminalFirstClock ⟨0, Nat.pow_pos (by decide +kernel)⟩ rfl) _

/-- Terminal cell termination uses the actual retained final sample. -/
public theorem terminalChordEnd_tag : saved.terminalChordEnd.2.midpointTag = saved.terminal.finish.midpointTag := by
  unfold terminalChordEnd
  rfl

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph
