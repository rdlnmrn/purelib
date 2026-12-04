module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.FillingTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBankCheck
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBankCartesian

/-! # Prepare one actual contact occurrence for the trimmed Green comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank TerminalFill)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

set_option genInjectivity false in
/-- The checked Green data of one actual original indexed filled arc.

The clock, window bank, and terminal selection are read directly from the
original filling, retaining directed coefficient identities as evidence.
-/
public structure GreenArc (index : Fin cycle.word.length) where
  /-- The admitted physical clock of the selected original arc. -/
  clock : (cycle.word.get index).2.Clock
  /-- The original selected window bank with its original input and clock. -/
  windows : WindowBank (cycle.word.get index).2 clock clockDepth rootDepth
  /-- The input filling returned exactly these windows and original clock. -/
  originalWindows : saved.arcs.get index = .ready clock windows
  /-- Every displayed original dyadic window succeeded. -/
  ready : ∀ slot, (windows.windows.get slot).Ready
  /-- The four original oriented edge identities at each retained window. -/
  edges : ∀ slot side, ContactWindowEdgeIdentity (windows.windowAt slot (ready slot)).val side
  /-- The actual original terminal branch, reusing its retained cap and exact exit bracket. -/
  terminal : TerminalFill (cycle.word.get index).2 (periodWindowBankTerminalCut windows ready)
  /-- This branch is exactly the selected original terminal attachment. -/
  originalTerminal : terminal = (periodWindowBankTerminalCut windows ready).attach (cycle.word.get index).2

namespace GreenArc

variable {saved} {index : Fin cycle.word.length} (selected : GreenArc saved index)

/-- Every actual outer Cartesian face in the same original central and terminal support. -/
public def sides : List FillingSide.Occurrence :=
  let arc := cycle.word.get index
  ((periodWindowBankCartesianSides selected.windows selected.ready).map fun side => ⟨arc.1.sample.box, side⟩) ++
    terminalFace arc.2 selected.clock selected.terminal

/-- The actual original outgoing bracket connector in either turn polarity. -/
@[expose] public def connector (grid spatial : Quadrature) : Rational :=
  let cut := periodWindowBankTerminalCut selected.windows selected.ready
  match selected.terminal with
  | .triangle _ | .discarded .. => periodChordReading height grid spatial cut.start cut.finish
  | .sweep _ | .stationary .. => 0

/-- The actual original central geodesic sample at every retained root-bracket tag. -/
@[expose] public def geodesic (grid : Quadrature) : Rational :=
  let piece := (cycle.word.get index).2
  contactDyadicTurning piece height grid (selected.clock.span piece) clockDepth rootDepth
    (periodWindowBankSamples selected.windows selected.ready)

/-- The original angular part of the same exact retained physical tags. -/
@[expose] public def angular (grid : Quadrature) : Rational :=
  let piece := (cycle.word.get index).2
  contactDyadicAngular piece height grid (selected.clock.span piece) clockDepth rootDepth
    (periodWindowBankSamples selected.windows selected.ready)

/-- A stationary terminal keeps its original reason rather than claiming an admitted local Green comparison. -/
@[expose] public def terminalReady : Prop :=
  match selected.terminal with
  | .stationary .. => False
  | .sweep _ | .triangle _ | .discarded .. => True

end GreenArc

set_option genInjectivity false in
/-- The exact original indexed attempt either has all Green data, or keeps its first failed condition. -/
public inductive GreenArcCheck (index : Fin cycle.word.length)
  | clockUnresolved (failed : ∀ clock windows, saved.arcs.get index ≠ .ready clock windows)
  | windowUnresolved (clock : (cycle.word.get index).2.Clock)
      (windows : WindowBank (cycle.word.get index).2 clock clockDepth rootDepth)
      (original : saved.arcs.get index = .ready clock windows)
      (slot : Fin (2 ^ clockDepth)) (failed : ¬ (windows.windows.get slot).Ready)
  | edgeUnresolved (clock : (cycle.word.get index).2.Clock)
      (windows : WindowBank (cycle.word.get index).2 clock clockDepth rootDepth)
      (original : saved.arcs.get index = .ready clock windows)
      (ready : ∀ slot, (windows.windows.get slot).Ready)
      (slot : Fin (2 ^ clockDepth)) (side : Fin 4)
      (failed : ¬ ContactWindowEdgeIdentity (windows.windowAt slot (ready slot)).val side)
  | terminalUnresolved (arc : GreenArc saved index) (failed : ¬ arc.terminalReady)
  | ready (arc : GreenArc saved index) (complete : arc.terminalReady)

/-- Check one exact original filling row, including its original finite window and coefficient outcomes. -/
public def checkGreenArc (index : Fin cycle.word.length) : GreenArcCheck saved index :=
  match observed : saved.arcs.get index with
  | .stationary .. | .orderUnresolved .. | .extentUnresolved .. =>
    .clockUnresolved (fun _ _ same => by rw [observed] at same; cases same)
  | .ready clock windows =>
    match windows.checkGreen with
    | .windowUnresolved slot failed => .windowUnresolved clock windows observed slot failed
    | .edgeUnresolved ready slot side failed => .edgeUnresolved clock windows observed ready slot side failed
    | .ready ready edges =>
      let terminal := (periodWindowBankTerminalCut windows ready).attach (cycle.word.get index).2
      let arc : GreenArc saved index := ⟨clock, windows, observed, ready, edges, terminal, rfl⟩
      match checked : terminal with
      | .stationary .. => .terminalUnresolved arc (fun ready => by
          unfold GreenArc.terminalReady at ready
          have result : arc.terminal = terminal := rfl
          rw [result, checked] at ready
          exact ready)
      | .sweep _ | .triangle _ | .discarded .. => .ready arc (by
          unfold GreenArc.terminalReady
          have result : arc.terminal = terminal := rfl
          rw [result, checked]
          exact True.intro)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
