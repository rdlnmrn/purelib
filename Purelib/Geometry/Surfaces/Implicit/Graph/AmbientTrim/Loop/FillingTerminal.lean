module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.FillingCartesian
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSidesAfterExit

/-! # Attach the original short faces and terminal kept wall extensions to the Cartesian sewing -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock
open Purelib.Polynomial.Multivariate (Sparse)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- Read the exact original exposed Cartesian faces of the selected terminal fill. -/
public def terminalFace {model : Sparse Rational 2} {cell : ClipCell model source}
    (piece : ContactPiece cell contactDepth) (clock : piece.Clock) {cut : TerminalCut piece rootDepth} :
    TerminalFill piece cut → List FillingSide.Occurrence
  | .sweep axes => [⟨cell.sample.box, cut.sweepSide piece axes⟩]
  | .triangle triangle => [⟨cell.sample.box, triangle.wall piece clock⟩]
  | .discarded .. => (cut.discardedOuterSides clock).map (fun side => ⟨cell.sample.box, side⟩)
  | .stationary .. => []

/-- The supported original entry, sweep exit, and signed turn walls of the same initial filling.

Every short face occurs at its original first or last dyadic window
index. An unadmitted window supplies no edge, and the original outcome
remains readable in the input bank. A discarded-corner turn exposes its
two surviving ribbon walls and the three exterior far-tail faces.
-/
public def shortSides : List FillingSide.Occurrence :=
  (List.ofFn fun index : Fin cycle.word.length => index).flatMap fun index =>
    let arc := cycle.word.get index
    match saved.arcs.get index with
    | .ready clock windows =>
      (List.ofFn fun slot : Fin (2 ^ clockDepth) => slot).flatMap fun slot =>
        match windows.windows.get slot with
        | .ready window =>
          let entry := if slot.val = 0 then [⟨arc.1.sample.box, window.entrySide arc.2⟩] else []
          let terminal :=
            if more : slot.val + 1 < 2 ^ clockDepth then []
            else
              let cut := window.terminalCut arc.2 (lastWindow_upper arc.2 clock clockDepth slot more)
              terminalFace arc.2 clock (cut.attach arc.2)
          entry ++ terminal
        | .unresolvedFirst .. | .unresolvedLast .. => []
    | .stationary .. | .orderUnresolved .. | .extentUnresolved .. => []

/-- Apply the same exact Cartesian overlay to the retained original short and terminal face pieces. -/
@[expose] public def sewWithTerminal :
    FillingSide.Sewing (FillingSide.refineAll (saved.keptSides ++ saved.longitudinalSides ++ saved.shortSides)) :=
  FillingSide.sew (saved.keptSides ++ saved.longitudinalSides ++ saved.shortSides)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
