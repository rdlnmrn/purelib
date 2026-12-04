module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Filling
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewing

/-! # Assemble original longitudinal chart walls against the unchanged retained Cartesian leaves -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- The unchanged strictly kept boxes contribute all four original oriented Cartesian faces in boundary order. -/
public def keptSides : List FillingSide.Occurrence :=
  (List.ofFn fun index : Fin clip.cells.length => index).flatMap fun index =>
    let box := (clip.cells.get index).sample.box
    match saved.leaves.get index with
    | .kept _ => [⟨box, FillingSide.ofBoxFace box .x false⟩, ⟨box, FillingSide.ofBoxFace box .y true⟩,
        ⟨box, FillingSide.ofBoxFace box .x true⟩, ⟨box, FillingSide.ofBoxFace box .y false⟩]
    | .degenerate .. | .outside .. | .contact .. => []

/-- Every successfully filled central contact window contributes its actual longitudinal kept wall.

Unresolved windows remain in the original filling bank. Each returned
wall retains the actual source Cartesian leaf and its dyadic window
coordinates without overwriting the original contact order.
-/
public def longitudinalSides : List FillingSide.Occurrence :=
  (List.ofFn fun index : Fin cycle.word.length => index).flatMap fun index =>
    let arc := cycle.word.get index
    match saved.arcs.get index with
    | .ready clock windows =>
      (List.ofFn fun segment : Fin (2 ^ clockDepth) => segment).filterMap fun segment =>
        match windows.windows.get segment with
        | .ready window =>
          let inside := ClockCell.dyadicPart_refines (clock.span arc.2) clockDepth segment
          some ⟨arc.1.sample.box, window.longitudinal arc.2 clock ⟨inside.1, inside.2.trans arc.2.exitClock.valid⟩⟩
        | .unresolvedFirst .. | .unresolvedLast .. => none
    | .stationary .. | .orderUnresolved .. | .extentUnresolved .. => []

/-- Refine and reciprocally cancel the original shared kept Cartesian walls. -/
public def sewCartesian : FillingSide.Sewing (FillingSide.refineAll (saved.keptSides ++ saved.longitudinalSides)) :=
  FillingSide.sew (saved.keptSides ++ saved.longitudinalSides)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
