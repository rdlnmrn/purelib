module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBank
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check

/-! # Exact finite original window and edge obligations for one Green contact bank -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock.WindowBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Implicit.Graph (ContactWindowEdgeIdentity checkContactWindowEdges)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat.Fraction (Rational)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth)

set_option genInjectivity false in
/-- The original central Green attempt retains its exact unready window or failing directed edge.

A successful finite bank carries the original filled windows and checked
physical edge identities needed by its local Green comparison.
-/
public inductive GreenCheck
  | windowUnresolved (index : Fin (2 ^ depth)) (failed : ¬ (bank.windows.get index).Ready)
  | edgeUnresolved (ready : ∀ index, (bank.windows.get index).Ready) (index : Fin (2 ^ depth)) (side : Fin 4)
      (failed : ¬ ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side)
  | ready (windows : ∀ index, (bank.windows.get index).Ready)
      (edges : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (windows index)).val side)

/-- Reuse the actual original window and once-checked directed edge banks. -/
public def checkGreen : GreenCheck bank :=
  match bank.checkReady with
  | .invalid index failed => .windowUnresolved index failed
  | .valid windows =>
    let checked := DependentVector.ofFn (fun index => checkContactWindowEdges (bank.windowAt index (windows index)).val)
    let usable (index : Fin (2 ^ depth)) :=
      ∀ side, ContactWindowEdgeIdentity (bank.windowAt index (windows index)).val side
    let decideUsable (index : Fin (2 ^ depth)) : Decidable (usable index) :=
      match checked.get index with
      | .invalid side failed => isFalse (fun ready => failed (ready side))
      | .valid ready => isTrue ready
    match @Check.check _ usable decideUsable with
    | .valid identities => .ready windows identities
    | .invalid index absent =>
      match checked.get index with
      | .valid ready => False.elim (absent ready)
      | .invalid side failed => .edgeUnresolved windows index side failed

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock.WindowBank
