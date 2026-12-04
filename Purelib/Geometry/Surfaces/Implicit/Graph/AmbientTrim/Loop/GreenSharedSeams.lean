module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingRequest
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.DiscoverSharedWalls

/-! # Reuse the original weighted area and Green filling through shared contact seams -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : PieceBank.SharedCycle order)

/-- The shared-wall cycle exposes its exact original area-contact rows without changing the observations. -/
@[expose] public def sharedOrderedContact : OrderedContact bank :=
  ⟨order, cycle.word, cycle.distinct, ⟨cycle.ready, cycle.word_eq⟩⟩

/-- Use the same original kept charts and signed arc fillings on a shared-wall contact cycle. -/
public def prepareSharedFilling (clockDepth rootDepth : Nat) :
    Filling (sharedOrderedContact cycle) clockDepth rootDepth :=
  prepareFillingOfContact (sharedOrderedContact cycle) clockDepth rootDepth

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
