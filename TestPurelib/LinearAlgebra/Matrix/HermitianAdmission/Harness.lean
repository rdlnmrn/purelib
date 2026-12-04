module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.System.IO

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Riemann.RootContinuation.CoherentRoot

universe u

namespace TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

/-- Force a retained construction at an explicit IO boundary. -/
@[noinline] public def evaluate {α : Type} (work : Unit → α) : IO α := pure (work ())

/-- Force a universe-polymorphic retained value before its IO continuation. -/
@[noinline] public def withValue {α : Type u} (work : Unit → α) (use : α → IO Unit) : IO Unit :=
  use (work ())

/-- Emit a stage marker before the next finite construction. -/
public def report (message : String) : IO Unit := do
  Purelib.System.IO.println message
  (← IO.getStdout).flush

/-- Read the actual source and classification at an original tracked root. -/
public def payload {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain (piece :: tail)) (position : FactorRootCaches.PositionWith roots root source chain 0 0) :
    String := by
  cases root with
  | linear _ _ _ => exact "linear"
  | higher boxes degree observed index =>
    let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
    let classification := match position.2 with
      | .above _ => "above"
      | .below _ => "below"
      | .first _ _ => "first"
      | .last _ _ => "last"
      | .join _ _ => "join"
      | .before _ _ _ _ => "before"
      | .after _ _ _ _ => "after"
      | .interior _ _ _ _ => "interior"
      | .unresolved _ _ _ _ _ _ _ => "unresolved"
    let spent := position.1.interior.map fun scan => scan.attempt.spent
    cases source with
    | none => exact s!"source=none spent={repr spent} classification={classification}"
    | some real =>
      let sample := real.source.sample 0
      let original := tracked.approximation.sample 0
      let same := decide (sample.im = 0 ∧ sample.re = original.re)
      exact s!"source=same:{same} spent={repr spent} classification={classification}"

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
