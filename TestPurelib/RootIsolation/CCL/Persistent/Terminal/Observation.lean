module

public import Purelib.RootIsolation.CCL.Persistent.Terminal.Observation
import Purelib.RootIsolation.Roots.CCL.Terminal.RealBracket
import Purelib.Polynomial.Approximation.Gaussian.Residual

/-! # Quantified preparation replay and wrong-point evaluator replies -/

namespace TestPurelib.RootIsolation.CCL.Persistent.Terminal.Observation

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Evaluation (Reading)
open Purelib.RootIsolation
open Purelib.RootIsolation.CCL.Persistent.Terminal

/-- All original winding owners and persistent prefixes retain the complete original certified preparation on replay. -/
public theorem original_preparation_replayed {p : CoefficientPolynomial} {ambient : Box}
    (positive : 0 < p.natDegree) (track : Track.Basic.WindingOneTrack p ambient)
    (current : CCL.Persistent.State p ambient) :
    (Observation.prepare positive track current).replayExact
      (Observation.recordPreparation positive track current).trace =
      .ok (.ok (Prepare.prepare positive track current)) :=
  Observation.preparation_replay positive track current

/-- A rational bracket narrows from the unit interval to one of its endpoints at the first request. -/
private def endpointBracket (q : Data.Rat.Fraction.Rational) (lo : 0 ≤ q) (hi : q ≤ 1) : Data.CCL.Name.RealBracket :=
  let initial : Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let singleton : Data.Rat.Interval.Bounds := ⟨q, q, le_rfl⟩
  let stages : Nat → Data.Rat.Interval.Bounds
    | 0 => initial
    | _ + 1 => singleton
  Data.CCL.Name.RealBracket.ofHalving stages
    (fun k => by cases k with
      | zero => exact ⟨lo, hi⟩
      | succ _ => exact ⟨le_rfl, le_rfl⟩)
    (fun k => by
      have zero : singleton.width = 0 := sub_self q
      cases k with
      | zero =>
        change singleton.width ≤ initial.width / 2
        rw [zero]
        decide
      | succ _ =>
        change singleton.width ≤ singleton.width / 2
        rw [zero]
        decide)

/-- The first reading still refines; later readings encode the identical zero or nonzero endpoint. -/
private def checkBracket (q : Data.Rat.Fraction.Rational) (lo : 0 ≤ q) (hi : q ≤ 1) : IO Unit := do
  let tower := endpointBracket q lo hi
  let point := Data.Gaussian.RationalEmbedding.realPoint q
  let residual := (Polynomial.Approximation.Gaussian.Residual.exact point).transport (tower.exactAt 1 rfl)
  match Roots.CCL.Terminal.readBracket tower residual.equation 0 with
  | .interval _ => pure ()
  | .exact .. => throw (IO.userError "positive-width bracket reported an exact hit")
  for k in [1, 3] do
    match Roots.CCL.Terminal.readBracket tower residual.equation k with
    | .interval _ => throw (IO.userError "singleton bracket lost its terminal")
    | .exact _ terminal _ _ =>
      unless decide (terminal.point = point) && (terminal.word?.isNone == decide (q = 0)) do
        throw (IO.userError "terminal changed its point or selected the wrong encoding")

/-- The zero polynomial supplies an exact terminal from its evaluation equation at any collapsed bracket. -/
example (tower : Data.CCL.Name.RealBracket) (k : Nat) :
    Roots.CCL.Terminal.BracketReading (⟨[]⟩ : CoefficientPolynomial) tower k :=
  Roots.CCL.Terminal.readBracket tower (Approximation.Gaussian.Equivalence.NamedEquivalent.refl _) k

/-- Check that the actual evaluator returns its cache and a reply for another point retains its invalidity reason. -/
public def run : IO Unit := do
  checkBracket 0 (by decide) (by decide)
  checkBracket 1 (by decide) (by decide)
  let polynomial : CoefficientPolynomial := ⟨[1, 0, -2]⟩
  let correct := (Reading.request polynomial 0).run (Reading.ofPoint polynomial)
  match correct.value with
  | .ok retained =>
      unless decide (retained.val.value = (-2 : Canonical)) && correct.trace.length == 1 do
        throw (IO.userError "polynomial query lost its original cached value or actual request")
  | .error _ => throw (IO.userError "polynomial query rejected its original evaluator")
  let wrong := (Reading.request polynomial 1).run (fun _ => Reading.ofPoint polynomial 0)
  match wrong.value with
  | .ok _ => throw (IO.userError "polynomial query accepted a value for a different point")
  | .error mismatch =>
      unless decide (mismatch.expected = 1) && decide (mismatch.reported = 0) do
        throw (IO.userError "polynomial query lost its exact requested and mismatched points")
  IO.print "terminal preparation coverage: original owner replay and certified wrong-point rejection passed\n"

end TestPurelib.RootIsolation.CCL.Persistent.Terminal.Observation
