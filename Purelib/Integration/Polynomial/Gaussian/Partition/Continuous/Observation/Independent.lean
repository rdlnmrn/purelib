module

public import Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation
public import Purelib.Integration.Cell.Source.Comparison.Observation
import Purelib.Data.Gaussian.Norm.Coordinates
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Independent polynomial segment observations

Two original oriented segments retain their own real and imaginary source
frontiers. Their common-point queries keep the actual coordinate budgets;
no equality between the source owners is assumed.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation.Independent

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic
open Purelib.Integration.SourceFrontier
open Purelib.Integration.SourceFrontier.Comparison

variable (left right : PolynomialSegment) (leftReal : RealState left) (rightReal : RealState right)
  (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)

/-- Real common readings retain both actual returned source frontiers. -/
abbrev RealCommon := Comparison.Observation.Certified leftReal.1 rightReal.1

/-- Imaginary common readings retain both actual returned source frontiers. -/
abbrev ImaginaryCommon := Comparison.Observation.Certified leftImaginary.1 rightImaginary.1

/-- A real or imaginary common-point source request. -/
abbrev Query := Sum Comparison.Observation.Query Comparison.Observation.Query

/-- A reply retains the original coordinate and source owner. -/
abbrev Reply := Sum (Comparison.Observation.Reply (projected left).eval (projected right).eval)
  (Comparison.Observation.Reply (projectedIm left).eval (projectedIm right).eval)

set_option genInjectivity false in
/-- A wrong coordinate or source reply, retaining completed real work. -/
inductive Failure where
  /-- An enclosing operation did not provide a source reply to the real request. -/ | realOuter
      (question : Comparison.Observation.Query)
  /-- A real request received an imaginary reply. -/ | realOwner (question : Comparison.Observation.Query)
  /-- A real-coordinate common-point reply was rejected. -/ | real (invalid : Comparison.Observation.Failure)
  /-- An enclosing operation did not provide a source reply to the imaginary request. -/ | imaginaryOuter
      (real : RealCommon left right leftReal rightReal) (question : Comparison.Observation.Query)
  /-- An imaginary request received a real reply. -/ | imaginaryOwner
      (real : RealCommon left right leftReal rightReal) (question : Comparison.Observation.Query)
  /-- An imaginary-coordinate common-point reply was rejected. -/ | imaginary
      (real : RealCommon left right leftReal rightReal) (invalid : Comparison.Observation.Failure)

constructive_injectivity Failure

set_option genInjectivity false in
/-- Returned real and imaginary common readings with their actual point budgets. -/
structure Result where
  /-- The returned common real-coordinate readings. -/ real : RealCommon left right leftReal rightReal
  /-- The returned common imaginary-coordinate readings. -/ imaginary :
    ImaginaryCommon left right leftImaginary rightImaginary

constructive_injectivity Result

/-- Answer each original coordinate and source owner with its exact finite point. -/
@[expose] def original : Query → Reply left right
  | .inl question =>
      .inl (Comparison.Observation.originalReply (projected left).eval (projected right).eval question)
  | .inr question =>
      .inr (Comparison.Observation.originalReply (projectedIm left).eval (projectedIm right).eval question)

/-- Reuse the actual certified common reading or acquire it through finite checked replies.

The common-point owner assembles the comparison from the actual returned
readings. The supplied protocol retains their ordered outer exchanges;
transport and source-validation failures remain distinct. -/
@[expose] def comparisonUsing {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (handler : Comparison.Observation.Query → Protocol OuterQuestion OuterReply
      (Except Error (Comparison.Observation.Reply leftSource rightSource)))
    (leftFrontier : SourceFrontier leftSource) (rightFrontier : SourceFrontier rightSource)
    (cached : Option (Comparison.Observation.Certified leftFrontier rightFrontier)) :
    Protocol OuterQuestion OuterReply
      (Except Error (Except Comparison.Observation.Failure
        (Comparison.Observation.Certified leftFrontier rightFrontier))) :=
  match cached with
  | some saved => .pure (.ok (.ok saved))
  | none => (Comparison.Observation.certifiedWith handler id leftFrontier rightFrontier).map fun returned =>
      returned.map Basic.Execution.value

/-- Original source answers recover the complete original certified common readings. -/
theorem comparisonUsing_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (handler : Comparison.Observation.Query → Protocol OuterQuestion OuterReply
      (Except Error (Comparison.Observation.Reply leftSource rightSource)))
    (leftFrontier : SourceFrontier leftSource) (rightFrontier : SourceFrontier rightSource)
    (cached : Option (Comparison.Observation.Certified leftFrontier rightFrontier))
    (oracle : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((handler question).run oracle).value =
      .ok (Comparison.Observation.originalReply leftSource rightSource question)) :
    ((comparisonUsing handler leftFrontier rightFrontier cached).run oracle).value =
      .ok (.ok ⟨commonReadings leftFrontier rightFrontier, rfl⟩) := by
  cases cached with
  | some saved =>
      change Except.ok (Except.ok saved) = Except.ok (Except.ok ⟨commonReadings leftFrontier rightFrontier, rfl⟩)
      apply congrArg Except.ok
      apply congrArg Except.ok
      apply Subtype.ext
      exact saved.property
  | none =>
      change ((Comparison.Observation.certifiedWith handler id leftFrontier rightFrontier).run oracle).value.map
        Basic.Execution.value = _
      exact Comparison.Observation.certifiedWith_answer handler id leftFrontier rightFrontier oracle
        (fun point => .inl (Comparison.Observation.originalPoint leftSource point))
        (fun point => .inr (Comparison.Observation.originalPoint rightSource point))
        (Comparison.Observation.originalPoint leftSource) (Comparison.Observation.originalPoint rightSource)
        (fun point => agrees (.inl point)) (fun _ => rfl) (fun _ => rfl)
        (fun point => agrees (.inr point)) (fun _ => rfl) (fun _ => rfl)

/-- Forward a real common-point query and check its enclosing coordinate operation. -/
@[expose] def realHandlerUsing {OuterQuestion OuterReply Transport : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Transport (Option (Reply left right))))
    (question : Comparison.Observation.Query) :
    Protocol OuterQuestion OuterReply (Except (Sum Transport (Failure left right leftReal rightReal))
      (Comparison.Observation.Reply (projected left).eval (projected right).eval)) :=
  (forward (.inl question)).map fun returned => match returned with
    | .error invalid => .error (.inl invalid)
    | .ok none => .error (.inr (.realOuter question))
    | .ok (some (.inl point)) => .ok point
    | .ok (some (.inr _)) => .error (.inr (.realOwner question))

/-- Forward an imaginary query while retaining the actual completed real comparison. -/
@[expose] def imaginaryHandlerUsing {OuterQuestion OuterReply Transport : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Transport (Option (Reply left right))))
    (real : RealCommon left right leftReal rightReal) (question : Comparison.Observation.Query) :
    Protocol OuterQuestion OuterReply (Except (Sum Transport (Failure left right leftReal rightReal))
      (Comparison.Observation.Reply (projectedIm left).eval (projectedIm right).eval)) :=
  (forward (.inr question)).map fun returned => match returned with
    | .error invalid => .error (.inl invalid)
    | .ok none => .error (.inr (.imaginaryOuter real question))
    | .ok (some (.inl _)) => .error (.inr (.imaginaryOwner real question))
    | .ok (some (.inr point)) => .ok point

/-- Compare the original coordinate frontiers through supplied finite checked replies.

The real comparison completes before any imaginary request. Cache hits use
the actual retained common readings; every failure stops at its original
query, and imaginary failures retain the completed real comparison. -/
@[expose] def computationUsing {OuterQuestion OuterReply Transport : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Transport (Option (Reply left right))))
    (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    Protocol OuterQuestion OuterReply (Except Transport (Except (Failure left right leftReal rightReal)
      (Result left right leftReal rightReal leftImaginary rightImaginary))) :=
  Protocol.bind (comparisonUsing (realHandlerUsing left right leftReal rightReal forward)
    leftReal.1 rightReal.1 realCache) fun first => match first with
    | .error (.inl invalid) => .pure (.error invalid)
    | .error (.inr invalid) => .pure (.ok (.error invalid))
    | .ok (.error invalid) => .pure (.ok (.error (.real invalid)))
    | .ok (.ok real) =>
        Protocol.map (fun returned => match returned with
          | .error (.inl invalid) => .error invalid
          | .error (.inr invalid) => .ok (.error invalid)
          | .ok (.error invalid) => .ok (.error (.imaginary real invalid))
          | .ok (.ok imaginary) => .ok (.ok ⟨real, imaginary⟩))
        (comparisonUsing (imaginaryHandlerUsing left right leftReal rightReal forward real)
          leftImaginary.1 rightImaginary.1 imaginaryCache)

/-- Compare coordinate frontiers using a finite enclosing-operation reply decoder. -/
@[expose] def computationWith {OuterReply : Type} (decode : OuterReply → Option (Reply left right))
    (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    Protocol Query OuterReply (Except (Failure left right leftReal rightReal)
      (Result left right leftReal rightReal leftImaginary rightImaginary)) :=
  (computationUsing left right leftReal rightReal leftImaginary rightImaginary (Transport := Empty)
    (fun question => (Protocol.query question).map fun returned => .ok (decode returned)) realCache imaginaryCache).map
      fun returned => match returned with
        | .error impossible => nomatch impossible
        | .ok result => result

/-- Compare actual independently owned coordinate frontiers through their common-point requests. -/
@[expose] def computation (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    Protocol Query (Reply left right) (Except (Failure left right leftReal rightReal)
      (Result left right leftReal rightReal leftImaginary rightImaginary)) :=
  computationWith left right leftReal rightReal leftImaginary rightImaginary some realCache imaginaryCache

/-- Observe the same branches when an enclosing operation can return no coordinate reply. -/
@[expose] def computationOptional (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    Protocol Query (Option (Reply left right)) (Except (Failure left right leftReal rightReal)
      (Result left right leftReal rightReal leftImaginary rightImaginary)) :=
  computationWith left right leftReal rightReal leftImaginary rightImaginary id realCache imaginaryCache

/-- The canonical two-coordinate comparison of the actual original segment frontiers. -/
@[expose] def originalResult : Result left right leftReal rightReal leftImaginary rightImaginary :=
  ⟨⟨commonReadings leftReal.1 rightReal.1, rfl⟩, ⟨commonReadings leftImaginary.1 rightImaginary.1, rfl⟩⟩

/-- Matching original forwarded replies recover both original coordinate comparisons. -/
theorem computationUsing_original {OuterQuestion OuterReply Transport : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Transport (Option (Reply left right))))
    (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary))
    (oracle : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((forward question).run oracle).value = .ok (some (original left right question))) :
    ((computationUsing left right leftReal rightReal leftImaginary rightImaginary forward
      realCache imaginaryCache).run oracle).value =
        .ok (.ok (originalResult left right leftReal rightReal leftImaginary rightImaginary)) := by
  have realAnswers : ∀ question,
      ((realHandlerUsing left right leftReal rightReal forward question).run oracle).value =
        .ok (Comparison.Observation.originalReply (projected left).eval (projected right).eval question) := by
    intro question
    unfold realHandlerUsing
    rw [Protocol.map_run_value, agrees]
    rfl
  let real : RealCommon left right leftReal rightReal := ⟨commonReadings leftReal.1 rightReal.1, rfl⟩
  have imaginaryAnswers : ∀ question,
      ((imaginaryHandlerUsing left right leftReal rightReal forward real question).run oracle).value =
        .ok (Comparison.Observation.originalReply (projectedIm left).eval (projectedIm right).eval question) := by
    intro question
    unfold imaginaryHandlerUsing
    rw [Protocol.map_run_value, agrees]
    rfl
  unfold computationUsing
  rw [Protocol.bind_run_value,
    comparisonUsing_original _ leftReal.1 rightReal.1 realCache oracle realAnswers]
  dsimp only
  rw [Protocol.map_run_value,
    comparisonUsing_original _ leftImaginary.1 rightImaginary.1 imaginaryCache oracle imaginaryAnswers]
  rfl

/-- Both retained common readings complete without forwarding any source query. -/
theorem computationUsing_reused {OuterQuestion OuterReply Transport : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Transport (Option (Reply left right))))
    (real : RealCommon left right leftReal rightReal)
    (imaginary : ImaginaryCommon left right leftImaginary rightImaginary) :
    computationUsing left right leftReal rightReal leftImaginary rightImaginary forward (some real) (some imaginary) =
      .pure (.ok (.ok ⟨real, imaginary⟩)) := rfl

/-- Original replies recover both complete original common readings. -/
theorem computation_original (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    ((computation left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache).run
      (original left right)).value =
        .ok (originalResult left right leftReal rightReal leftImaginary rightImaginary) := by
  unfold computation computationWith
  rw [Protocol.map_run_value, computationUsing_original left right leftReal rightReal leftImaginary rightImaginary
    _ realCache imaginaryCache (original left right) (by intro; rfl)]

/-- Original optional replies recover the same complete common readings. -/
theorem computationOptional_original (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) :
    ((computationOptional left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache).run
      (fun question => some (original left right question))).value =
        .ok (originalResult left right leftReal rightReal leftImaginary rightImaginary) := by
  unfold computationOptional computationWith
  rw [Protocol.map_run_value, computationUsing_original left right leftReal rightReal leftImaginary rightImaginary
    _ realCache imaginaryCache (fun question => some (original left right question)) (by intro; rfl)]

/-- Reusing both certified common comparisons makes no source request. -/
theorem computation_reused (real : RealCommon left right leftReal rightReal)
    (imaginary : ImaginaryCommon left right leftImaginary rightImaginary) (oracle : Query → Reply left right) :
    ((computation left right leftReal rightReal leftImaginary rightImaginary (some real) (some imaginary)).run
      oracle).trace = [] := rfl

/-- The actual real common readings pay for the two original segment samples. -/
theorem Result.real_difference_le (result : Result left right leftReal rightReal leftImaginary rightImaginary)
    (first : Segment.CompiledSegment left) (second : Segment.CompiledSegment right) :
    Fraction.abs (first.sample.re - second.sample.re) ≤
      (integralBound leftReal.1.cells).width + (integralBound rightReal.1.cells).width + result.real.val.pointBudget :=
  result.real.val.answers_difference_le first.sample.re second.sample.re
    (Partition.Continuous.compiled_state_contains first leftReal)
    (Partition.Continuous.compiled_state_contains second rightReal)

/-- The actual imaginary common readings pay for the two original segment samples. -/
theorem Result.imaginary_difference_le (result : Result left right leftReal rightReal leftImaginary rightImaginary)
    (first : Segment.CompiledSegment left) (second : Segment.CompiledSegment right) :
    Fraction.abs (first.sample.im - second.sample.im) ≤
      (integralBound leftImaginary.1.cells).width + (integralBound rightImaginary.1.cells).width +
        result.imaginary.val.pointBudget :=
  result.imaginary.val.answers_difference_le first.sample.im second.sample.im
    (Partition.Continuous.compiled_im_state_contains first leftImaginary)
    (Partition.Continuous.compiled_im_state_contains second rightImaginary)

/-- Coordinate widths and point budgets bound the original segment samples' squared difference. -/
theorem Result.samples_normSq_le (result : Result left right leftReal rightReal leftImaginary rightImaginary)
    (first : Segment.CompiledSegment left) (second : Segment.CompiledSegment right) :
    Norm.Basic.normSq (first.sample - second.sample) ≤
      ((integralBound leftReal.1.cells).width + (integralBound rightReal.1.cells).width +
        result.real.val.pointBudget) ^ 2 +
      ((integralBound leftImaginary.1.cells).width + (integralBound rightImaginary.1.cells).width +
        result.imaginary.val.pointBudget) ^ 2 := by
  exact Norm.Coordinates.sub_normSq_le first.sample second.sample _ _
    (Result.real_difference_le left right leftReal rightReal leftImaginary rightImaginary result first second)
    (Result.imaginary_difference_le left right leftReal rightReal leftImaginary rightImaginary result first second)

/-- Replay preserves both returned common readings and any typed failure. -/
theorem replay (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary))
    (oracle : Query → Reply left right) :
    let program := computation left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache
    program.replayExact (program.run oracle).trace = .ok (program.run oracle).value := by
  let program := computation left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache
  exact program.replayExact_run oracle

/-- Replies outside the actual coordinate requests preserve the complete result and ordered trace. -/
theorem payload_erasure (realCache : Option (RealCommon left right leftReal rightReal))
    (imaginaryCache : Option (ImaginaryCommon left right leftImaginary rightImaginary)) {Payload : Type}
    (payload : Payload) (outside : Payload → Query → Reply left right) :
    let program := computation left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache
    program.run (Boundary.Trace.overlay (program.run (original left right)).trace (outside payload)) =
      program.run (original left right) := by
  let program := computation left right leftReal rightReal leftImaginary rightImaginary realCache imaginaryCache
  exact program.annotation_erasure (original left right) payload outside

end Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation.Independent

end
