module

public import Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation
public import Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation.Independent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Independent ordered polynomial path comparisons

An explicit positional alignment retains the two original source paths.
Each corresponding segment compares its actual returned real and imaginary
frontiers and retains both original common-point budgets.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation.Independent

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation.Independent renaming
  Query → SegmentIndependent.Query, Reply → SegmentIndependent.Reply,
  RealCommon → SegmentIndependent.RealCommon, ImaginaryCommon → SegmentIndependent.ImaginaryCommon,
  Result → SegmentIndependent.Result, Failure → SegmentIndependent.Failure,
  original → SegmentIndependent.original, originalResult → SegmentIndependent.originalResult,
  computation → SegmentIndependent.computation, computationOptional → SegmentIndependent.computationOptional,
  computation_original → SegmentIndependent.computation_original,
  computationOptional_original → SegmentIndependent.computationOptional_original,
  computationUsing → SegmentIndependent.computationUsing,
  computationUsing_original → SegmentIndependent.computationUsing_original
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic

set_option genInjectivity false in
/-- A positional correspondence between two original ordered source paths. -/
inductive Alignment : Source.PolynomialPath → Source.PolynomialPath → Type where
  /-- The two empty paths correspond. -/ | nil : Alignment [] []
  /-- The two original head occurrences correspond, followed by the supplied tail correspondence. -/ | cons
      {left right : PolynomialSegment} {leftTail rightTail : Source.PolynomialPath}
      (tail : Alignment leftTail rightTail) : Alignment (left :: leftTail) (right :: rightTail)

constructive_injectivity Alignment

/-- A common-point question retains its original aligned segment occurrence. -/
@[expose] def Query : {left right : Source.PolynomialPath} → Alignment left right → Type
  | _, _, .nil => Empty
  | _, _, .cons tail => Sum SegmentIndependent.Query (Query tail)

/-- Replies retain both original source owners at each aligned occurrence. -/
@[expose] def Reply : {left right : Source.PolynomialPath} → Alignment left right → Type
  | _, _, .nil => Empty
  | _, _, @Alignment.cons left right _ _ tail =>
      Sum (SegmentIndependent.Reply left right) (Reply tail)

/-- Path-question equality uses the finite retained segment correspondence. -/
@[expose] def queryDecidableEq : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right),
    DecidableEq (Query alignment)
  | _, _, .nil => fun question => nomatch question
  | _, _, .cons tail => by
      change DecidableEq (Sum SegmentIndependent.Query (Query tail))
      letI := queryDecidableEq tail
      infer_instance

/-- Original aligned path questions have executable equality. -/
instance {left right : Source.PolynomialPath} (alignment : Alignment left right) : DecidableEq (Query alignment) :=
  queryDecidableEq alignment

/-- Optional original common-reading certificates for every aligned source occurrence. -/
@[expose] def Cache : ∀ {left right : Source.PolynomialPath} (_alignment : Alignment left right),
    RealState left → RealState right → ImaginaryState left → ImaginaryState right → Type
  | _, _, .nil, _, _, _, _ => Unit
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary =>
      Option (SegmentIndependent.RealCommon left right leftReal.1 rightReal.1) ×
      Option (SegmentIndependent.ImaginaryCommon left right
        leftImaginary.1 rightImaginary.1) ×
        Cache tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2

/-- An empty common-reading cache at every aligned original segment occurrence. -/
@[expose] def emptyCache : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right),
    Cache alignment leftReal rightReal leftImaginary rightImaginary
  | _, _, .nil, _, _, _, _ => ()
  | _, _, .cons tail, leftReal, rightReal, leftImaginary, rightImaginary =>
      (none, none, emptyCache tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2)

/-- Actual ordered segment comparisons, each retaining its two original frontier owners. -/
@[expose] def Result : ∀ {left right : Source.PolynomialPath} (_alignment : Alignment left right),
    RealState left → RealState right → ImaginaryState left → ImaginaryState right → Type
  | _, _, .nil, _, _, _, _ => Unit
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary =>
      SegmentIndependent.Result left right leftReal.1 rightReal.1
        leftImaginary.1 rightImaginary.1 × Result tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2

/-- A wrong occurrence or segment failure retains all earlier completed segment comparisons. -/
@[expose] def Failure : ∀ {left right : Source.PolynomialPath} (_alignment : Alignment left right),
    RealState left → RealState right → ImaginaryState left → ImaginaryState right → Type
  | _, _, .nil, _, _, _, _ => Empty
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary =>
      Sum (Sum SegmentIndependent.Query
          (SegmentIndependent.Failure left right leftReal.1 rightReal.1))
        (SegmentIndependent.Result left right leftReal.1 rightReal.1
          leftImaginary.1 rightImaginary.1 × Sum (Query tail)
            (Failure tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2))

/-- Original replies preserve both source owners and the retained segment occurrence. -/
@[expose] def original : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right),
    Query alignment → Reply alignment
  | _, _, .nil => fun question => nomatch question
  | _, _, @Alignment.cons left right _ _ tail => by
      change Sum SegmentIndependent.Query (Query tail) →
        Sum (SegmentIndependent.Reply left right) (Reply tail)
      intro question
      cases question with
      | inl question => exact .inl (SegmentIndependent.original left right question)
      | inr question => exact .inr (original tail question)

/-- Check a head occurrence without losing a missing enclosing reply. -/
private def headQuery {OuterQuestion OuterReply Error : Type}
    {left right : PolynomialSegment} {leftTail rightTail : Source.PolynomialPath}
    (tail : Alignment leftTail rightTail) (leftReal : RealState (left :: leftTail))
    (rightReal : RealState (right :: rightTail)) (leftImaginary : ImaginaryState (left :: leftTail))
    (rightImaginary : ImaginaryState (right :: rightTail))
    (embed : Failure (@Alignment.cons left right _ _ tail) leftReal rightReal leftImaginary rightImaginary → Error)
    (query : Query (@Alignment.cons left right _ _ tail) → Protocol OuterQuestion OuterReply
      (Except Error (Option (Reply (@Alignment.cons left right _ _ tail)))))
    (question : SegmentIndependent.Query) :
    Protocol OuterQuestion OuterReply (Except Error (Option (SegmentIndependent.Reply left right))) :=
  (query (.inl question)).map fun returned => match returned with
    | .error invalid => .error invalid
    | .ok none => .ok none
    | .ok (some (.inl reply)) => .ok (some reply)
    | .ok (some (.inr _)) => .error (embed (.inl (.inl question)))

/-- Check a tail occurrence while retaining its actual completed head comparison. -/
private def tailQuery {OuterQuestion OuterReply Error : Type}
    {left right : PolynomialSegment} {leftTail rightTail : Source.PolynomialPath}
    (tail : Alignment leftTail rightTail) (leftReal : RealState (left :: leftTail))
    (rightReal : RealState (right :: rightTail)) (leftImaginary : ImaginaryState (left :: leftTail))
    (rightImaginary : ImaginaryState (right :: rightTail))
    (embed : Failure (@Alignment.cons left right _ _ tail) leftReal rightReal leftImaginary rightImaginary → Error)
    (query : Query (@Alignment.cons left right _ _ tail) → Protocol OuterQuestion OuterReply
      (Except Error (Option (Reply (@Alignment.cons left right _ _ tail)))))
    (head : SegmentIndependent.Result left right leftReal.1 rightReal.1 leftImaginary.1 rightImaginary.1)
    (question : Query tail) :
    Protocol OuterQuestion OuterReply (Except Error (Option (Reply tail))) :=
  (query (.inr question)).map fun returned => match returned with
    | .error invalid => .error invalid
    | .ok none => .ok none
    | .ok (some (.inl _)) => .error (embed (.inr (head, .inl question)))
    | .ok (some (.inr reply)) => .ok (some reply)

/-- Compare original aligned occurrences through finite checked requests.

The error embedding retains every completed head when the tail fails. Reply
checking preserves a missing enclosing reply separately from another segment
occurrence, and a successful head passes its actual common readings onward. -/
def computationWithQuery {OuterQuestion OuterReply Error : Type} :
    ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
      (leftReal : RealState left) (rightReal : RealState right)
      (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
      (_embed : Failure alignment leftReal rightReal leftImaginary rightImaginary → Error)
      (_query : Query alignment → Protocol OuterQuestion OuterReply (Except Error (Option (Reply alignment))))
      (_cached : Cache alignment leftReal rightReal leftImaginary rightImaginary),
      Protocol OuterQuestion OuterReply
        (Except Error (Result alignment leftReal rightReal leftImaginary rightImaginary))
  | _, _, .nil, _, _, _, _, _, _, _ => .pure (.ok ())
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary,
      embed, query, cached =>
    (SegmentIndependent.computationUsing left right leftReal.1 rightReal.1
      leftImaginary.1 rightImaginary.1 (headQuery tail leftReal rightReal leftImaginary rightImaginary embed query)
      cached.1 cached.2.1).bind fun returned =>
      match returned with
      | .error invalid => .pure (.error invalid)
      | .ok (.error invalid) => .pure (.error (embed (.inl (.inr invalid))))
      | .ok (.ok head) =>
        (computationWithQuery tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2
          (fun invalid => embed (.inr (head, .inr invalid)))
          (tailQuery tail leftReal rightReal leftImaginary rightImaginary embed query head) cached.2.2).map
            fun result => result.map fun rest => (head, rest)

/-- Forward finite comparison requests while separating transport from semantic failure. -/
@[expose] def computationUsing {OuterQuestion OuterReply Transport : Type}
    {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary)
    (forward : Query alignment → Protocol OuterQuestion OuterReply
      (Except Transport (Option (Reply alignment)))) :
    Protocol OuterQuestion OuterReply (Except Transport
      (Except (Failure alignment leftReal rightReal leftImaginary rightImaginary)
        (Result alignment leftReal rightReal leftImaginary rightImaginary))) :=
  (computationWithQuery alignment leftReal rightReal leftImaginary rightImaginary Sum.inr
    (fun question => (forward question).map fun result => result.mapError Sum.inl) cached).map fun returned =>
      match returned with
      | .error (.inl invalid) => .error invalid
      | .error (.inr invalid) => .ok (.error invalid)
      | .ok result => .ok (.ok result)

/-- Decode supplied replies through the same finite aligned comparison. -/
@[expose] def computationWith {OuterReply : Type}
    {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary)
    (decode : OuterReply → Option (Reply alignment)) :
    Protocol (Query alignment) OuterReply
      (Except (Failure alignment leftReal rightReal leftImaginary rightImaginary)
        (Result alignment leftReal rightReal leftImaginary rightImaginary)) :=
  (computationUsing alignment leftReal rightReal leftImaginary rightImaginary cached
    (Transport := Empty) (fun question => (Protocol.query question).map fun reply => .ok (decode reply))).map
      fun returned => match returned with
        | .error impossible => nomatch impossible
        | .ok result => result

/-- Compare every aligned occurrence using its actual saved common readings. -/
@[expose] def computation {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary) :=
  computationWith alignment leftReal rightReal leftImaginary rightImaginary cached some

/-- Preserve a missing enclosing reply as the actual segment's typed failure. -/
@[expose] def computationOptional {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary) :=
  computationWith alignment leftReal rightReal leftImaginary rightImaginary cached id

/-- Canonical common readings for every original aligned segment occurrence. -/
@[expose] def originalResult : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right),
    Result alignment leftReal rightReal leftImaginary rightImaginary
  | _, _, .nil, _, _, _, _ => ()
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary =>
      ⟨SegmentIndependent.originalResult left right leftReal.1 rightReal.1
        leftImaginary.1 rightImaginary.1,
        originalResult tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2⟩

/-- Retain every actual returned segment comparison for another request on these exact frontiers. -/
@[expose] def cacheOf : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right),
    Result alignment leftReal rightReal leftImaginary rightImaginary →
      Cache alignment leftReal rightReal leftImaginary rightImaginary
  | _, _, .nil, _, _, _, _, _ => ()
  | _, _, .cons tail, leftReal, rightReal, leftImaginary, rightImaginary, result =>
      (some result.1.real, some result.1.imaginary,
        cacheOf tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 result.2)

/-- Sufficient retained comparisons return the actual result and an empty trace. -/
theorem computationWithQuery_reused {OuterQuestion OuterReply Error : Type} :
    ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
      (leftReal : RealState left) (rightReal : RealState right)
      (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
      (embed : Failure alignment leftReal rightReal leftImaginary rightImaginary → Error)
      (query : Query alignment → Protocol OuterQuestion OuterReply (Except Error (Option (Reply alignment))))
      (result : Result alignment leftReal rightReal leftImaginary rightImaginary)
      (oracle : OuterQuestion → OuterReply),
      (computationWithQuery alignment leftReal rightReal leftImaginary rightImaginary embed query
        (cacheOf alignment leftReal rightReal leftImaginary rightImaginary result)).run oracle = ⟨.ok result, []⟩
  | _, _, .nil, _, _, _, _, _, _, result, _ => by cases result; rfl
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary,
      embed, query, result, oracle => by
    cases result with
    | mk head rest =>
      cases head with
      | mk real imaginary =>
        have remaining := computationWithQuery_reused tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2
          (fun invalid => embed (.inr (⟨real, imaginary⟩, .inr invalid)))
          (tailQuery tail leftReal rightReal leftImaginary rightImaginary embed query ⟨real, imaginary⟩) rest oracle
        simp only [cacheOf, computationWithQuery]
        apply Basic.Execution.ext
        · rw [Protocol.bind_run_value]
          change ((computationWithQuery tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 _ _
            (cacheOf tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 rest)).map _ |>.run oracle).value = _
          rw [Protocol.map_run_value, remaining]
          rfl
        · rw [Protocol.bind_run_trace]
          change [] ++ ((computationWithQuery tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 _ _
            (cacheOf tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 rest)).map _ |>.run oracle).trace = []
          rw [Protocol.map_run_trace, remaining]
          rfl

/-- A repeated comparison reuses all returned common readings without a source request. -/
theorem computationOptional_reused {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (result : Result alignment leftReal rightReal leftImaginary rightImaginary)
    (oracle : Query alignment → Option (Reply alignment)) :
    (computationOptional alignment leftReal rightReal leftImaginary rightImaginary
      (cacheOf alignment leftReal rightReal leftImaginary rightImaginary result)).run oracle = ⟨.ok result, []⟩ := by
  unfold computationOptional computationWith computationUsing
  apply Basic.Execution.ext
  · rw [Protocol.map_run_value, Protocol.map_run_value, computationWithQuery_reused]
  · rw [Protocol.map_run_trace, Protocol.map_run_trace, computationWithQuery_reused]

/-- Original checked replies return all original ordered common readings. -/
theorem computationWithQuery_original {OuterQuestion OuterReply Error : Type} :
    ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
      (leftReal : RealState left) (rightReal : RealState right)
      (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
      (embed : Failure alignment leftReal rightReal leftImaginary rightImaginary → Error)
      (query : Query alignment → Protocol OuterQuestion OuterReply (Except Error (Option (Reply alignment))))
      (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary)
      (oracle : OuterQuestion → OuterReply)
      (_agrees : ∀ question, ((query question).run oracle).value = .ok (some (original alignment question))),
      ((computationWithQuery alignment leftReal rightReal leftImaginary rightImaginary embed query cached).run
        oracle).value = .ok (originalResult alignment leftReal rightReal leftImaginary rightImaginary)
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary,
      embed, query, cached, oracle, agrees => by
    unfold computationWithQuery
    rw [Protocol.bind_run_value]
    have head := SegmentIndependent.computationUsing_original left right leftReal.1 rightReal.1
      leftImaginary.1 rightImaginary.1
      (headQuery tail leftReal rightReal leftImaginary rightImaginary embed query) cached.1 cached.2.1 oracle
      (by
        intro question
        unfold headQuery
        rewrite [Protocol.map_run_value]
        erw [agrees (.inl question)]
        rfl)
    rw [head]
    dsimp only
    rw [Protocol.map_run_value]
    rw [computationWithQuery_original tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2
      (fun invalid => embed (.inr (SegmentIndependent.originalResult left right leftReal.1 rightReal.1
        leftImaginary.1 rightImaginary.1, .inr invalid)))
      (tailQuery tail leftReal rightReal leftImaginary rightImaginary embed query
        (SegmentIndependent.originalResult left right leftReal.1 rightReal.1 leftImaginary.1 rightImaginary.1))
      cached.2.2 oracle (by
        intro question
        unfold tailQuery
        rewrite [Protocol.map_run_value]
        erw [agrees (.inr question)]
        rfl)]
    rfl

/-- Original forwarding preserves the complete returned ordered comparison. -/
theorem computationUsing_original {OuterQuestion OuterReply Transport : Type}
    {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary)
    (forward : Query alignment → Protocol OuterQuestion OuterReply
      (Except Transport (Option (Reply alignment))))
    (oracle : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((forward question).run oracle).value = .ok (some (original alignment question))) :
    ((computationUsing alignment leftReal rightReal leftImaginary rightImaginary cached forward).run oracle).value =
      .ok (.ok (originalResult alignment leftReal rightReal leftImaginary rightImaginary)) := by
  unfold computationUsing
  rw [Protocol.map_run_value, computationWithQuery_original alignment leftReal rightReal leftImaginary
    rightImaginary _ _ cached oracle (by intro question; rw [Protocol.map_run_value, agrees]; rfl)]

/-- Original replies recover both original ordered path comparisons. -/
theorem computation_original {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary) :
    ((computation alignment leftReal rightReal leftImaginary rightImaginary cached).run
      (original alignment)).value = .ok (originalResult alignment leftReal rightReal leftImaginary rightImaginary) := by
  unfold computation computationWith
  rw [Protocol.map_run_value, computationUsing_original alignment leftReal rightReal leftImaginary
    rightImaginary cached _ (original alignment) (by intro; rfl)]

/-- Original optional replies recover the same complete ordered path comparisons. -/
theorem computationOptional_original {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary) :
    ((computationOptional alignment leftReal rightReal leftImaginary rightImaginary cached).run
      (fun question => some (original alignment question))).value =
      .ok (originalResult alignment leftReal rightReal leftImaginary rightImaginary) := by
  unfold computationOptional computationWith
  rw [Protocol.map_run_value, computationUsing_original alignment leftReal rightReal leftImaginary
    rightImaginary cached _ (fun question => some (original alignment question)) (by intro; rfl)]

/-- Original replies outside the actual common-point trace preserve the complete execution. -/
theorem payload_erasure {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary) {Payload : Type}
    (oracle : Query alignment → Reply alignment)
    (payload : Payload) (outside : Payload → Query alignment → Reply alignment) :
    let program := computation alignment leftReal rightReal leftImaginary rightImaginary cached
    program.run (Boundary.Trace.overlay (program.run oracle).trace (outside payload)) =
      program.run oracle := by
  let program := computation alignment leftReal rightReal leftImaginary rightImaginary cached
  exact program.annotation_erasure oracle payload outside

/-- Exact replay preserves all actual aligned occurrences, common readings and typed failures. -/
theorem replay {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (cached : Cache alignment leftReal rightReal leftImaginary rightImaginary)
    (oracle : Query alignment → Reply alignment) :
    let program := computation alignment leftReal rightReal leftImaginary rightImaginary cached
    program.replayExact (program.run oracle).trace = .ok (program.run oracle).value := by
  let program := computation alignment leftReal rightReal leftImaginary rightImaginary cached
  exact program.replayExact_run oracle

/-- Sum the actual real-coordinate widths and common-point budgets in aligned path order. -/
@[expose] def realBudget : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right),
    Result alignment leftReal rightReal leftImaginary rightImaginary → Purelib.Data.Rat.Fraction.Rational
  | _, _, .nil, _, _, _, _, _ => 0
  | _, _, .cons tail, leftReal, rightReal, leftImaginary, rightImaginary, result =>
      (integralBound leftReal.1.1.cells).width + (integralBound rightReal.1.1.cells).width +
        result.1.real.val.pointBudget + realBudget tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 result.2

/-- Sum the actual imaginary-coordinate widths and common-point budgets in aligned path order. -/
@[expose] def imaginaryBudget : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right),
    Result alignment leftReal rightReal leftImaginary rightImaginary → Purelib.Data.Rat.Fraction.Rational
  | _, _, .nil, _, _, _, _, _ => 0
  | _, _, .cons tail, leftReal, rightReal, leftImaginary, rightImaginary, result =>
      (integralBound leftImaginary.1.1.cells).width + (integralBound rightImaginary.1.1.cells).width +
        result.1.imaginary.val.pointBudget +
          imaginaryBudget tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2 result.2

/-- Actual aligned real common-point budgets pay for the difference of the two original path samples. -/
theorem real_difference_le : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (result : Result alignment leftReal rightReal leftImaginary rightImaginary)
    (first : CompiledCells left) (second : CompiledCells right),
    Fraction.abs (first.sample.re - second.sample.re) ≤
      realBudget alignment leftReal rightReal leftImaginary rightImaginary result
  | _, _, .nil, _, _, _, _, _, .nil, .nil => by
      change Fraction.abs ((0 : Fraction.Rational) - 0) ≤ 0
      decide
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary, result,
      .cons first firstTail, .cons second secondTail => by
      have head := SegmentIndependent.Result.real_difference_le left right
        leftReal.1 rightReal.1 leftImaginary.1 rightImaginary.1 result.1 first second
      have rest := real_difference_le tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2
        result.2 firstTail secondTail
      change Fraction.abs ((first.sample + firstTail.sample).re - (second.sample + secondTail.sample).re) ≤ _
      rw [Basic.add_re, Basic.add_re]
      have split : first.sample.re + firstTail.sample.re - (second.sample.re + secondTail.sample.re) =
          (first.sample.re - second.sample.re) + (firstTail.sample.re - secondTail.sample.re) := by ring1
      rw [split]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Fraction.Order.Arithmetic.add_le_add_direct head rest)

/-- Actual aligned imaginary common-point budgets pay for the difference of the two original path samples. -/
theorem imaginary_difference_le : ∀ {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (result : Result alignment leftReal rightReal leftImaginary rightImaginary)
    (first : CompiledCells left) (second : CompiledCells right),
    Fraction.abs (first.sample.im - second.sample.im) ≤
      imaginaryBudget alignment leftReal rightReal leftImaginary rightImaginary result
  | _, _, .nil, _, _, _, _, _, .nil, .nil => by
      change Fraction.abs ((0 : Fraction.Rational) - 0) ≤ 0
      decide
  | _, _, @Alignment.cons left right _ _ tail, leftReal, rightReal, leftImaginary, rightImaginary, result,
      .cons first firstTail, .cons second secondTail => by
      have head := SegmentIndependent.Result.imaginary_difference_le left right
        leftReal.1 rightReal.1 leftImaginary.1 rightImaginary.1 result.1 first second
      have rest := imaginary_difference_le tail leftReal.2 rightReal.2 leftImaginary.2 rightImaginary.2
        result.2 firstTail secondTail
      change Fraction.abs ((first.sample + firstTail.sample).im - (second.sample + secondTail.sample).im) ≤ _
      rw [Basic.add_im, Basic.add_im]
      have split : first.sample.im + firstTail.sample.im - (second.sample.im + secondTail.sample.im) =
          (first.sample.im - second.sample.im) + (firstTail.sample.im - secondTail.sample.im) := by ring1
      rw [split]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Fraction.Order.Arithmetic.add_le_add_direct head rest)

/-- Both actual aligned coordinate budgets pay for the two original Gaussian path samples. -/
theorem samples_normSq_le {left right : Source.PolynomialPath} (alignment : Alignment left right)
    (leftReal : RealState left) (rightReal : RealState right)
    (leftImaginary : ImaginaryState left) (rightImaginary : ImaginaryState right)
    (result : Result alignment leftReal rightReal leftImaginary rightImaginary)
    (first : CompiledCells left) (second : CompiledCells right) :
    Norm.Basic.normSq (first.sample - second.sample) ≤
      (realBudget alignment leftReal rightReal leftImaginary rightImaginary result) ^ 2 +
      (imaginaryBudget alignment leftReal rightReal leftImaginary rightImaginary result) ^ 2 :=
  Norm.Coordinates.sub_normSq_le first.sample second.sample _ _
    (real_difference_le alignment leftReal rightReal leftImaginary rightImaginary result first second)
    (imaginary_difference_le alignment leftReal rightReal leftImaginary rightImaginary result first second)

end Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation.Independent

end
