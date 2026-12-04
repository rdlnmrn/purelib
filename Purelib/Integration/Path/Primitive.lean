module

public import Purelib.Data.List.Path
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Integration.Program.Comparison
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Coherence.Addition
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Data.Gaussian.Basic
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
public import Purelib.Integration.Path.Lifted.Model
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-! Ordered primitive paths retain their exact coherent endpoints and original
integration programs. Their boundary certificates compare the retained endpoint
names and integral outputs without replacing either owner. -/

public section

namespace Purelib.Integration.Path.Primitive

open Purelib.Approximation.Gaussian
open Purelib.Integration.Path
open Purelib
open Purelib.Riemann.Periods

/-- The coherent difference of the original finish and start values, formed as negative start plus finish. -/
@[expose] def primitiveDifference (start finish : CoherentNamed) : CoherentNamed :=
  CoherentNamed.add
    (CoherentNamed.neg start) finish

/-- An original value's difference from itself is coherently equivalent to exact zero.

The finite comparison retains the same coherent value as both endpoints and
uses its additive cancellation certificate at every requested tolerance. -/
@[expose] def primitiveDifference_self_zero (value : CoherentNamed) :
    Equivalence.NamedEquivalent (primitiveDifference value value).name
      (CoherentNamed.Coherence.exact 0).name := by
  simpa only [primitiveDifference,
    CoherentNamed.add,
    CoherentNamed.neg,
    CoherentNamed.Coherence.exact] using
    Arithmetic.Neg.coherentAdd_neg_left value

/-- Compare endpoint differences after identifying the original finishing names.

The starting name is retained literally. The comparison changes only the
finishing occurrence through its supplied operational identification. -/
@[expose] def primitiveDifference_finish_respects
    (start left right : CoherentNamed)
    (finish : Equivalence.NamedEquivalent left.name right.name) :
    Equivalence.NamedEquivalent (primitiveDifference start left).name
      (primitiveDifference start right).name :=
  Congruence.coherentAdd_respects
    (CoherentNamed.neg start) (CoherentNamed.neg start)
    left right (Equivalence.NamedEquivalent.refl _) finish

/-- Compare original primitive endpoint differences using both original endpoint identifications. -/
@[expose] def primitiveDifference_respects
    (leftStart rightStart leftFinish rightFinish : CoherentNamed)
    (start : Equivalence.NamedEquivalent leftStart.name rightStart.name)
    (finish : Equivalence.NamedEquivalent leftFinish.name rightFinish.name) :
    Equivalence.NamedEquivalent (primitiveDifference leftStart leftFinish).name
      (primitiveDifference rightStart rightFinish).name :=
  Congruence.coherentAdd_respects
    (CoherentNamed.neg leftStart) (CoherentNamed.neg rightStart)
    leftFinish rightFinish (Coherent.Additive.coherentNeg_respects _ _ start) finish

/-- Add original endpoint differences by adding both original starts and both original finishes.

The comparison retains all four names. Finite additive interchange and the
original negation-of-sum law identify the two actual stateful expressions.
-/
def primitiveDifference_add (leftStart leftFinish rightStart rightFinish : CoherentNamed) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (primitiveDifference leftStart leftFinish)
        (primitiveDifference rightStart rightFinish)).name
      (primitiveDifference (CoherentNamed.add leftStart rightStart)
        (CoherentNamed.add leftFinish rightFinish)).name := by
  let negativeLeft := CoherentNamed.neg leftStart
  let negativeRight := CoherentNamed.neg rightStart
  let sumFinish := CoherentNamed.add leftFinish rightFinish
  let sumStart := CoherentNamed.add leftStart rightStart
  have interchange : Equivalence.NamedEquivalent
      (CoherentNamed.add (primitiveDifference leftStart leftFinish)
        (primitiveDifference rightStart rightFinish)).name
      (CoherentNamed.add (CoherentNamed.add negativeLeft negativeRight) sumFinish).name :=
    Coherent.Additive.coherentAdd_interchange negativeLeft leftFinish negativeRight rightFinish
  have negation : Equivalence.NamedEquivalent
      (CoherentNamed.add negativeLeft negativeRight).name (CoherentNamed.neg sumStart).name :=
    Coherent.Additive.coherentNeg_add leftStart rightStart
  exact interchange.trans (Congruence.coherentAdd_respects
    (CoherentNamed.add negativeLeft negativeRight) (CoherentNamed.neg sumStart)
    sumFinish sumFinish negation (Equivalence.NamedEquivalent.refl sumFinish.name))

/-- Adding original endpoint-compatible primitive differences is equivalent to the outer endpoint difference.

The comparison retains the exact three coherent names and composes their original additive and cancellation
certificates. -/
@[expose] def primitiveDifference_compose (start middle finish : CoherentNamed) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add
        (primitiveDifference start middle)
        (primitiveDifference middle finish)).name
      (primitiveDifference start finish).name := by
  let negativeStart := CoherentNamed.neg start
  let negativeMiddle := CoherentNamed.neg middle
  let middleFinish := CoherentNamed.add
    negativeMiddle finish
  have associate : Equivalence.NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.add negativeStart middle)
        middleFinish).name
      (CoherentNamed.add negativeStart
        (CoherentNamed.add middle
          middleFinish)).name :=
    Arithmetic.Add.coherentAdd_assoc
      negativeStart middle middleFinish
  have exposeCancellation : Equivalence.NamedEquivalent
      (CoherentNamed.add middle middleFinish).name
      (CoherentNamed.add
        (CoherentNamed.add middle negativeMiddle)
        finish).name :=
    Equivalence.NamedEquivalent.symm (by
      simpa only [middleFinish,
        CoherentNamed.add] using
        Arithmetic.Add.coherentAdd_assoc
          middle negativeMiddle finish)
  let zero := CoherentNamed.Coherence.exact 0
  have cancellation : Equivalence.NamedEquivalent
      (CoherentNamed.add middle negativeMiddle).name
      zero.name := by
    simpa only [negativeMiddle, zero,
      CoherentNamed.neg,
      CoherentNamed.Coherence.exact,
      CoherentNamed.add] using
      Arithmetic.Neg.coherentAdd_neg_right middle
  have removeCancellation : Equivalence.NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.add middle negativeMiddle)
        finish).name
      finish.name :=
    Equivalence.NamedEquivalent.trans
      (Congruence.coherentAdd_respects
        (CoherentNamed.add middle negativeMiddle)
        zero finish finish cancellation
        (Equivalence.NamedEquivalent.refl finish.name))
      (Arithmetic.Add.coherentAdd_zero_left finish)
  have reduceTail : Equivalence.NamedEquivalent
      (CoherentNamed.add middle middleFinish).name
      finish.name :=
    Equivalence.NamedEquivalent.trans exposeCancellation
      removeCancellation
  have reduceUnderStart : Equivalence.NamedEquivalent
      (CoherentNamed.add negativeStart
        (CoherentNamed.add middle middleFinish)).name
      (CoherentNamed.add
        negativeStart finish).name :=
    Congruence.coherentAdd_respects
      negativeStart negativeStart
      (CoherentNamed.add middle middleFinish)
      finish
      (Equivalence.NamedEquivalent.refl negativeStart.name)
      reduceTail
  simpa only [primitiveDifference, negativeStart, negativeMiddle,
    middleFinish, CoherentNamed.add,
    CoherentNamed.neg] using
    Equivalence.NamedEquivalent.trans associate reduceUnderStart

/-- An original increment is equivalent to the difference from the original start to start plus that increment.

The retained start and increment supply both endpoint names. The comparison
keeps the same increment owner while cancelling only the repeated start. -/
@[expose] def increment_eq_primitiveDifference (start increment : CoherentNamed) :
    Equivalence.NamedEquivalent increment.name
      (primitiveDifference start
        (CoherentNamed.add start increment)).name := by
  let negativeStart := CoherentNamed.neg start
  let zero := CoherentNamed.Coherence.exact 0
  let cancellation := CoherentNamed.add
    negativeStart start
  have begin : Equivalence.NamedEquivalent increment.name
      (CoherentNamed.add zero increment).name :=
    Equivalence.NamedEquivalent.symm
      (Arithmetic.Add.coherentAdd_zero_left increment)
  have exposeCancellation : Equivalence.NamedEquivalent
      (CoherentNamed.add zero increment).name
      (CoherentNamed.add
        cancellation increment).name :=
    Congruence.coherentAdd_respects
      zero cancellation increment increment
      (Equivalence.NamedEquivalent.symm (by
        simpa only [zero, cancellation, negativeStart,
          CoherentNamed.Coherence.exact,
          CoherentNamed.add,
          CoherentNamed.neg] using
          Arithmetic.Neg.coherentAdd_neg_left start))
      (Equivalence.NamedEquivalent.refl increment.name)
  have associate : Equivalence.NamedEquivalent
      (CoherentNamed.add
        cancellation increment).name
      (CoherentNamed.add negativeStart
        (CoherentNamed.add start increment)).name := by
    simpa only [cancellation,
      CoherentNamed.add] using
      Arithmetic.Add.coherentAdd_assoc
        negativeStart start increment
  simpa only [primitiveDifference, negativeStart] using
    Equivalence.NamedEquivalent.trans begin
      (Equivalence.NamedEquivalent.trans exposeCancellation
        associate)

/-- Translating both original primitive values by the same coherent correction preserves their difference.

The finite comparison distributes the original negation, interchanges the
four retained summands and cancels that same correction operationally. -/
def primitiveDifference_translate (start finish correction : CoherentNamed) :
    Equivalence.NamedEquivalent
      (primitiveDifference (CoherentNamed.add start correction) (CoherentNamed.add finish correction)).name
      (primitiveDifference start finish).name := by
  let negativeStart := CoherentNamed.neg start
  let negativeCorrection := CoherentNamed.neg correction
  let zero := CoherentNamed.Coherence.exact 0
  have distribute := Congruence.coherentAdd_respects
    (CoherentNamed.neg (CoherentNamed.add start correction))
    (CoherentNamed.add negativeStart negativeCorrection)
    (CoherentNamed.add finish correction) (CoherentNamed.add finish correction)
    (Coherent.Additive.coherentNeg_add start correction).symm (Equivalence.NamedEquivalent.refl _)
  have interchange := Coherent.Additive.coherentAdd_interchange
    negativeStart negativeCorrection finish correction
  have cancel := Congruence.coherentAdd_respects
    (CoherentNamed.add negativeStart finish) (CoherentNamed.add negativeStart finish)
    (CoherentNamed.add negativeCorrection correction) zero
    (Equivalence.NamedEquivalent.refl _) (Arithmetic.Neg.coherentAdd_neg_left correction)
  exact Equivalence.NamedEquivalent.trans distribute
    (Equivalence.NamedEquivalent.trans interchange
      (Equivalence.NamedEquivalent.trans cancel
        (Arithmetic.Add.coherentAdd_zero_right (CoherentNamed.add negativeStart finish))))

set_option genInjectivity false in
/-- A retained integration program with a coherent equivalence to its exact original endpoint difference.

The certificate links the program output to the two supplied coherent primitive owners. -/
structure PrimitiveEdge (start finish : CoherentNamed) where
  /-- The original Gaussian integration refinement program for this primitive edge. -/ program :
    Program.Comparison.RefinementProgram
  /-- The retained program output is equivalent to the exact original endpoint difference. -/ integral_eq_difference :
    Equivalence.NamedEquivalent program.output.name
    (primitiveDifference start finish).name

constructive_injectivity PrimitiveEdge

namespace PrimitiveEdge

/-- Scale a retained original primitive edge's supplied source observations and endpoint difference.

Both source programs, all four original output/geometric caches and the
endpoint-difference cache are supplied. The actual
integrand-scaling law and the original edge's FTC derive the comparison;
no chart, endpoint, source stage or observation is constructed again.
-/
def scaled_output_equivalent {start finish : CoherentNamed} (edge : PrimitiveEdge start finish)
    (factor : Data.Gaussian.Basic.Canonical) (scaled : Program.Gaussian.Basic.RefinementProgram)
    (scaledOriginal : scaled = edge.program.scale factor) (output scaledOutput : CoherentNamed)
    (geometric scaledGeometric : Geometric.GeometricApproximation)
    (outputOriginal : output = edge.program.output) (scaledOutputOriginal : scaledOutput = scaled.output)
    (geometricOriginal : geometric = edge.program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric)
    (difference : CoherentNamed) (differenceOriginal : difference = primitiveDifference start finish) :
    Equivalence.NamedEquivalent scaledOutput.name (Arithmetic.Mul.scaleName factor difference).name := by
  have retained : Equivalence.NamedEquivalent output.name difference.name := by
    cases outputOriginal
    cases differenceOriginal
    exact edge.integral_eq_difference
  have scaling := (Program.Comparison.scaleProgram_output_equivalent_ofObservations factor edge.program scaled
    scaledOriginal output scaledOutput geometric scaledGeometric outputOriginal scaledOutputOriginal
    geometricOriginal scaledGeometricOriginal).symm
  let scalar := CoherentNamed.Coherence.exact factor
  have endpoint : Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName factor output).name
      (Arithmetic.Mul.scaleName factor difference).name := by
    dsimp only [Arithmetic.Mul.scaleName, CoherentNamed.mul]
    exact Arithmetic.Product.Congruence.coherentMul_respects scalar scalar output difference
      (Equivalence.NamedEquivalent.refl _) retained
  exact scaling.trans endpoint

/-- Adopt an actual additive source program between the sums of two original primitive endpoints.

Both original edge FTC certificates and the supplied program-output sum
comparison derive the new endpoint law. The actual program is retained
literally; no source, chart or anchored output factory is invoked.
-/
@[expose] def ofSum {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitiveEdge leftStart leftFinish) (right : PrimitiveEdge rightStart rightFinish)
    (program : Program.Gaussian.Basic.RefinementProgram)
    (same : Equivalence.NamedEquivalent program.output.name
      (CoherentNamed.add left.program.output right.program.output).name) :
    PrimitiveEdge (CoherentNamed.add leftStart rightStart) (CoherentNamed.add leftFinish rightFinish) :=
  ⟨program, same.trans
    ((Congruence.coherentAdd_respects left.program.output (primitiveDifference leftStart leftFinish)
      right.program.output (primitiveDifference rightStart rightFinish)
      left.integral_eq_difference right.integral_eq_difference).trans
        (primitiveDifference_add leftStart leftFinish rightStart rightFinish))⟩

/-- Adopting an additive source keeps the supplied original program literally. -/
theorem ofSum_program {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitiveEdge leftStart leftFinish) (right : PrimitiveEdge rightStart rightFinish)
    (program : Program.Gaussian.Basic.RefinementProgram)
    (same : Equivalence.NamedEquivalent program.output.name
      (CoherentNamed.add left.program.output right.program.output).name) :
    (ofSum left right program same).program = program := rfl

/-- Adopt a supplied original source program with the same proved output while retaining both exact primitive endpoints.

The new program and its actual output comparison are supplied data. The
constructor reads the existing endpoint certificate, without rebuilding
anchored outputs, charts or either source program.
-/
@[expose] def changeProgram {start finish : CoherentNamed} (edge : PrimitiveEdge start finish)
    (program : Program.Gaussian.Basic.RefinementProgram)
    (same : Equivalence.NamedEquivalent program.output.name edge.program.output.name) : PrimitiveEdge start finish :=
  ⟨program, same.trans edge.integral_eq_difference⟩

/-- Source-program adoption retains the supplied original program literally. -/
theorem changeProgram_program {start finish : CoherentNamed} (edge : PrimitiveEdge start finish)
    (program : Program.Gaussian.Basic.RefinementProgram)
    (same : Equivalence.NamedEquivalent program.output.name edge.program.output.name) :
    (edge.changeProgram program same).program = program := rfl

/-- Adopt provably equal original primitive endpoint indices without changing any retained edge data. -/
@[expose] def castEndpoints {start finish newStart newFinish : CoherentNamed}
    (edge : PrimitiveEdge start finish) (start_eq : start = newStart) (finish_eq : finish = newFinish) :
    PrimitiveEdge newStart newFinish := start_eq ▸ finish_eq ▸ edge

/-- Exact endpoint-index adoption retains the same original integration program. -/
theorem castEndpoints_program {start finish newStart newFinish : CoherentNamed}
    (edge : PrimitiveEdge start finish) (start_eq : start = newStart) (finish_eq : finish = newFinish) :
    (edge.castEndpoints start_eq finish_eq).program = edge.program := by
  cases start_eq
  cases finish_eq
  rfl

/-- Retain the original edge program while transporting its primitive endpoint realizations. -/
@[expose] def changeEndpoints {leftStart leftFinish : CoherentNamed}
    (edge : PrimitiveEdge leftStart leftFinish)
    (rightStart rightFinish : CoherentNamed)
    (start : Equivalence.NamedEquivalent leftStart.name rightStart.name)
    (finish : Equivalence.NamedEquivalent leftFinish.name rightFinish.name) :
    PrimitiveEdge rightStart rightFinish :=
  ⟨edge.program, Equivalence.NamedEquivalent.trans edge.integral_eq_difference
    (primitiveDifference_respects _ _ _ _ start finish)⟩

/-- Operational endpoint adoption retains the supplied original edge program literally. -/
theorem changeEndpoints_program {leftStart leftFinish : CoherentNamed}
    (edge : PrimitiveEdge leftStart leftFinish) (rightStart rightFinish : CoherentNamed)
    (start : Equivalence.NamedEquivalent leftStart.name rightStart.name)
    (finish : Equivalence.NamedEquivalent leftFinish.name rightFinish.name) :
    (edge.changeEndpoints rightStart rightFinish start finish).program = edge.program := rfl

/-- Translate both primitive endpoints by the same original correction while retaining the exact edge program. -/
@[expose] def translate {start finish : CoherentNamed} (edge : PrimitiveEdge start finish)
    (correction : CoherentNamed) :
    PrimitiveEdge (CoherentNamed.add start correction) (CoherentNamed.add finish correction) :=
  ⟨edge.program, Equivalence.NamedEquivalent.trans edge.integral_eq_difference
    (primitiveDifference_translate start finish correction).symm⟩

/-- The translation constructor adopts the original integration program literally. -/
theorem translate_program {start finish : CoherentNamed} (edge : PrimitiveEdge start finish)
    (correction : CoherentNamed) : (edge.translate correction).program = edge.program := rfl

end PrimitiveEdge

set_option genInjectivity false in
/-- An ordered chain of retained primitive edges indexed by its exact start and finish owners.

Each cons joins the original head edge to an endpoint-compatible retained tail; the empty path keeps its original
coherent value. -/
inductive PrimitivePath : CoherentNamed -> CoherentNamed -> Type 2
  /-- The empty primitive path at the retained original coherent value. -/ | nil (value : CoherentNamed) :
    Primitive.PrimitivePath value value
  /-- Join the retained original primitive edge to its endpoint-compatible original tail path. -/ | cons {start middle
    finish : CoherentNamed}
      (head : PrimitiveEdge start middle)
      (tail : Primitive.PrimitivePath middle finish) :
        Primitive.PrimitivePath start finish
  /-- Join two retained endpoint presentations through their original overlap comparison. -/ | overlap
      {start left right finish : CoherentNamed}
      (head : PrimitiveEdge start left)
      (tail : Primitive.PrimitivePath right finish)
      (shared : Equivalence.NamedEquivalent left.name right.name) :
        Primitive.PrimitivePath start finish

constructive_injectivity PrimitivePath

namespace PrimitivePath

universe u v

/-- Assemble actual dependent steps against one supplied terminal vertex without recomputing suffix terminals.

The supplied endpoint reader and edge selector retain each original
primitive edge and its source program. Only the original dependent path's
cons spine is traversed; no chart, program or FTC is reconstructed.
-/
@[expose] def ofListPathTo {α : Type u} {Step : α → α → Type v} {Included : α → Prop}
    (output : α → CoherentNamed)
    (edge : ∀ {start finish}, Step start finish → PrimitiveEdge (output start) (output finish)) :
    {start : α} → {vertices : List α} → (path : Data.List.Path Step Included start vertices) →
      (finish : α) → Data.List.Path.terminal path = finish → PrimitivePath (output start) (output finish)
  | _, _, .nil start _, _, same => same ▸ .nil (output start)
  | _, _, .cons actual tail, finish, same => .cons (edge actual) (ofListPathTo output edge tail finish same)

/-- Read the original dependent terminal once and assemble those same actual primitive-edge caches.

The retained terminal is passed to the shared constructor for the complete
path. Every source edge and its ordered occurrence remains unchanged.
-/
@[expose] def ofListPath {α : Type u} {Step : α → α → Type v} {Included : α → Prop}
    (output : α → CoherentNamed)
    (edge : ∀ {start finish}, Step start finish → PrimitiveEdge (output start) (output finish))
    {start : α} {vertices : List α} (path : Data.List.Path Step Included start vertices) :
    PrimitivePath (output start) (output (Data.List.Path.terminal path)) :=
  let finish := Data.List.Path.terminal path
  ofListPathTo output edge path finish rfl

/-- Read each supplied original integration program once in retained path order.

The list adopts the existing programs themselves, including their models,
allowances and output certificates. Overlap proofs do not add entries. -/
@[expose] def programs : {start finish : CoherentNamed} → PrimitivePath start finish →
    List Program.Comparison.RefinementProgram
  | _, _, .nil _ => []
  | _, _, .cons head tail => head.program :: tail.programs
  | _, _, .overlap head tail _ => head.program :: tail.programs

/-- The dependent-path assembler retains exactly its original selected source programs in order. -/
theorem ofListPathTo_programs {α : Type u} {Step : α → α → Type v} {Included : α → Prop}
    (output : α → CoherentNamed)
    (edge : ∀ {start finish}, Step start finish → PrimitiveEdge (output start) (output finish)) :
    {start : α} → {vertices : List α} → (path : Data.List.Path Step Included start vertices) →
      (finish : α) → (same : Data.List.Path.terminal path = finish) →
        (ofListPathTo output edge path finish same).programs =
          Data.List.Path.readSteps (fun actual => (edge actual).program) path
  | _, _, .nil _ _, _, same => by cases same; rfl
  | _, _, .cons actual tail, finish, same =>
      congrArg (List.cons (edge actual).program) (ofListPathTo_programs output edge tail finish same)

/-- Transport only the exact endpoint indices of a supplied original primitive path.

Every original edge, program and overlap certificate is retained; no
primitive increment or path entry is rebuilt. -/
def castEndpoints {start finish newStart newFinish : CoherentNamed}
    (path : PrimitivePath start finish) (start_eq : start = newStart) (finish_eq : finish = newFinish) :
    PrimitivePath newStart newFinish := start_eq ▸ finish_eq ▸ path

/-- Endpoint index transport keeps every supplied original program in the same order. -/
theorem castEndpoints_programs {start finish newStart newFinish : CoherentNamed}
    (path : PrimitivePath start finish) (start_eq : start = newStart) (finish_eq : finish = newFinish) :
    (path.castEndpoints start_eq finish_eq).programs = path.programs := by
  cases start_eq
  cases finish_eq
  rfl

/-- Read the terminal endpoint through the supplied original path's retained tail occurrences.

For a nonempty path, recursion reaches its last retained empty path through
the preceding edge's stored middle value. An empty path reads its supplied
original endpoint. Neither case constructs an endpoint chart or evaluates
an endpoint program.
-/
@[expose] def target : {start finish : CoherentNamed} → PrimitivePath start finish → CoherentNamed
  | _, _, .nil value => value
  | _, _, .cons _ tail => tail.target
  | _, _, .overlap _ tail _ => tail.target

/-- The retained terminal reader has the same original nominal endpoint index. -/
theorem target_eq : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    path.target = finish
  | _, _, .nil _ => rfl
  | _, _, .cons _ tail => tail.target_eq
  | _, _, .overlap _ tail _ => tail.target_eq

/-- Change only the original starting presentation of a supplied nonempty primitive path.

The first retained edge adopts the supplied operational endpoint comparison.
The supplied endpoint indices are retained; later edges, overlap witnesses
and ordered program occurrences remain unchanged.
Nonemptiness excludes an empty path, which cannot encode this presentation
change without inserting a new edge.
-/
@[expose] def changeStart : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    (target : CoherentNamed) → Equivalence.NamedEquivalent start.name target.name → path.programs ≠ [] →
      PrimitivePath target finish
  | _, _, .nil _, _, _, nonempty => False.elim (nonempty rfl)
  | _, _, @PrimitivePath.cons original middle terminal head tail, target, same, _ =>
      @PrimitivePath.cons target middle terminal
        (head.changeEndpoints target middle same (Equivalence.NamedEquivalent.refl _)) tail
  | _, _, @PrimitivePath.overlap original left right terminal head tail shared, target, same, _ =>
      @PrimitivePath.overlap target left right terminal
        (head.changeEndpoints target left same (Equivalence.NamedEquivalent.refl _)) tail shared

/-- Changing the original starting presentation retains every original program occurrence and its order. -/
theorem changeStart_programs {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (target : CoherentNamed) (same : Equivalence.NamedEquivalent start.name target.name)
    (nonempty : path.programs ≠ []) : (path.changeStart target same nonempty).programs = path.programs := by
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | cons => rfl
  | overlap => rfl

/-- Read whether the original primitive path has no source occurrence, without traversing its retained tail. -/
@[expose] def isEmpty : {start finish : CoherentNamed} → PrimitivePath start finish → Bool
  | _, _, .nil _ => true
  | _, _, .cons _ _ => false
  | _, _, .overlap _ _ _ => false

/-- An empty original primitive path has the same nominal initial and terminal endpoint. -/
theorem isEmpty_endpoints {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (empty : path.isEmpty = true) : start = finish := by
  cases path with
  | nil => rfl
  | cons => cases empty
  | overlap => cases empty

/-- An empty original primitive path retains the empty source-program word. -/
theorem isEmpty_programs {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (empty : path.isEmpty = true) : path.programs = [] := by
  cases path with
  | nil => rfl
  | cons => cases empty
  | overlap => cases empty

/-- The empty source-program word certifies that its original primitive path has no occurrences. -/
theorem isEmpty_of_programs_eq_nil {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (empty : path.programs = []) : path.isEmpty = true := by
  cases path with
  | nil => rfl
  | cons => cases empty
  | overlap => cases empty

/-- Change only the terminal presentation of a supplied nonempty original primitive path.

The actual last edge adopts the supplied operational endpoint comparison.
All earlier edges, original overlaps and ordered program occurrences are
retained. No chart or source program is constructed by this operation.
-/
@[expose] def changeFinish : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    (target : CoherentNamed) → Equivalence.NamedEquivalent finish.name target.name → path.programs ≠ [] →
      PrimitivePath start target
  | _, _, .nil _, _, _, nonempty => False.elim (nonempty rfl)
  | _, _, .cons head tail, target, same, _ =>
      if empty : tail.isEmpty = true then
        .cons (head.changeEndpoints _ target (Equivalence.NamedEquivalent.refl _)
          ((tail.isEmpty_endpoints empty).symm ▸ same)) (.nil target)
      else
        .cons head (tail.changeFinish target same (fun absent => empty (tail.isEmpty_of_programs_eq_nil absent)))
  | _, _, .overlap head tail shared, target, same, _ =>
      if empty : tail.isEmpty = true then
        .cons (head.changeEndpoints _ target (Equivalence.NamedEquivalent.refl _)
          (shared.trans ((tail.isEmpty_endpoints empty).symm ▸ same))) (.nil target)
      else
        .overlap head
          (tail.changeFinish target same (fun absent => empty (tail.isEmpty_of_programs_eq_nil absent))) shared

/-- Terminal presentation transport retains every original source occurrence in its original order. -/
theorem changeFinish_programs {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (target : CoherentNamed) (same : Equivalence.NamedEquivalent finish.name target.name)
    (nonempty : path.programs ≠ []) : (path.changeFinish target same nonempty).programs = path.programs := by
  induction path generalizing target with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail ih =>
      dsimp only [changeFinish]
      split
      · rename_i empty
        change head.program :: [] = head.program :: tail.programs
        exact congrArg (List.cons head.program) (tail.isEmpty_programs empty).symm
      · exact congrArg (List.cons head.program) (ih target same _)
  | overlap head tail shared ih =>
      dsimp only [changeFinish]
      split
      · rename_i empty
        change head.program :: [] = head.program :: tail.programs
        exact congrArg (List.cons head.program) (tail.isEmpty_programs empty).symm
      · exact congrArg (List.cons head.program) (ih target same _)

/-- Sum the original retained primitive-edge outputs in path order.

The recursion reuses each edge's program output and the retained tail sum, with exact zero at an empty path. -/
@[expose] def integralSum : {start finish : CoherentNamed} ->
    PrimitivePath start finish -> CoherentNamed
  | _, _, .nil _ => CoherentNamed.Coherence.exact 0
  | _, _, .cons head tail =>
      CoherentNamed.add
        head.program.output tail.integralSum
  | _, _, .overlap head tail _ =>
      CoherentNamed.add head.program.output tail.integralSum

/-- The actual path increment is literally the output sum of its retained ordered original programs. -/
theorem integralSum_eq_outputSum : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    path.integralSum = Program.Gaussian.Basic.RefinementProgram.outputSum path.programs
  | _, _, .nil _ => rfl
  | _, _, .cons head tail => congrArg (CoherentNamed.add head.program.output) tail.integralSum_eq_outputSum
  | _, _, .overlap head tail _ => congrArg (CoherentNamed.add head.program.output) tail.integralSum_eq_outputSum

/-- Exact endpoint transport retains the original ordered integral output sum. -/
theorem castEndpoints_integralSum {start finish newStart newFinish : CoherentNamed}
    (path : PrimitivePath start finish) (start_eq : start = newStart) (finish_eq : finish = newFinish) :
    (path.castEndpoints start_eq finish_eq).integralSum = path.integralSum := by
  cases start_eq
  cases finish_eq
  rfl

/-- Changing the original starting presentation leaves the retained source-program output sum literally unchanged. -/
theorem changeStart_integralSum {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (target : CoherentNamed) (same : Equivalence.NamedEquivalent start.name target.name)
    (nonempty : path.programs ≠ []) : (path.changeStart target same nonempty).integralSum = path.integralSum := by
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | cons => rfl
  | overlap => rfl

/-- The actual original source fold and its completed finite endpoint comparison, indexed by the same path.

The original path remains the nominal owner. The retained prefix keeps
its actual whole output and completed finite endpoint comparison. The
same cache also retains every already-computed head output in original
signed occurrence order, with its original program equation.
-/
abbrev Integral {start finish : CoherentNamed} (path : PrimitivePath start finish) :=
  ((output : {value : CoherentNamed // value = path.integralSum}) ×
    Equivalence.NamedEquivalent output.val.name (primitiveDifference start finish).name) ×
    { heads : List CoherentNamed // List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) heads path.programs }

/-- Reconstruct the original finish from a supplied increment's genuine finite endpoint comparison. -/
def reconstructComparison (start finish increment : CoherentNamed)
    (comparison : Equivalence.NamedEquivalent increment.name (primitiveDifference start finish).name) :
    Equivalence.NamedEquivalent (CoherentNamed.add start increment).name finish.name := by
  let negative := CoherentNamed.neg start
  let zero := CoherentNamed.Coherence.exact 0
  have source := Congruence.coherentAdd_respects start start increment
    (primitiveDifference start finish) (Equivalence.NamedEquivalent.refl _) comparison
  have associate : Equivalence.NamedEquivalent (CoherentNamed.add start (primitiveDifference start finish)).name
      (CoherentNamed.add (CoherentNamed.add start negative) finish).name :=
    (Arithmetic.Add.coherentAdd_assoc start negative finish).symm
  have cancel := Congruence.coherentAdd_respects (CoherentNamed.add start negative) zero finish finish
    (Arithmetic.Neg.coherentAdd_neg_right start) (Equivalence.NamedEquivalent.refl _)
  exact source.trans (associate.trans (cancel.trans (Arithmetic.Add.coherentAdd_zero_left finish)))

namespace Integral

open Program.Gaussian.Basic (RefinementProgram)

/-- Read the same cached original source fold. -/
@[expose] def output {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) : CoherentNamed := actual.1.1.val

/-- The retained fold is the same original path's actual integral operation. -/
theorem output_original {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) : actual.output = path.integralSum := actual.1.1.property

/-- Read the completed original endpoint comparison on that same actual retained output. -/
@[expose] def comparison {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) :
    Equivalence.NamedEquivalent actual.output.name (primitiveDifference start finish).name := actual.1.2

/-- The saved original source output reconstructs its original finishing value from its original start.

The completed FTC is read from the same Integral cache. Stateful addition
and cancellation preserve both endpoint owners and execute no source
program, output fold or finite primitive comparison again.
-/
def finishComparison {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) :
    Equivalence.NamedEquivalent (CoherentNamed.add start actual.output).name finish.name :=
  reconstructComparison start finish actual.output actual.comparison

/-- Compare terminal endpoint transitions using both original initial endpoints and saved source outputs.

Each completed FTC reconstructs its own original finishing value. The
original difference-add law then retains the initial target-minus-source
transition explicitly beside the directed difference of the actual source
outputs. No source relation, integer, anchor alignment or replay is assumed.
-/
def pairComparison {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    {leftPath : PrimitivePath leftStart leftFinish} {rightPath : PrimitivePath rightStart rightFinish}
    (left : Integral leftPath) (right : Integral rightPath) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name
      (CoherentNamed.add (primitiveDifference leftStart rightStart)
        (primitiveDifference left.output right.output)).name := by
  have endpoints := primitiveDifference_respects (CoherentNamed.add leftStart left.output) leftFinish
    (CoherentNamed.add rightStart right.output) rightFinish left.finishComparison right.finishComparison
  exact endpoints.symm.trans (primitiveDifference_add leftStart rightStart left.output right.output).symm

/-- Two actual continuations from the same original start compare by the difference of their saved source outputs.

The general endpoint-transition law keeps both Integral caches. Only the
literal shared initial owner permits its genuine self-difference to cancel;
no chart endpoint or exponential-unit equation identifies distinct anchors.
-/
def pairSameStartComparison {start leftFinish rightFinish : CoherentNamed}
    {leftPath : PrimitivePath start leftFinish} {rightPath : PrimitivePath start rightFinish}
    (left : Integral leftPath) (right : Integral rightPath) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name
      (primitiveDifference left.output right.output).name := by
  let difference := primitiveDifference left.output right.output
  let initial := primitiveDifference start start
  let zero := CoherentNamed.Coherence.exact 0
  have cancel := Congruence.coherentAdd_respects initial zero difference difference
    (primitiveDifference_self_zero start) (Equivalence.NamedEquivalent.refl difference.name)
  exact (left.pairComparison right).trans (cancel.trans (Arithmetic.Add.coherentAdd_zero_left difference))

/-- Read the actual ordered head-output bank retained by this same completed source cache. -/
@[expose] def heads {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) : List CoherentNamed := actual.2.val

/-- Each actual retained head is the same original program output in its original occurrence position. -/
theorem heads_original {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) : List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) actual.heads path.programs := actual.2.property

/-- The retained original observation bank has exactly one head per original source-program occurrence. -/
theorem heads_length {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) : actual.heads.length = path.programs.length := by
  have lengths {observed : List CoherentNamed} {programs : List Program.Comparison.RefinementProgram}
      (original : List.Forall₂ (fun (value : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        value = program.output) observed programs) : observed.length = programs.length := by
    induction original with
    | nil => rfl
    | cons _ _ retained => exact congrArg Nat.succ retained
  exact lengths actual.heads_original

/-- Read one already-materialized original head by its original bounded program position. -/
@[expose] def head {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) (index : Fin path.programs.length) : CoherentNamed :=
  actual.heads[index.val]'(actual.heads_length.symm ▸ index.isLt)

/-- The bounded head reader returns the same original occurrence's program observation. -/
theorem head_original {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) (index : Fin path.programs.length) :
    actual.head index = (path.programs[index.val]'index.isLt).output := by
  have read {observed : List CoherentNamed} {programs : List Program.Comparison.RefinementProgram}
      (original : List.Forall₂ (fun (value : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        value = program.output) observed programs) :
      ∀ (position : Nat) (first : position < observed.length) (last : position < programs.length),
        observed[position]'first = (programs[position]'last).output := by
    induction original with
    | nil => intro position first _; exact False.elim (Nat.not_lt_zero position first)
    | cons equal _ retained =>
        intro position first last
        cases position with
        | zero => exact equal
        | succ position => exact retained position (Nat.lt_of_succ_lt_succ first) (Nat.lt_of_succ_lt_succ last)
  exact read actual.heads_original index.val _ _

/-- Compare the same completed original output with a supplied genuine geometric source fold.

The original path, ordered head observations and whole output are read
from this retained cache. The supplied geometric fold remains its own
original object. The existing observation adopter computes only proper
tails, without a program-output factory or another complete source fold.
-/
def geometricComparison {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) (geometric : Geometric.GeometricApproximation)
    (original : geometric = Program.Gaussian.Basic.RefinementProgram.geometricSum path.programs) :
    Equivalence.NamedEquivalent actual.output.name (PeriodMatrix.geometricNamed geometric).name := by
  let programs := path.programs
  let positions := List.ofFn (fun index : Fin programs.length => index)
  have ordered : positions.map (fun index => programs[index.val]'index.isLt) = path.programs :=
    (Data.List.OfFn.Basic.map_ofFn).trans (Data.List.OfFn.Basic.ofFn_getElem programs)
  exact Program.Gaussian.Basic.RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun index : Fin programs.length => programs[index.val]'index.isLt) actual.head actual.head_original
    positions actual.output geometric
    (actual.output_original.trans (path.integralSum_eq_outputSum.trans
      (congrArg Program.Gaussian.Basic.RefinementProgram.outputSum ordered).symm))
    (original.trans (congrArg Program.Gaussian.Basic.RefinementProgram.geometricSum ordered).symm)

/-- Compare a supplied scaled source fold with the same completed original path's scaled endpoint increment.

Both original program words, supplied scaled heads and whole geometric
folds retain their own cache owners. Entrywise original scaling derives
the finite sample relation, using the saved original heads and output.
The same completed finite FTC supplies the endpoint increment; no program
output, whole source fold or primitive-path FTC is executed again.
-/
def scaledComparison {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) (programs : List RefinementProgram)
    (programsOriginal : programs = path.programs) (factor : Data.Gaussian.Basic.Canonical)
    (scaledPrograms : List RefinementProgram)
    (scaled : scaledPrograms = programs.map (fun program => program.scale factor))
    (scaledHeads : Fin scaledPrograms.length → CoherentNamed)
    (headsOriginal : ∀ index, scaledHeads index = (scaledPrograms[index.val]'index.isLt).output)
    (scaledOutput : CoherentNamed) (geometric scaledGeometric : Geometric.GeometricApproximation)
    (outputOriginal : scaledOutput = RefinementProgram.outputSum scaledPrograms)
    (geometricOriginal : geometric = RefinementProgram.geometricSum programs)
    (scaledGeometricOriginal :
      scaledGeometric = RefinementProgram.geometricSum scaledPrograms) :
    Equivalence.NamedEquivalent scaledOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) (primitiveDifference start finish)).name := by
  let positions := List.ofFn (fun index : Fin programs.length => index)
  have ordered : positions.map (fun index => programs[index.val]'index.isLt) = programs :=
    (Data.List.OfFn.Basic.map_ofFn).trans (Data.List.OfFn.Basic.ofFn_getElem programs)
  have sourceCount : programs.length = path.programs.length := congrArg List.length programsOriginal
  let sourceHeads := fun index : Fin programs.length => actual.head (Fin.cast sourceCount index)
  have sourceHeadsOriginal (index : Fin programs.length) :
      sourceHeads index = (programs[index.val]'index.isLt).output := by
    dsimp only [sourceHeads]
    cases programsOriginal
    exact actual.head_original index
  have count : scaledPrograms.length = programs.length :=
    (congrArg List.length scaled).trans (Data.List.Map.length_map _ _)
  let target := fun index : Fin programs.length =>
    scaledPrograms[index.val]'(count.symm ▸ index.isLt)
  let observations := fun index : Fin programs.length => scaledHeads (Fin.cast count.symm index)
  have targetScaled (index : Fin programs.length) : target index = (programs[index.val]'index.isLt).scale factor := by
    dsimp only [target]
    cases scaled
    exact Data.List.Map.getElem_map _ _ index.val index.isLt _
  have observedOriginal (index : Fin programs.length) : observations index = (target index).output :=
    headsOriginal (Fin.cast count.symm index)
  have targetWord : positions.map target = scaledPrograms := by
    apply (Data.List.OfFn.Basic.map_ofFn).trans
    apply Eq.trans ?_ (Data.List.OfFn.Basic.ofFn_getElem scaledPrograms)
    apply Data.List.OfFn.Basic.ofFn_congr_size count.symm
    intro first second same
    dsimp only [Function.comp_def, target]
    rcases first with ⟨first, firstBound⟩
    rcases second with ⟨second, secondBound⟩
    dsimp only at same
    cases same
    rfl
  let scaling := RefinementProgram.outputSum_scale_ofObservations
    (fun index : Fin programs.length => programs[index.val]'index.isLt) target factor targetScaled
    sourceHeads observations sourceHeadsOriginal observedOriginal positions actual.output scaledOutput
    geometric scaledGeometric
    (actual.output_original.trans (path.integralSum_eq_outputSum.trans
      (congrArg RefinementProgram.outputSum (ordered.trans programsOriginal)).symm))
    (outputOriginal.trans (congrArg RefinementProgram.outputSum targetWord).symm)
    (geometricOriginal.trans (congrArg RefinementProgram.geometricSum ordered).symm)
    (scaledGeometricOriginal.trans
      (congrArg RefinementProgram.geometricSum targetWord).symm)
  exact scaling.trans (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact factor) (CoherentNamed.Coherence.exact factor)
    actual.output (primitiveDifference start finish) (Equivalence.NamedEquivalent.refl _) actual.comparison)

/-- Adopt the original whole-output/FTC prefix and supplied actual head bank without executing their factories.

The path, programs, source/chart endpoints and completed comparison remain
original owners. The supplied literal equations identify the same whole
fold and every ordered head occurrence; no source-period relation is input.
-/
def ofObservations {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (comparison : Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name)
    (heads : List CoherentNamed) (headsOriginal : List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) heads path.programs) : Integral path :=
  ⟨⟨⟨output, outputOriginal⟩, comparison⟩, ⟨heads, headsOriginal⟩⟩

/-- Whole-output adoption returns the exact supplied original output object. -/
theorem ofObservations_output {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (comparison : Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name)
    (heads : List CoherentNamed) (headsOriginal : List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) heads path.programs) :
    (ofObservations path output outputOriginal comparison heads headsOriginal).output = output := by
  exact Eq.trans rfl rfl

/-- Head-bank adoption returns the exact supplied ordered observations. -/
theorem ofObservations_heads {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (comparison : Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name)
    (heads : List CoherentNamed) (headsOriginal : List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) heads path.programs) :
    (ofObservations path output outputOriginal comparison heads headsOriginal).heads = heads := by
  exact Eq.trans rfl rfl

/-- Comparison adoption retains the complete supplied original FTC witness through its same output index. -/
theorem ofObservations_comparison {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (comparison : Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name)
    (heads : List CoherentNamed) (headsOriginal : List.Forall₂
      (fun (observed : CoherentNamed) (program : Program.Comparison.RefinementProgram) =>
        observed = program.output) heads path.programs) :
    HEq (ofObservations path output outputOriginal comparison heads headsOriginal).comparison comparison := HEq.rfl

/-- Transport only the comparison's exact source index back to the original integral operation.

The actual cached comparison is consumed directly. Its output readback
changes only the type index; no source fold or FTC is executed again.
-/
@[expose] def originalComparison {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (actual : Integral path) :
    Equivalence.NamedEquivalent path.integralSum.name (primitiveDifference start finish).name :=
  Eq.ndrec (motive := fun output : CoherentNamed =>
    Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name)
    actual.comparison actual.output_original

end Integral

/-- Compute each original head output and completed tail once, retaining their actual fold and finite FTC.

The nil, cons and overlap branches are the original path cases. Each leaf
keeps its supplied original endpoint comparison; overlaps keep their actual
shared-output witness. The same cached head and tail enter both the fold
and the endpoint comparison. Its actual ordered head bank is retained
alongside that same completed prefix; no source program, chart, edge or
head observation is rebuilt.
-/
@[expose] def prepareIntegral : {start finish : CoherentNamed} →
    (path : PrimitivePath start finish) → Integral path
  | _, _, .nil value =>
      ⟨⟨⟨CoherentNamed.Coherence.exact 0, rfl⟩, (primitiveDifference_self_zero value).symm⟩, ⟨[], .nil⟩⟩
  | _, _, .cons head tail =>
      let headOutput := head.program.output
      let later := prepareIntegral tail
      let output := CoherentNamed.add headOutput later.output
      have original : output = (PrimitivePath.cons head tail).integralSum :=
        congrArg (CoherentNamed.add head.program.output) later.output_original
      let compared := Congruence.coherentAdd_respects headOutput (primitiveDifference _ _)
        later.output (primitiveDifference _ _) head.integral_eq_difference later.comparison
      ⟨⟨⟨output, original⟩, compared.trans (primitiveDifference_compose _ _ _)⟩,
        ⟨headOutput :: later.heads, .cons rfl later.heads_original⟩⟩
  | _, _, .overlap head tail shared =>
      let headOutput := head.program.output
      let later := prepareIntegral tail
      let output := CoherentNamed.add headOutput later.output
      have original : output = (PrimitivePath.overlap head tail shared).integralSum :=
        congrArg (CoherentNamed.add head.program.output) later.output_original
      let compared := Congruence.coherentAdd_respects headOutput (primitiveDifference _ _)
        later.output (primitiveDifference _ _)
        (head.integral_eq_difference.trans (primitiveDifference_finish_respects _ _ _ shared)) later.comparison
      ⟨⟨⟨output, original⟩, compared.trans (primitiveDifference_compose _ _ _)⟩,
        ⟨headOutput :: later.heads, .cons rfl later.heads_original⟩⟩

/-- The original finite source FTC reads the completed comparison from the shared integral cache constructor.

Every original leaf program, endpoint comparison and overlap witness stays
in path order. The cache constructor supplies both the actual fold and its
endpoint comparison, with no repeated suffix-output folds.
-/
@[expose] def integralSum_eq_difference {start finish : CoherentNamed} (path : PrimitivePath start finish) :
    Equivalence.NamedEquivalent path.integralSum.name (primitiveDifference start finish).name :=
  (prepareIntegral path).originalComparison

/-- An adopted actual integral cache has the same completed FTC as the original computing operation.

The constructor equation certifies this actual cache. The readback
transports only its source index and does not execute the constructor.
-/
theorem Integral.comparison_original {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (actual : Integral path) (original : actual = prepareIntegral path) :
    actual.originalComparison = path.integralSum_eq_difference := by
  cases original
  rfl

/-- Adding the actual source-path increment to its original start reconstructs its original finish.

The original endpoint FTC and finite additive cancellation provide the
operational comparison. All original programs and endpoint names remain
those of the supplied primitive path.
-/
def reconstruct {start finish : CoherentNamed} (path : PrimitivePath start finish) :
    Equivalence.NamedEquivalent (CoherentNamed.add start path.integralSum).name finish.name := by
  let negative := CoherentNamed.neg start
  let zero := CoherentNamed.Coherence.exact 0
  have source := Congruence.coherentAdd_respects start start path.integralSum
    (primitiveDifference start finish) (Equivalence.NamedEquivalent.refl _) path.integralSum_eq_difference
  have associate : Equivalence.NamedEquivalent (CoherentNamed.add start (primitiveDifference start finish)).name
      (CoherentNamed.add (CoherentNamed.add start negative) finish).name :=
    (Arithmetic.Add.coherentAdd_assoc start negative finish).symm
  have cancel := Congruence.coherentAdd_respects (CoherentNamed.add start negative) zero finish finish
    (Arithmetic.Neg.coherentAdd_neg_right start) (Equivalence.NamedEquivalent.refl _)
  exact source.trans (associate.trans (cancel.trans (Arithmetic.Add.coherentAdd_zero_left finish)))

/-- Operationally equal retained increments transport an actual prefix to the two original terminal values.

Both paths retain their original endpoints and actual source-program
words. Their source comparison and finite endpoint FTC reconstruct both
finishes from the same increment; additive translation leaves the actual
joining-path increment as target minus source.
-/
def finishDifference_of_integrals_eq {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (joiningPath : PrimitivePath leftStart rightStart)
    (same : Equivalence.NamedEquivalent left.integralSum.name right.integralSum.name) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name joiningPath.integralSum.name := by
  have rightReading : Equivalence.NamedEquivalent
      (CoherentNamed.add rightStart left.integralSum).name rightFinish.name :=
    (Congruence.coherentAdd_respects rightStart rightStart left.integralSum right.integralSum
      (Equivalence.NamedEquivalent.refl _) same).trans right.reconstruct
  exact (primitiveDifference_respects leftFinish (CoherentNamed.add leftStart left.integralSum)
    rightFinish (CoherentNamed.add rightStart left.integralSum) left.reconstruct.symm rightReading.symm).trans
      ((primitiveDifference_translate leftStart rightStart left.integralSum).trans
        joiningPath.integralSum_eq_difference.symm)

/-- Adopt three completed original FTC comparisons to transport equal increments between actual endpoint owners.

The two retained paths and their joining path supply every original source
program. The two actual increment observations have exact readbacks to
those paths; their completed FTCs retain literal original provenance.
The adopter consumes the supplied increments and all three FTC values,
without folding a source word or executing its FTC again.
-/
def finishDifferenceOfComparisons {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (joiningPath : PrimitivePath leftStart rightStart)
    (leftIncrement rightIncrement : CoherentNamed)
    (leftIncrement_original : leftIncrement = left.integralSum)
    (rightIncrement_original : rightIncrement = right.integralSum)
    (same : Equivalence.NamedEquivalent leftIncrement.name rightIncrement.name)
    (leftFTC : Equivalence.NamedEquivalent left.integralSum.name (primitiveDifference leftStart leftFinish).name)
    (_leftFTC_original : leftFTC = left.integralSum_eq_difference)
    (rightFTC : Equivalence.NamedEquivalent right.integralSum.name (primitiveDifference rightStart rightFinish).name)
    (_rightFTC_original : rightFTC = right.integralSum_eq_difference)
    (joiningFTC : Equivalence.NamedEquivalent joiningPath.integralSum.name
      (primitiveDifference leftStart rightStart).name)
    (_joiningFTC_original : joiningFTC = joiningPath.integralSum_eq_difference) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name joiningPath.integralSum.name := by
  have leftCompared : Equivalence.NamedEquivalent leftIncrement.name
      (primitiveDifference leftStart leftFinish).name :=
    Eq.ndrec (motive := fun increment : CoherentNamed => Equivalence.NamedEquivalent increment.name
      (primitiveDifference leftStart leftFinish).name) leftFTC leftIncrement_original.symm
  have rightCompared : Equivalence.NamedEquivalent rightIncrement.name
      (primitiveDifference rightStart rightFinish).name :=
    Eq.ndrec (motive := fun increment : CoherentNamed => Equivalence.NamedEquivalent increment.name
      (primitiveDifference rightStart rightFinish).name) rightFTC rightIncrement_original.symm
  let leftReading := reconstructComparison leftStart leftFinish leftIncrement leftCompared
  let rightReconstruction := reconstructComparison rightStart rightFinish rightIncrement rightCompared
  have rightReading : Equivalence.NamedEquivalent
      (CoherentNamed.add rightStart leftIncrement).name rightFinish.name :=
    (Congruence.coherentAdd_respects rightStart rightStart leftIncrement rightIncrement
      (Equivalence.NamedEquivalent.refl _) same).trans rightReconstruction
  exact (primitiveDifference_respects leftFinish (CoherentNamed.add leftStart leftIncrement)
    rightFinish (CoherentNamed.add rightStart leftIncrement) leftReading.symm rightReading.symm).trans
      ((primitiveDifference_translate leftStart rightStart leftIncrement).trans joiningFTC.symm)

/-- Equal retained program words transport an actual prefix increment to the two original terminal values.

Both original words identify their actual source sums literally. The
operational increment law then derives the original terminal difference,
retaining the exact original endpoints and joining path.
-/
def finishDifference_of_programs_eq {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (joiningPath : PrimitivePath leftStart rightStart) (programs_eq : left.programs = right.programs) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name joiningPath.integralSum.name := by
  have reading : left.integralSum = right.integralSum := by
    rw [right.integralSum_eq_outputSum, left.integralSum_eq_outputSum, programs_eq]
  exact left.finishDifference_of_integrals_eq right joiningPath (reading ▸ Equivalence.NamedEquivalent.refl _)

/-- Compare actual retained path increments through operational identifications of both original endpoints.

The two paths keep every supplied program and overlap certificate. Their
original endpoint-difference laws transport the actual ordered output sums;
no new integration program or endpoint name is constructed. -/
def integralSum_respects {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (start : Equivalence.NamedEquivalent leftStart.name rightStart.name)
    (finish : Equivalence.NamedEquivalent leftFinish.name rightFinish.name) :
    Equivalence.NamedEquivalent left.integralSum.name right.integralSum.name :=
  left.integralSum_eq_difference.trans
    ((primitiveDifference_respects _ _ _ _ start finish).trans right.integralSum_eq_difference.symm)

/-- Compare three actual retained source paths when the third has the sum of the two original endpoints.

All ordered program banks remain unchanged. Their genuine primitive FTC
laws, the supplied endpoint identifications and finite additive linearity
derive the actual integral-output sum; no desired integral reading is data.
-/
def integralSum_eq_add {leftStart leftFinish rightStart rightFinish sumStart sumFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (sum : PrimitivePath sumStart sumFinish)
    (start : Equivalence.NamedEquivalent sumStart.name (CoherentNamed.add leftStart rightStart).name)
    (finish : Equivalence.NamedEquivalent sumFinish.name (CoherentNamed.add leftFinish rightFinish).name) :
    Equivalence.NamedEquivalent sum.integralSum.name (CoherentNamed.add left.integralSum right.integralSum).name := by
  have endpoints := sum.integralSum_eq_difference.trans
    (primitiveDifference_respects sumStart (CoherentNamed.add leftStart rightStart)
      sumFinish (CoherentNamed.add leftFinish rightFinish) start finish)
  have parts : Equivalence.NamedEquivalent (CoherentNamed.add left.integralSum right.integralSum).name
      (CoherentNamed.add (primitiveDifference leftStart leftFinish)
        (primitiveDifference rightStart rightFinish)).name :=
    Congruence.coherentAdd_respects left.integralSum (primitiveDifference leftStart leftFinish)
      right.integralSum (primitiveDifference rightStart rightFinish)
      left.integralSum_eq_difference right.integralSum_eq_difference
  exact endpoints.trans ((primitiveDifference_add leftStart leftFinish rightStart rightFinish).symm.trans parts.symm)

/-- Actual additive source increments and initial values reconstruct the sum of the original finishes.

All three paths keep their original endpoints and ordered program banks.
Finite primitive FTC and additive interchange derive the finishing output
comparison from the supplied source-increment comparison; no finishing
balance or logarithmic branch identity is an input.
-/
def finish_eq_add_of_integrals_eq {leftStart leftFinish rightStart rightFinish sumStart sumFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (sum : PrimitivePath sumStart sumFinish)
    (start : Equivalence.NamedEquivalent sumStart.name (CoherentNamed.add leftStart rightStart).name)
    (increments : Equivalence.NamedEquivalent sum.integralSum.name
      (CoherentNamed.add left.integralSum right.integralSum).name) :
    Equivalence.NamedEquivalent sumFinish.name (CoherentNamed.add leftFinish rightFinish).name := by
  have source := Congruence.coherentAdd_respects sumStart (CoherentNamed.add leftStart rightStart)
    sum.integralSum (CoherentNamed.add left.integralSum right.integralSum) start increments
  have rearrange := Coherent.Additive.coherentAdd_interchange
    leftStart rightStart left.integralSum right.integralSum
  have finishes := Congruence.coherentAdd_respects
    (CoherentNamed.add leftStart left.integralSum) leftFinish
    (CoherentNamed.add rightStart right.integralSum) rightFinish left.reconstruct right.reconstruct
  exact sum.reconstruct.symm.trans (source.trans (rearrange.trans finishes))

/-- Translate both original endpoints of a retained primitive path by the same supplied correction.

Every original edge, overlap and source-program occurrence is retained.
Translation changes the endpoint presentations and their finite FTC
certificates; it does not produce another integration program.
-/
@[expose] def translate : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    (correction : CoherentNamed) →
      PrimitivePath (CoherentNamed.add start correction) (CoherentNamed.add finish correction)
  | _, _, .nil value, correction => .nil (CoherentNamed.add value correction)
  | _, _, .cons head tail, correction => .cons (head.translate correction) (tail.translate correction)
  | _, _, .overlap head tail shared, correction => .overlap (head.translate correction) (tail.translate correction)
      (Congruence.coherentAdd_respects _ _ correction correction shared (Equivalence.NamedEquivalent.refl _))

/-- Primitive-path translation retains the complete original source-program word literally. -/
theorem translate_programs : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    (correction : CoherentNamed) → (path.translate correction).programs = path.programs
  | _, _, .nil _, _ => rfl
  | _, _, .cons head tail, correction => congrArg (List.cons head.program) (tail.translate_programs correction)
  | _, _, .overlap head tail _, correction => congrArg (List.cons head.program) (tail.translate_programs correction)

/-- Endpoint translation leaves the original ordered source-output sum literally unchanged. -/
theorem translate_integralSum {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (correction : CoherentNamed) : (path.translate correction).integralSum = path.integralSum := by
  rewrite [(path.translate correction).integralSum_eq_outputSum, path.translate_programs,
    path.integralSum_eq_outputSum]
  rfl

/-- Append original primitive paths whose middle coherent owner is literally shared.

The recursion preserves every original edge program and overlap certificate
of the first path and returns the second path at its original endpoint. -/
@[expose] def append {start middle finish : CoherentNamed}
    (first : PrimitivePath start middle) (second : PrimitivePath middle finish) :
    PrimitivePath start finish :=
  match first with
  | .nil _ => second
  | .cons head tail => .cons head (tail.append second)
  | .overlap head tail shared => .overlap head (tail.append second) shared

/-- Original path concatenation retains the exact two original ordered program lists. -/
theorem append_programs : {start middle finish : CoherentNamed} →
    (first : PrimitivePath start middle) → (second : PrimitivePath middle finish) →
      (first.append second).programs = first.programs ++ second.programs
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons head tail, second =>
      congrArg (List.cons head.program) (tail.append_programs second)
  | _, _, _, .overlap head tail _, second =>
      congrArg (List.cons head.program) (tail.append_programs second)

/-- Appending original primitive paths adds their original integral output sums operationally. -/
@[expose] def append_integralSum : {start middle finish : CoherentNamed} →
    (first : PrimitivePath start middle) → (second : PrimitivePath middle finish) →
      Equivalence.NamedEquivalent (first.append second).integralSum.name
        (CoherentNamed.add first.integralSum second.integralSum).name
  | _, _, _, .nil _, _ =>
      Equivalence.NamedEquivalent.symm (Arithmetic.Add.coherentAdd_zero_left _)
  | _, _, _, .cons head tail, second =>
      Equivalence.NamedEquivalent.trans
        (Congruence.coherentAdd_respects
          head.program.output head.program.output
          (tail.append second).integralSum
          (CoherentNamed.add tail.integralSum second.integralSum)
          (Equivalence.NamedEquivalent.refl _) (tail.append_integralSum second))
        (Equivalence.NamedEquivalent.symm (Arithmetic.Add.coherentAdd_assoc _ _ _))
  | _, _, _, .overlap head tail _, second =>
      Equivalence.NamedEquivalent.trans
        (Congruence.coherentAdd_respects
          head.program.output head.program.output
          (tail.append second).integralSum
          (CoherentNamed.add tail.integralSum second.integralSum)
          (Equivalence.NamedEquivalent.refl _) (tail.append_integralSum second))
        (Equivalence.NamedEquivalent.symm (Arithmetic.Add.coherentAdd_assoc _ _ _))

end PrimitivePath

/-- Accumulate the original finite program outputs from the retained initial coherent value.

Each step advances the exact current start by the original indexed program output before reading the remaining original
indices. -/
@[expose] def cumulativePrimitiveFinish : {count : Nat} -> CoherentNamed ->
    (Fin count -> Program.Comparison.RefinementProgram) -> CoherentNamed
  | 0, start, _programs => start
  | count + 1, start, programs =>
      Primitive.cumulativePrimitiveFinish
        (CoherentNamed.add start
          (programs 0).output)
        (fun index : Fin count => programs index.succ)

/-- Build the exact primitive path through the accumulated original program outputs.

Every edge retains its original program and the certificate that its output equals the corresponding successive
primitive difference. -/
@[expose] def cumulativePrimitivePath : {count : Nat} ->
    (start : CoherentNamed) -> (programs : Fin count -> Program.Comparison.RefinementProgram)
      ->
      PrimitivePath start (cumulativePrimitiveFinish start programs)
  | 0, start, _programs => .nil start
  | count + 1, start, programs =>
      let finish := CoherentNamed.add start
        (programs 0).output
      .cons
        { program := programs 0
          integral_eq_difference :=
            increment_eq_primitiveDifference start (programs 0).output }
        (Primitive.cumulativePrimitivePath finish
          (fun index : Fin count => programs index.succ))

/-- The constructed primitive path's output sum is equivalent to the original indexed named sum.

The same finite program function supplies every retained edge and named-sum
entry. Successor recursion compares the head output and the same indexed tail. -/
@[expose] def cumulativePrimitivePath_integralSum_equivalent_sumNamed :
    {count : Nat} -> (start : CoherentNamed) ->
      (programs : Fin count -> Program.Comparison.RefinementProgram) ->
        Equivalence.NamedEquivalent
          (cumulativePrimitivePath start programs).integralSum.name
          (PeriodMatrix.sumNamed fun index => (programs index).output).name
  | 0, start, _programs => by
      change Equivalence.NamedEquivalent
        (CoherentNamed.Coherence.exact 0).name
        (PeriodMatrix.geometricNamed
          (Geometric.GeometricApproximation.exact
            0)).name
      exact Equivalence.NamedEquivalent.symm
        Geometric.Coherent.Comparison.geometricZero_equivalent_exact
  | count + 1, start, programs => by
      change Equivalence.NamedEquivalent
        (CoherentNamed.add
          (programs 0).output
          (cumulativePrimitivePath
            (CoherentNamed.add start
              (programs 0).output)
            (fun index : Fin count => programs index.succ)).integralSum).name
        (CoherentNamed.add
          (programs 0).output
          (PeriodMatrix.sumNamed fun index : Fin count =>
            (programs index.succ).output)).name
      exact Congruence.coherentAdd_respects
        (programs 0).output (programs 0).output
        (cumulativePrimitivePath
          (CoherentNamed.add start
            (programs 0).output)
          (fun index : Fin count => programs index.succ)).integralSum
        (PeriodMatrix.sumNamed fun index : Fin count => (programs index.succ).output)
        (Equivalence.NamedEquivalent.refl _)
        (Primitive.cumulativePrimitivePath_integralSum_equivalent_sumNamed
          (CoherentNamed.add start
            (programs 0).output)
          (fun index : Fin count => programs index.succ))

/-- The accumulated original finish is equivalent to original start plus the same indexed program-output sum.

Every step retains its current coherent start and the next program output.
The comparison reassociates their ordered additions without choosing new names. -/
@[expose] def cumulativePrimitiveFinish_equivalent_add_sumNamed :
    {count : Nat} -> (start : CoherentNamed) ->
      (programs : Fin count -> Program.Comparison.RefinementProgram) ->
        Equivalence.NamedEquivalent
          (cumulativePrimitiveFinish start programs).name
          (CoherentNamed.add start
            (PeriodMatrix.sumNamed fun index => (programs index).output)).name
  | 0, start, _programs => by
      let exactZero := CoherentNamed.Coherence.exact 0
      let geometricZero := PeriodMatrix.geometricNamed
        (Geometric.GeometricApproximation.exact 0)
      have insertExact : Equivalence.NamedEquivalent start.name
          (CoherentNamed.add start exactZero).name :=
        Equivalence.NamedEquivalent.symm
          (Arithmetic.Add.coherentAdd_zero_right start)
      have replaceZero : Equivalence.NamedEquivalent
          (CoherentNamed.add start exactZero).name
          (CoherentNamed.add start geometricZero).name :=
        Congruence.coherentAdd_respects
          start start exactZero geometricZero
          (Equivalence.NamedEquivalent.refl start.name)
          (Equivalence.NamedEquivalent.symm
            Geometric.Coherent.Comparison.geometricZero_equivalent_exact)
      simpa only [cumulativePrimitiveFinish, PeriodMatrix.sumNamed, exactZero,
        geometricZero] using
        Equivalence.NamedEquivalent.trans insertExact
          replaceZero
  | count + 1, start, programs => by
      let nextStart := CoherentNamed.add start
        (programs 0).output
      let tailPrograms := fun index : Fin count => programs index.succ
      have tailEquivalent :=
        Primitive.cumulativePrimitiveFinish_equivalent_add_sumNamed nextStart
          tailPrograms
      have associate := Arithmetic.Add.coherentAdd_assoc
        start (programs 0).output
          (PeriodMatrix.sumNamed fun index : Fin count => (programs index.succ).output)
      simpa only [cumulativePrimitiveFinish, PeriodMatrix.sumNamed, nextStart,
        tailPrograms, CoherentNamed.add] using
        Equivalence.NamedEquivalent.trans tailEquivalent
          associate

/-- Starting the original accumulation at exact zero gives the original indexed program-output sum.

The zero-start comparison composes the original accumulated-finish certificate
with the retained named sum's left-zero identity. -/
@[expose] def cumulativePrimitiveFinish_zero_equivalent_sumNamed {count : Nat}
    (programs : Fin count -> Program.Comparison.RefinementProgram) :
    Equivalence.NamedEquivalent
      (cumulativePrimitiveFinish
        (CoherentNamed.Coherence.exact 0) programs).name
      (PeriodMatrix.sumNamed fun index => (programs index).output).name :=
  Equivalence.NamedEquivalent.trans
    (cumulativePrimitiveFinish_equivalent_add_sumNamed
      (CoherentNamed.Coherence.exact 0) programs)
    (Arithmetic.Add.coherentAdd_zero_left
      (PeriodMatrix.sumNamed fun index => (programs index).output))

set_option genInjectivity false in
/-- A retained primitive path whose exact endpoint names are coherently equivalent.

The closure certificate keeps both original start and finish owners rather than identifying their retained processes. -/
structure ClosedPrimitiveBoundary where
  /-- The retained original initial coherent primitive value. -/ start : CoherentNamed
  /-- The retained original final coherent primitive value. -/ finish : CoherentNamed
  /-- The original primitive path indexed by these exact endpoints. -/ path : PrimitivePath start finish
  /-- The original finish and start names are coherently equivalent. -/ closed : Equivalence.NamedEquivalent finish.name
    start.name

constructive_injectivity ClosedPrimitiveBoundary

namespace ClosedPrimitiveBoundary

/-- Close an original primitive path at its literally retained initial coherent owner.

The endpoint type already supplies closure. No comparison of unrelated
endpoints or base coordinates is used to construct the boundary. -/
@[expose] def ofLoop {value : CoherentNamed} (path : PrimitivePath value value) :
    ClosedPrimitiveBoundary :=
  ⟨value, value, path, Equivalence.NamedEquivalent.refl _⟩

/-- Read the original closed boundary path's retained integral output sum. -/
@[expose] def integralSum (boundary : ClosedPrimitiveBoundary) : CoherentNamed :=
  boundary.path.integralSum

/-- The retained closed primitive boundary's output sum is coherently equivalent to exact zero.

The original path supplies its endpoint-difference comparison, and the closure
witness compares the retained finish with its retained start. -/
@[expose] def integralSum_zero (boundary : ClosedPrimitiveBoundary) :
    Equivalence.NamedEquivalent boundary.integralSum.name
      (CoherentNamed.Coherence.exact 0).name := by
  let negativeStart :=
    CoherentNamed.neg boundary.start
  have closeDifference : Equivalence.NamedEquivalent
      (primitiveDifference boundary.start boundary.finish).name
      (primitiveDifference boundary.start boundary.start).name := by
    simpa only [primitiveDifference, negativeStart,
      CoherentNamed.add] using
      Congruence.coherentAdd_respects
        negativeStart negativeStart boundary.finish boundary.start
        (Equivalence.NamedEquivalent.refl negativeStart.name)
        boundary.closed
  exact Equivalence.NamedEquivalent.trans
    boundary.path.integralSum_eq_difference
    (Equivalence.NamedEquivalent.trans closeDifference
      (primitiveDifference_self_zero boundary.start))

end ClosedPrimitiveBoundary

/-- Read the exact-zero coherent comparison for the original closed primitive boundary. -/
@[expose] def exactDifferential_closed_operational_zero
    (boundary : ClosedPrimitiveBoundary) :
    Equivalence.NamedEquivalent boundary.integralSum.name
      (CoherentNamed.Coherence.exact 0).name :=
  boundary.integralSum_zero

namespace PrimitivePath.Integral

/-- Saved additive source increments preserve the actual product-minus-input-sum initial transition.

All three original Integral caches supply their completed FTCs and saved
source outputs. The genuine increment comparison and operational additive
interchange cancel only the shared increment, keeping the original
initial discrepancy explicit. No anchor alignment or final-output
balance is assumed, and no source fold or FTC is executed again.
-/
def addDifferenceComparison {leftStart leftFinish rightStart rightFinish sumStart sumFinish : CoherentNamed}
    {leftPath : PrimitivePath leftStart leftFinish} {rightPath : PrimitivePath rightStart rightFinish}
    {sumPath : PrimitivePath sumStart sumFinish}
    (actual : Integral sumPath) (left : Integral leftPath) (right : Integral rightPath)
    (increments : Equivalence.NamedEquivalent actual.output.name
      (CoherentNamed.add left.output right.output).name) :
    Equivalence.NamedEquivalent
      (primitiveDifference (CoherentNamed.add leftFinish rightFinish) sumFinish).name
      (primitiveDifference (CoherentNamed.add leftStart rightStart) sumStart).name := by
  let start := CoherentNamed.add leftStart rightStart
  let increment := CoherentNamed.add left.output right.output
  have first : Equivalence.NamedEquivalent (CoherentNamed.add start increment).name
      (CoherentNamed.add leftFinish rightFinish).name :=
    (Coherent.Additive.coherentAdd_interchange leftStart rightStart left.output right.output).trans
      (Congruence.coherentAdd_respects _ _ _ _ left.finishComparison right.finishComparison)
  have second : Equivalence.NamedEquivalent (CoherentNamed.add sumStart increment).name sumFinish.name :=
    (Congruence.coherentAdd_respects sumStart sumStart increment actual.output
      (Equivalence.NamedEquivalent.refl _) increments.symm).trans actual.finishComparison
  exact (primitiveDifference_respects (CoherentNamed.add leftFinish rightFinish)
    (CoherentNamed.add start increment) sumFinish (CoherentNamed.add sumStart increment)
    first.symm second.symm).trans (primitiveDifference_translate start sumStart increment)

/-- Actual initial alignment and saved additive source outputs align the three original finishes.

The same completed Integral observations reconstruct their own endpoints.
Only the supplied genuine initial alignment cancels its actual discrepancy;
the final alignment follows from the derived source comparison, without
another program output, source fold or finite FTC construction.
-/
def finishAddComparison {leftStart leftFinish rightStart rightFinish sumStart sumFinish : CoherentNamed}
    {leftPath : PrimitivePath leftStart leftFinish} {rightPath : PrimitivePath rightStart rightFinish}
    {sumPath : PrimitivePath sumStart sumFinish}
    (actual : Integral sumPath) (left : Integral leftPath) (right : Integral rightPath)
    (initial : Equivalence.NamedEquivalent sumStart.name (CoherentNamed.add leftStart rightStart).name)
    (increments : Equivalence.NamedEquivalent actual.output.name
      (CoherentNamed.add left.output right.output).name) :
    Equivalence.NamedEquivalent sumFinish.name (CoherentNamed.add leftFinish rightFinish).name := by
  have source := Congruence.coherentAdd_respects sumStart (CoherentNamed.add leftStart rightStart)
    actual.output (CoherentNamed.add left.output right.output) initial increments
  have rearrange := Coherent.Additive.coherentAdd_interchange leftStart rightStart left.output right.output
  have finishes := Congruence.coherentAdd_respects
    (CoherentNamed.add leftStart left.output) leftFinish
    (CoherentNamed.add rightStart right.output) rightFinish left.finishComparison right.finishComparison
  exact actual.finishComparison.symm.trans (source.trans (rearrange.trans finishes))

/-- Compare original terminal outputs through their genuine retained initial joining source.

All three completed Integrals retain their own original paths, chart
endpoints, outputs, head banks and finite FTC controllers. The joining
FTC replaces only the named initial target-minus-source difference;
its actual output remains explicit beside right-minus-left source
increments. No initial equality, source balance, winding integer or
exponential alignment is supplied or inferred.
-/
def pairJoiningComparison {leftStart leftFinish rightStart rightFinish : CoherentNamed}
    {leftPath : PrimitivePath leftStart leftFinish} {rightPath : PrimitivePath rightStart rightFinish}
    {joiningPath : PrimitivePath leftStart rightStart}
    (left : Integral leftPath) (right : Integral rightPath) (joining : Integral joiningPath) :
    Equivalence.NamedEquivalent (primitiveDifference leftFinish rightFinish).name
      (CoherentNamed.add joining.output (primitiveDifference left.output right.output)).name :=
  (left.pairComparison right).trans
    (Congruence.coherentAdd_respects (primitiveDifference leftStart rightStart) joining.output
      (primitiveDifference left.output right.output) (primitiveDifference left.output right.output)
      joining.comparison.symm (Equivalence.NamedEquivalent.refl _))

open Program.Gaussian.Basic (RefinementProgram)

/-- Fold the supplied original heads and retained edge controllers into the actual endpoint increment. -/
private def foldHeads : {start finish : CoherentNamed} → (path : PrimitivePath start finish) →
    (observed : List CoherentNamed) →
    List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs →
    (output : { value : CoherentNamed // value = path.integralSum }) ×
      Equivalence.NamedEquivalent output.val.name (primitiveDifference start finish).name
  | _, _, .nil value, _, _ =>
      ⟨⟨CoherentNamed.Coherence.exact 0, rfl⟩, (primitiveDifference_self_zero value).symm⟩
  | _, _, .cons _ _, [], original => by
      have impossible : False := by cases original
      exact False.elim impossible
  | _, _, .cons edge tail, head :: remaining, original => by
      have first : head = edge.program.output := by cases original; assumption
      have rest : List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) =>
          value = program.output) remaining tail.programs := by cases original; assumption
      let later := foldHeads tail remaining rest
      let output := CoherentNamed.add head later.1.val
      have outputOriginal : output = (PrimitivePath.cons edge tail).integralSum :=
        congrArg₂ CoherentNamed.add first later.1.property
      have own : Equivalence.NamedEquivalent head.name (primitiveDifference _ _).name :=
        first.symm ▸ edge.integral_eq_difference
      let compared := Congruence.coherentAdd_respects head (primitiveDifference _ _)
        later.1.val (primitiveDifference _ _) own later.2
      exact ⟨⟨output, outputOriginal⟩, compared.trans (primitiveDifference_compose _ _ _)⟩
  | _, _, .overlap _ _ _, [], original => by
      have impossible : False := by cases original
      exact False.elim impossible
  | _, _, .overlap edge tail shared, head :: remaining, original => by
      have first : head = edge.program.output := by cases original; assumption
      have rest : List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) =>
          value = program.output) remaining tail.programs := by cases original; assumption
      let later := foldHeads tail remaining rest
      let output := CoherentNamed.add head later.1.val
      have outputOriginal : output = (PrimitivePath.overlap edge tail shared).integralSum :=
        congrArg₂ CoherentNamed.add first later.1.property
      have own : Equivalence.NamedEquivalent head.name (primitiveDifference _ _).name :=
        first.symm ▸ edge.integral_eq_difference
      let compared := Congruence.coherentAdd_respects head (primitiveDifference _ _)
        later.1.val (primitiveDifference _ _)
        (own.trans (primitiveDifference_finish_respects _ _ _ shared)) later.2
      exact ⟨⟨output, outputOriginal⟩, compared.trans (primitiveDifference_compose _ _ _)⟩

/-- Fold supplied original head observations through the same retained primitive path.

Every ordered head is linked to its actual programme by the supplied
entry equation. The original edge controllers derive the endpoint
comparison; only the missing additive output and its finite comparison
are constructed. The complete supplied head list is retained literally;
no programme output factory or chart is executed.
-/
def ofHeads {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (observed : List CoherentNamed)
    (original : List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs) : Integral path :=
  ⟨foldHeads path observed original, ⟨observed, original⟩⟩

/-- Supplied-head integration retains the complete ordered observation list literally. -/
theorem ofHeads_heads {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (observed : List CoherentNamed)
    (original : List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs) :
    (ofHeads path observed original).heads = observed := by
  exact Eq.trans rfl rfl

/-- Derive a missing FTC from original heads while adopting the same already completed whole output.

The original primitive path supplies every edge controller and overlap.
Its whole output and ordered head observations remain supplied caches.
Only missing proper-tail folds and their finite comparisons are formed
through the original head-fold branch; the whole fold is never rebuilt.
-/
def ofHeadsAndOutput {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (observed : List CoherentNamed)
    (original : List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs) : Integral path := by
  have compared : Equivalence.NamedEquivalent output.name (primitiveDifference start finish).name := by
    cases path with
    | nil =>
        exact Eq.ndrec (motive := fun name : CoherentNamed => Equivalence.NamedEquivalent name.name
          (primitiveDifference start start).name) (primitiveDifference_self_zero start).symm outputOriginal.symm
    | cons edge tail =>
        cases observed with
        | nil =>
            have impossible : False := by cases original
            exact False.elim impossible
        | cons head remaining =>
            have first : head = edge.program.output := by cases original; assumption
            have rest : List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) =>
                value = program.output) remaining tail.programs := by cases original; assumption
            let later := foldHeads tail remaining rest
            have whole : output = CoherentNamed.add head later.1.val :=
              outputOriginal.trans (congrArg₂ CoherentNamed.add first later.1.property).symm
            have own : Equivalence.NamedEquivalent head.name (primitiveDifference _ _).name :=
              first.symm ▸ edge.integral_eq_difference
            let relation := (Congruence.coherentAdd_respects head _ later.1.val _ own later.2).trans
              (primitiveDifference_compose _ _ _)
            exact Eq.ndrec (motive := fun name : CoherentNamed => Equivalence.NamedEquivalent name.name
              (primitiveDifference _ _).name) relation whole.symm
    | overlap edge tail shared =>
        cases observed with
        | nil =>
            have impossible : False := by cases original
            exact False.elim impossible
        | cons head remaining =>
            have first : head = edge.program.output := by cases original; assumption
            have rest : List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) =>
                value = program.output) remaining tail.programs := by cases original; assumption
            let later := foldHeads tail remaining rest
            have whole : output = CoherentNamed.add head later.1.val :=
              outputOriginal.trans (congrArg₂ CoherentNamed.add first later.1.property).symm
            have own : Equivalence.NamedEquivalent head.name (primitiveDifference _ _).name :=
              first.symm ▸ edge.integral_eq_difference
            let relation := (Congruence.coherentAdd_respects head _ later.1.val _
              (own.trans (primitiveDifference_finish_respects _ _ _ shared)) later.2).trans
                (primitiveDifference_compose _ _ _)
            exact Eq.ndrec (motive := fun name : CoherentNamed => Equivalence.NamedEquivalent name.name
              (primitiveDifference _ _).name) relation whole.symm
  exact ofObservations path output outputOriginal compared observed original

/-- Whole-output head adoption retains the exact supplied completed output. -/
theorem ofHeadsAndOutput_output {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (observed : List CoherentNamed)
    (original : List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs) :
    (ofHeadsAndOutput path output outputOriginal observed original).output = output := by
  exact Eq.trans rfl rfl

/-- Whole-output head adoption retains the same complete ordered head bank. -/
theorem ofHeadsAndOutput_heads {start finish : CoherentNamed} (path : PrimitivePath start finish)
    (output : CoherentNamed) (outputOriginal : output = path.integralSum)
    (observed : List CoherentNamed)
    (original : List.Forall₂ (fun (head : CoherentNamed) (program : RefinementProgram) =>
      head = program.output) observed path.programs) :
    (ofHeadsAndOutput path output outputOriginal observed original).heads = observed := by
  exact Eq.trans rfl rfl

universe u v

/-- Assemble only missing outer proper-tail folds from the same completed heterogeneous source integrals. -/
private def joinedObservations {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), Integral (source step)) :
    {first : Vertex} → {vertices : List Vertex} → (path : Data.List.Path Step Included first vertices) →
      (last : Vertex) → path.terminal = last →
      (output : {value : CoherentNamed // value = Coherent.Additive.Sum.sumList
        (path.readSteps (fun step => (observed step).output))}) ×
      Equivalence.NamedEquivalent output.val.name
        (primitiveDifference (endpoint first) (endpoint last)).name
  | _, _, .nil first _, _, same =>
      same ▸ ⟨⟨CoherentNamed.Coherence.exact 0, rfl⟩, (primitiveDifference_self_zero (endpoint first)).symm⟩
  | _, _, .cons step tail, last, same =>
      let retained := joinedObservations endpoint source observed tail last same
      let head := observed step
      let output := CoherentNamed.add head.output retained.1.val
      have original : output = Coherent.Additive.Sum.sumList
          ((Data.List.Path.cons step tail).readSteps (fun actual => (observed actual).output)) :=
        congrArg (CoherentNamed.add head.output) retained.1.property
      let compared := (Congruence.coherentAdd_respects head.output _ retained.1.val _
        head.comparison retained.2).trans (primitiveDifference_compose _ _ _)
      ⟨⟨output, original⟩, compared⟩

/-- Compare a supplied outer fold against one retained terminal vertex without rereading suffix terminals. -/
private def pathComparisonTo {Vertex : Type u} {Step : Vertex → Vertex → Type v}
    {Included : Vertex → Prop} (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), Integral (source step)) :
    {first : Vertex} → {vertices : List Vertex} → (path : Data.List.Path Step Included first vertices) →
      (last : Vertex) → path.terminal = last → (output : CoherentNamed) →
      output = Coherent.Additive.Sum.sumList (path.readSteps (fun step => (observed step).output)) →
      Equivalence.NamedEquivalent output.name (primitiveDifference (endpoint first) (endpoint last)).name
  | _, _, .nil first _, _, same, _, outputOriginal =>
      same ▸ Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name
        (primitiveDifference (endpoint first) (endpoint first)).name)
        (primitiveDifference_self_zero (endpoint first)).symm outputOriginal.symm
  | _, _, .cons step tail, last, same, output, outputOriginal =>
      let retained := joinedObservations endpoint source observed tail last same
      let head := observed step
      have original : output = CoherentNamed.add head.output retained.1.val :=
        outputOriginal.trans (congrArg (CoherentNamed.add head.output) retained.1.property).symm
      let compared := (Congruence.coherentAdd_respects head.output _ retained.1.val _
        head.comparison retained.2).trans (primitiveDifference_compose _ _ _)
      Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name
        (primitiveDifference _ _).name) compared original.symm

/-- Telescope supplied whole-source observations along their actual heterogeneous endpoint path.

Each retained step selects its original primitive path and completed
Integral. Their programme words may have different lengths. The original
outer path supplies literal endpoint incidence and signed occurrence order;
its saved whole fold is adopted directly. Only missing proper-tail sums
and additive comparisons are constructed, using each original cached FTC.
No source programme, head observation or integral comparison is replayed.
-/
def pathComparison_ofObservations {Vertex : Type u} {Step : Vertex → Vertex → Type v}
    {Included : Vertex → Prop} (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), Integral (source step))
    {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
    (output : CoherentNamed) (outputOriginal : output = Coherent.Additive.Sum.sumList
      (path.readSteps (fun step => (observed step).output))) :
    Equivalence.NamedEquivalent output.name
      (primitiveDifference (endpoint first) (endpoint path.terminal)).name :=
  let last := path.terminal
  pathComparisonTo endpoint source observed path last rfl output outputOriginal

end PrimitivePath.Integral

end Purelib.Integration.Path.Primitive

end

public section

namespace Purelib.Integration.Path.Primitive

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-- Multiplication carries the original endpoint difference to the difference of the same scaled endpoints.

The finite comparison distributes the actual product and transports its
negative first endpoint through the original operational negation law.
Both endpoint names and the supplied factor remain retained operands.
-/
def primitiveDifference_mul (factor first last : CoherentNamed) :
    Equivalence.NamedEquivalent (CoherentNamed.mul factor (primitiveDifference first last)).name
      (primitiveDifference (CoherentNamed.mul factor first) (CoherentNamed.mul factor last)).name := by
  have negative : Equivalence.NamedEquivalent (CoherentNamed.mul factor (CoherentNamed.neg first)).name
      (CoherentNamed.neg (CoherentNamed.mul factor first)).name :=
    (Product.Laws.coherentMul_comm factor (CoherentNamed.neg first)).trans
      ((Arithmetic.Mul.coherentNeg_mul first factor).trans
        (Coherent.Additive.coherentNeg_respects (CoherentNamed.mul first factor) (CoherentNamed.mul factor first)
          (Product.Laws.coherentMul_comm first factor)))
  exact (Arithmetic.Distributive.coherentMul_add_left factor (CoherentNamed.neg first) last).trans
    (Sum.Congruence.coherentAdd_respects
      (CoherentNamed.mul factor (CoherentNamed.neg first)) (CoherentNamed.neg (CoherentNamed.mul factor first))
      (CoherentNamed.mul factor last) (CoherentNamed.mul factor last)
      negative (Equivalence.NamedEquivalent.refl (CoherentNamed.mul factor last).name))

/-- Two retained scaled endpoint differences combine into the difference of their two endpoint combinations.

The construction uses the same two factors and four endpoint names.
Independent source programmes, observations and subdivision counts are
not selected or identified by this finite arithmetic comparison.
-/
def primitiveDifference_linear (leftFactor rightFactor leftFirst leftLast rightFirst rightLast : CoherentNamed) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul leftFactor (primitiveDifference leftFirst leftLast))
        (CoherentNamed.mul rightFactor (primitiveDifference rightFirst rightLast))).name
      (primitiveDifference
        (CoherentNamed.add (CoherentNamed.mul leftFactor leftFirst) (CoherentNamed.mul rightFactor rightFirst))
        (CoherentNamed.add (CoherentNamed.mul leftFactor leftLast) (CoherentNamed.mul rightFactor rightLast))).name :=
  (Sum.Congruence.coherentAdd_respects
    (CoherentNamed.mul leftFactor (primitiveDifference leftFirst leftLast))
    (primitiveDifference (CoherentNamed.mul leftFactor leftFirst) (CoherentNamed.mul leftFactor leftLast))
    (CoherentNamed.mul rightFactor (primitiveDifference rightFirst rightLast))
    (primitiveDifference (CoherentNamed.mul rightFactor rightFirst) (CoherentNamed.mul rightFactor rightLast))
    (primitiveDifference_mul leftFactor leftFirst leftLast)
    (primitiveDifference_mul rightFactor rightFirst rightLast)).trans
      (primitiveDifference_add (CoherentNamed.mul leftFactor leftFirst) (CoherentNamed.mul leftFactor leftLast)
        (CoherentNamed.mul rightFactor rightFirst) (CoherentNamed.mul rightFactor rightLast))

end Purelib.Integration.Path.Primitive

end

section

namespace Purelib.Integration.Path.Primitive.PrimitivePath

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Public access retains the complete previous all-input reconstruction value on the same original controller. -/
private theorem reconstructComparison_previous (start finish increment : CoherentNamed)
    (comparison : Equivalence.NamedEquivalent increment.name (primitiveDifference start finish).name) :
    reconstructComparison start finish increment comparison = (by
    let negative := CoherentNamed.neg start
    let zero := CoherentNamed.Coherence.exact 0
    have source := Congruence.coherentAdd_respects start start increment
      (primitiveDifference start finish) (Equivalence.NamedEquivalent.refl _) comparison
    have associate : Equivalence.NamedEquivalent (CoherentNamed.add start (primitiveDifference start finish)).name
        (CoherentNamed.add (CoherentNamed.add start negative) finish).name :=
      (Arithmetic.Add.coherentAdd_assoc start negative finish).symm
    have cancel := Congruence.coherentAdd_respects (CoherentNamed.add start negative) zero finish finish
      (Arithmetic.Neg.coherentAdd_neg_right start) (Equivalence.NamedEquivalent.refl _)
    exact source.trans (associate.trans (cancel.trans (Arithmetic.Add.coherentAdd_zero_left finish)))
) := rfl

end Purelib.Integration.Path.Primitive.PrimitivePath

end
