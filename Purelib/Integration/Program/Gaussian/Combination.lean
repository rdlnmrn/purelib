module

public import Purelib.Integration.Program.Comparison
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Equivalence.Zero
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Gaussian.Cast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring
import Purelib.Data.Int.Order
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Riemann.Periods.PeriodMatrix

/-!
# Signed finite combinations of retained source programs

The carrier is the original ordered list of refinement programs. Positive
multiplicity repeats the same supplied occurrences. Negative multiplicity
first scales every actual model integrand and observation by minus one,
then repeats that retained bank. These operations describe a signed source
combination, not a reversed geometric path.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricExact_equivalent_exact)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Periods
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum_map_perm)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
  (geometricZero_equivalent_exact coherentAdd_equivalent_geometricAdd)

namespace Bank

variable {Index : Type}

/-- Read one of the two supplied original signed source banks at its actual occurrence and side.

Side zero is the source-chart occurrence; side one is the supplied signed
opposite-target occurrence. Both bounded side choices read original caches.
-/
@[expose] def select (source opposite : Index → RefinementProgram) (entry : Index × Fin 2) : RefinementProgram :=
  if entry.2.val = 0 then source entry.1 else opposite entry.1

/-- Pair the two original signed sides at every displayed occurrence in its supplied original order. -/
@[expose] def pairs (indices : List Index) : List ((Index × Fin 2) × (Index × Fin 2)) :=
  indices.map (fun index => ((index, 0), (index, 1)))

/-- Read the actual ordered source/opposite-target word without constructing any source program. -/
@[expose] def word (indices : List Index) (source opposite : Index → RefinementProgram) : List RefinementProgram :=
  ((pairs indices).flatMap (fun pair => [pair.1, pair.2])).map (select source opposite)

/-- The same signed word retains exactly two original source occurrences per supplied position. -/
theorem word_length (indices : List Index) (source opposite : Index → RefinementProgram) :
    (word indices source opposite).length = 2 * indices.length := by
  induction indices with
  | nil => rfl
  | cons head tail retained =>
    change (word tail source opposite).length + 2 = 2 * (tail.length + 1)
    rewrite [retained, Nat.mul_add, Nat.mul_one]
    rfl

end Bank

/-- Sum the actual output names of a retained original ordered source-program bank. -/
@[expose] def outputSum : List RefinementProgram → CoherentNamed
  | [] => CoherentNamed.Coherence.exact 0
  | head :: tail => CoherentNamed.add head.output (outputSum tail)

/-- The original program-output fold is the same ordered sum of its retained original output names. -/
theorem outputSum_eq_sumList (programs : List RefinementProgram) :
    outputSum programs = Coherent.Additive.Sum.sumList (programs.map (fun program => program.output)) := by
  induction programs with
  | nil => rfl
  | cons head tail retained => exact congrArg (CoherentNamed.add head.output) retained

/-- Sum the same original program samples at one common finite stage.

The fold retains every original program occurrence and its genuine error
scale. It reads the original geometric views without resampling output names.
-/
@[expose] def geometricSum : List RefinementProgram → GeometricApproximation
  | [] => GeometricApproximation.exact 0
  | head :: tail => head.geometric.add (geometricSum tail)

/-- The geometric source-bank view reads the exact ordered sum of original model samples. -/
theorem geometricSum_sample (programs : List RefinementProgram) (stage : Nat) :
    (geometricSum programs).sample stage =
      programs.foldr (fun program total => (program.model stage).integralSample + total) 0 := by
  induction programs with
  | nil => rfl
  | cons program remaining induction =>
    change (program.model stage).integralSample + (geometricSum remaining).sample stage = _
    rewrite [induction]
    rfl

/-- A retained transformed bank reads the transformed original occurrences in their same order. -/
theorem geometricSum_map_sample (programs : List RefinementProgram)
    (transform : RefinementProgram → RefinementProgram) (stage : Nat) :
    (geometricSum (programs.map transform)).sample stage =
      programs.foldr (fun program total => ((transform program).model stage).integralSample + total) 0 := by
  induction programs with
  | nil => rfl
  | cons program remaining induction =>
    change ((transform program).model stage).integralSample + (geometricSum (remaining.map transform)).sample stage = _
    rewrite [induction]
    rfl

/-- Actual integrand scaling reads the same retained original sample list with its scalar factor.

Each transformed source model uses the original scaling operation. The
readback exposes only the scalar samples, so a supplied original sample-list
identity can be used without unfolding any program or chart construction.
-/
theorem geometricSum_scaled_sample (programs : List RefinementProgram) (factor : Canonical) (stage : Nat) :
    (geometricSum (programs.map (fun program => program.scale factor))).sample stage =
      (programs.map (fun program => (program.model stage).integralSample)).foldr
        (fun sample total => factor * sample + total) 0 := by
  induction programs with
  | nil => rfl
  | cons program remaining induction =>
    change ((program.scale factor).model stage).integralSample +
      (geometricSum (remaining.map (fun program => program.scale factor))).sample stage = _
    rewrite [scale_integralSample, induction]
    rfl

/-- Concatenation reads the two original geometric source samples in their retained order. -/
theorem geometricSum_append_sample (left right : List RefinementProgram) (stage : Nat) :
    (geometricSum (left ++ right)).sample stage =
      (geometricSum left).sample stage + (geometricSum right).sample stage := by
  induction left with
  | nil => exact (Data.Gaussian.Basic.zero_add _).symm
  | cons head tail retained =>
    change (head.model stage).integralSample + (geometricSum (tail ++ right)).sample stage = _
    rewrite [retained]
    exact (Data.Gaussian.Basic.add_assoc _ _ _).symm

/-- Scaling actual original source integrands scales their equal-index geometric sum. -/
theorem geometricSum_scale_sample (programs : List RefinementProgram) (factor : Canonical) (stage : Nat) :
    (geometricSum (programs.map (fun program => program.scale factor))).sample stage =
      factor * (geometricSum programs).sample stage := by
  induction programs with
  | nil => exact (Data.Gaussian.Basic.mul_zero _).symm
  | cons head tail retained =>
    change ((head.scale factor).model stage).integralSample +
      (geometricSum (tail.map (fun program => program.scale factor))).sample stage = _
    rewrite [scale_integralSample, retained]
    change factor * (head.model stage).integralSample + factor * (geometricSum tail).sample stage =
      factor * ((head.model stage).integralSample + (geometricSum tail).sample stage)
    apply Data.Gaussian.Basic.ext <;>
      simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
        Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im] <;> ring1

/-- The actual ordered source-output sum realizes its original equal-index model sum.

Both sides retain the supplied program bank. The finite comparison uses
each original program's geometric view and the same retained tail fold.
-/
def outputSum_equivalent_geometricSum : ∀ programs : List RefinementProgram,
    Equivalence.NamedEquivalent (outputSum programs).name (PeriodMatrix.geometricNamed (geometricSum programs)).name
  | [] => Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0 |>.symm
  | head :: tail => Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
      head.output (outputSum tail) head.geometric (geometricSum tail)
      (Comparison.output_equivalent_geometric head) (outputSum_equivalent_geometricSum tail)

set_option genInjectivity false in
/-- A structural observation fold retains both original sums and their actual comparison. -/
private structure GeometricFoldCache (programs : List RefinementProgram) where
  output : CoherentNamed
  geometric : GeometricApproximation
  comparison : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name
  output_eq : output = outputSum programs
  geometric_eq : geometric = geometricSum programs

/-- Construct each proper-tail observation fold once, retaining its output, geometric reading and identities. -/
private def geometricFoldCache : (programs : List RefinementProgram) → GeometricFoldCache programs
  | [] =>
      let output := CoherentNamed.Coherence.exact 0
      let geometric := GeometricApproximation.exact 0
      ⟨output, geometric, (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0).symm, rfl, rfl⟩
  | head :: tail =>
      let retained := geometricFoldCache tail
      let output := head.output
      let geometric := head.geometric
      let first := CoherentNamed.add output retained.output
      let last := geometric.add retained.geometric
      let comparison := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
        output retained.output geometric retained.geometric
        (Comparison.output_equivalent_geometric head) retained.comparison
      ⟨first, last, comparison,
        congrArg (CoherentNamed.add output) retained.output_eq,
        congrArg (fun remaining => geometric.add remaining) retained.geometric_eq⟩

/-- Compare supplied whole output/geometric folds without reconstructing either original whole fold.

The actual input names supply the outer reflexive observations used for
choosing and readback. Only proper-tail observation folds and their derived
addition comparison are constructed. Original program/model factories and
the supplied whole output/geometric folds are never rebuilt by this adopter.
-/
def outputSum_equivalent_geometricSum_ofOutputs (programs : List RefinementProgram)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (output_eq : output = outputSum programs) (geometric_eq : geometric = geometricSum programs) :
    Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name :=
  match programs with
  | [] =>
      let retained := geometricFoldCache []
      have first : output = retained.output := output_eq.trans retained.output_eq.symm
      have last : geometric = retained.geometric := geometric_eq.trans retained.geometric_eq.symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) first)
      let after := Eq.ndrec
        (motive := fun name => Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed geometric).name name)
        (Equivalence.NamedEquivalent.refl (PeriodMatrix.geometricNamed geometric).name)
        (congrArg (fun value => (PeriodMatrix.geometricNamed value).name) last)
      before.trans (retained.comparison.trans after.symm)
  | head :: tail =>
      let retained := geometricFoldCache tail
      let headOutput := head.output
      let headGeometric := head.geometric
      have first : output = CoherentNamed.add headOutput retained.output :=
        output_eq.trans (congrArg (CoherentNamed.add headOutput) retained.output_eq).symm
      have last : geometric = headGeometric.add retained.geometric :=
        geometric_eq.trans (congrArg (fun remaining => headGeometric.add remaining)
          retained.geometric_eq).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) first)
      let after := Eq.ndrec
        (motive := fun name => Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed geometric).name name)
        (Equivalence.NamedEquivalent.refl (PeriodMatrix.geometricNamed geometric).name)
        (congrArg (fun value => (PeriodMatrix.geometricNamed value).name) last)
      let middle := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
        headOutput retained.output headGeometric retained.geometric
        (Comparison.output_equivalent_geometric head) retained.comparison
      before.trans (middle.trans after.symm)

/-- Concatenation adds the actual retained source-bank output sums operationally. -/
def outputSum_append : ∀ left right : List RefinementProgram,
    Equivalence.NamedEquivalent (outputSum (left ++ right)).name
      (CoherentNamed.add (outputSum left) (outputSum right)).name
  | [], right => (Arithmetic.Add.coherentAdd_zero_left (outputSum right)).symm
  | head :: tail, right =>
    (Congruence.coherentAdd_respects head.output head.output _ _ (Equivalence.NamedEquivalent.refl _)
      (outputSum_append tail right)).trans (Arithmetic.Add.coherentAdd_assoc _ _ _).symm

/-- The geometric view reads the Gaussian sum of the same retained original stage samples. -/
theorem geometricSum_sample_eq_gaussianSum (programs : List RefinementProgram) (stage : Nat) :
    (geometricSum programs).sample stage = Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
      (programs.map (fun program => (program.model stage).integralSample)) := by
  induction programs with
  | nil => rfl
  | cons head tail retained => exact congrArg ((head.model stage).integralSample + ·) retained

/-- Equal finite sums of the supplied original model samples identify their actual source-bank outputs.

The two ordered banks retain their original program owners, multiplicities
and separate error scales. Every stage comparison concerns the actual
finite model integrals; it supplies no winding or branch-period premise.
Neither bank is reconstructed to produce this operational comparison.
-/
def outputSum_equivalent_of_samples_eq (left right : List RefinementProgram)
    (samples : ∀ stage, Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
      (left.map (fun program => (program.model stage).integralSample)) =
        Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
          (right.map (fun program => (program.model stage).integralSample))) :
    Equivalence.NamedEquivalent (outputSum left).name (outputSum right).name := by
  have names : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed (geometricSum left)).name
      (PeriodMatrix.geometricNamed (geometricSum right)).name := by
    apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change (geometricSum left).sample stage = (geometricSum right).sample stage
    rewrite [geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum]
    exact samples stage
  exact (outputSum_equivalent_geometricSum left).trans
    (names.trans (outputSum_equivalent_geometricSum right).symm)

set_option genInjectivity false in
/-- Three cached original ordered folds with their comparison and exact fold identities. -/
private structure AdditiveFolds {Item : Type} (source left right : Item → RefinementProgram)
    (word : List Item) where
  sourceFold : CoherentNamed
  leftFold : CoherentNamed
  rightFold : CoherentNamed
  comparison : Equivalence.NamedEquivalent sourceFold.name (CoherentNamed.add leftFold rightFold).name
  source_eq : sourceFold = outputSum (word.map source)
  left_eq : leftFold = outputSum (word.map left)
  right_eq : rightFold = outputSum (word.map right)

/-- Construct all three ordered folds once while composing their per-occurrence comparisons.

The structural tail returns its actual fold caches together. Each new head
adopts those same three caches; fold identities occur only in erased proofs.
-/
private def additiveFolds {Item : Type} (source left right : Item → RefinementProgram) :
    (word : List Item) →
    (∀ item ∈ word, Equivalence.NamedEquivalent (source item).output.name
      (CoherentNamed.add (left item).output (right item).output).name) →
    AdditiveFolds source left right word
  | [], _ => ⟨CoherentNamed.Coherence.exact 0, CoherentNamed.Coherence.exact 0,
      CoherentNamed.Coherence.exact 0,
      (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0)).symm,
      rfl, rfl, rfl⟩
  | item :: word, compared => by
    let retained := additiveFolds source left right word
      (fun entry member => compared entry (List.Mem.tail item member))
    let sourceHead := (source item).output
    let leftHead := (left item).output
    let rightHead := (right item).output
    let sourceTail := retained.sourceFold
    let leftTail := retained.leftFold
    let rightTail := retained.rightFold
    have heads := Congruence.coherentAdd_respects
      sourceHead (CoherentNamed.add leftHead rightHead)
      sourceTail (CoherentNamed.add leftTail rightTail)
      (compared item (List.Mem.head word)) retained.comparison
    refine ⟨CoherentNamed.add sourceHead sourceTail, CoherentNamed.add leftHead leftTail,
      CoherentNamed.add rightHead rightTail,
      heads.trans (Coherent.Additive.coherentAdd_interchange leftHead rightHead leftTail rightTail),
      ?_, ?_, ?_⟩
    · exact congrArg (CoherentNamed.add sourceHead) retained.source_eq
    · exact congrArg (CoherentNamed.add leftHead) retained.left_eq
    · exact congrArg (CoherentNamed.add rightHead) retained.right_eq

/-- Add per-occurrence operational source comparisons in the same original finite order.

Each supplied source program is compared with the sum of the two programs
at that very occurrence. One structural construction retains all three
ordered fold caches, every repeat and the finite additive interchange.
No source model, endpoint or chart factory is used by this comparison.
-/
def outputSum_add {Item : Type} (source left right : Item → RefinementProgram)
    (word : List Item)
    (compared : ∀ item ∈ word, Equivalence.NamedEquivalent (source item).output.name
      (CoherentNamed.add (left item).output (right item).output).name) :
    Equivalence.NamedEquivalent (outputSum (word.map source)).name
      (CoherentNamed.add (outputSum (word.map left)) (outputSum (word.map right))).name := by
  obtain ⟨sourceFold, leftFold, rightFold, comparison, source_eq, left_eq, right_eq⟩ :=
    additiveFolds source left right word compared
  rewrite [source_eq, left_eq, right_eq] at comparison
  exact comparison

/-- A permutation of the original program occurrences preserves their operational source sum.

The comparison retains both supplied lists. Its original geometric sample
views have exactly the same finite scalar sum at every stage; no program,
chart or endpoint is reconstructed from the permutation proof.
-/
def outputSum_reordering {left right : List RefinementProgram} (order : List.Perm left right) :
    Equivalence.NamedEquivalent (outputSum left).name (outputSum right).name := by
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed (geometricSum left)).name
      (PeriodMatrix.geometricNamed (geometricSum right)).name := by
    apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change (geometricSum left).sample stage = (geometricSum right).sample stage
    rewrite [geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum]
    exact Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum_map_perm _ order
  exact (outputSum_equivalent_geometricSum left).trans
    (samples.trans (outputSum_equivalent_geometricSum right).symm)

/-- A genuine occurrence permutation compares the four supplied original output and geometric folds.

The actual original program lists remain indices. Their sample sums agree
by the supplied finite permutation; both output-to-geometric bridges
adopt the same supplied whole folds and retain only newly needed proper
tails. No original whole output or geometric fold is reconstructed.
-/
def outputSum_reordering_ofOutputs {left right : List RefinementProgram} (order : List.Perm left right)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum left) (targetOutput_eq : targetOutput = outputSum right)
    (sourceGeometric_eq : sourceGeometric = geometricSum left)
    (targetGeometric_eq : targetGeometric = geometricSum right) :
    Equivalence.NamedEquivalent sourceOutput.name targetOutput.name := by
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed sourceGeometric).name
      (PeriodMatrix.geometricNamed targetGeometric).name := by
    apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change sourceGeometric.sample stage = targetGeometric.sample stage
    rewrite [sourceGeometric_eq, targetGeometric_eq, geometricSum_sample_eq_gaussianSum,
      geometricSum_sample_eq_gaussianSum]
    exact Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum_map_perm _ order
  let source := outputSum_equivalent_geometricSum_ofOutputs left sourceOutput sourceGeometric
    sourceOutput_eq sourceGeometric_eq
  let target := outputSum_equivalent_geometricSum_ofOutputs right targetOutput targetGeometric
    targetOutput_eq targetGeometric_eq
  exact source.trans (samples.trans target.symm)

/-- Scaling each original source occurrence scales the four supplied output and geometric folds operationally.

The actual scaled list retains its literal ordered map provenance. Its
same-stage sample identity follows from the original integrand scaling
law. Both output-to-geometric comparisons adopt the supplied whole folds;
no program, preparation or original whole fold is constructed again.
-/
def outputSum_scale_ofOutputs (programs scaledPrograms : List RefinementProgram) (factor : Canonical)
    (scaled_eq : scaledPrograms = programs.map (fun program => program.scale factor))
    (sourceOutput scaledOutput : CoherentNamed) (sourceGeometric scaledGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum programs)
    (scaledOutput_eq : scaledOutput = outputSum scaledPrograms)
    (sourceGeometric_eq : sourceGeometric = geometricSum programs)
    (scaledGeometric_eq : scaledGeometric = geometricSum scaledPrograms) :
    Equivalence.NamedEquivalent scaledOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) sourceOutput).name := by
  let exact := GeometricApproximation.exact factor
  let product := exact.mul sourceGeometric
  let source := outputSum_equivalent_geometricSum_ofOutputs programs sourceOutput sourceGeometric
    sourceOutput_eq sourceGeometric_eq
  let scaled := outputSum_equivalent_geometricSum_ofOutputs scaledPrograms scaledOutput scaledGeometric
    scaledOutput_eq scaledGeometric_eq
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) sourceOutput exact sourceGeometric
    (geometricExact_equivalent_exact factor).symm source
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed scaledGeometric).name
      (PeriodMatrix.geometricNamed product).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change scaledGeometric.sample stage = factor * sourceGeometric.sample stage
    rewrite [scaledGeometric_eq, scaled_eq, sourceGeometric_eq]
    exact geometricSum_scale_sample programs factor stage
  exact scaled.trans (samples.trans multiplication.symm)

/-- Regroup original paired occurrences and compose each genuine local source correction.

Each pair retains two original positions and its actual local output
comparison. The target is the ordered sum of those supplied correction
names, which may themselves retain original chart-dependent source programs.
-/
def outputSum_pairs {Item : Type} (program : Item → RefinementProgram)
    (correction : Item × Item → CoherentNamed) : (pairs : List (Item × Item)) →
    (∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name (correction pair).name) →
    Equivalence.NamedEquivalent
      (outputSum ((pairs.flatMap (fun pair => [pair.1, pair.2])).map program)).name
      (Coherent.Additive.Sum.sumList (pairs.map correction)).name
  | [], _ => Equivalence.NamedEquivalent.refl _
  | head :: tail, comparisons =>
      (Arithmetic.Add.coherentAdd_assoc (program head.1).output (program head.2).output _).symm.trans
        (Congruence.coherentAdd_respects _ _ _ _ (comparisons head (List.Mem.head tail))
          (outputSum_pairs program correction tail (fun pair member => comparisons pair (List.Mem.tail head member))))

/-- Genuine local cancellation removes every retained pair in its original pair order.

Each supplied comparison concerns the two actual original source outputs.
Structural recursion retains the remaining occurrences and composes their
same local cancellations; no source is identified from its endpoints alone.
-/
def outputSum_pairs_zero {Item : Type} (program : Item → RefinementProgram) :
    (pairs : List (Item × Item)) →
    (∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name) →
    Equivalence.NamedEquivalent
      (outputSum ((pairs.flatMap (fun pair => [pair.1, pair.2])).map program)).name
      (CoherentNamed.Coherence.exact 0).name
  | [], _ => Equivalence.NamedEquivalent.refl _
  | head :: tail, comparisons =>
      ((Arithmetic.Add.coherentAdd_assoc (program head.1).output (program head.2).output _).symm.trans
        (Congruence.coherentAdd_respects _ _ _ _ (comparisons head (List.Mem.head tail))
          (outputSum_pairs_zero program tail (fun pair member => comparisons pair (List.Mem.tail head member))))).trans
            (Arithmetic.Add.coherentAdd_zero_right (CoherentNamed.Coherence.exact 0))

/-- Sew the original source inventory to its outer occurrences and derived internal correction names.

The constructive incidence permutation accounts for the actual ordered
positions and multiplicities. Only the supplied local comparisons enter
the finite assembly; there is no global integral or Euler premise.
-/
def outputSum_sewn {Item : Type} (program : Item → RefinementProgram)
    (inventory outer : List Item) (pairs : List (Item × Item))
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (correction : Item × Item → CoherentNamed)
    (comparisons : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name (correction pair).name) :
    Equivalence.NamedEquivalent (outputSum (inventory.map program)).name
      (CoherentNamed.add (outputSum (outer.map program))
        (Coherent.Additive.Sum.sumList (pairs.map correction))).name := by
  have order := Permutation.map program incidence
  rewrite [Map.map_append] at order
  exact (outputSum_reordering order).trans
    ((outputSum_append _ _).trans
      (Congruence.coherentAdd_respects _ _ _ _ (Equivalence.NamedEquivalent.refl _)
        (outputSum_pairs program correction pairs comparisons)))

/-- Cancel genuine internal source pairs and retain the same original outer-program sum.

The original incidence permutation accounts for all positions and repeated
occurrences. Local output comparisons prove cancellation after the finite
regrouping, leaving the actual supplied outer programs.
-/
def outputSum_sewn_zero {Item : Type} (program : Item → RefinementProgram)
    (inventory outer : List Item) (pairs : List (Item × Item))
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (comparisons : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name) :
    Equivalence.NamedEquivalent (outputSum (inventory.map program)).name (outputSum (outer.map program)).name := by
  have order := Permutation.map program incidence
  rewrite [Map.map_append] at order
  exact (outputSum_reordering order).trans
    (((outputSum_append _ _).trans
      (Congruence.coherentAdd_respects _ _ _ _ (Equivalence.NamedEquivalent.refl _)
        (outputSum_pairs_zero program pairs comparisons))).trans (Arithmetic.Add.coherentAdd_zero_right _))

/-- Repeat the same original source bank in order, without rebuilding its programs or models. -/
@[expose] def copies (count : Nat) (programs : List RefinementProgram) : List RefinementProgram :=
  match count with
  | 0 => []
  | count + 1 => programs ++ copies count programs

/-- Repetition retains the exact number of original ordered program occurrences. -/
theorem copies_length (programs : List RefinementProgram) : ∀ count,
    (copies count programs).length = count * programs.length
  | 0 => (Nat.zero_mul programs.length).symm
  | count + 1 => by
    rw [copies, List.length_append, copies_length programs count, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- Repetition reads the natural scalar multiple of the same original finite-stage sample. -/
theorem geometricSum_copies_sample (programs : List RefinementProgram) (stage : Nat) : ∀ count,
    (geometricSum (copies count programs)).sample stage =
      (⟨(count : Fraction.Rational), 0⟩ : Canonical) * (geometricSum programs).sample stage
  | 0 => by
    change (0 : Canonical) = (⟨(0 : Fraction.Rational), 0⟩ : Canonical) * _
    exact (Data.Gaussian.Basic.zero_mul _).symm
  | count + 1 => by
    rewrite [copies, geometricSum_append_sample, geometricSum_copies_sample programs stage count]
    apply Data.Gaussian.Basic.ext <;>
      simp only [Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im,
        Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im, Nat.cast_succ] <;> ring1

/-- The actual output of a repeated original source bank is its natural operational multiple. -/
def outputSum_copies (programs : List RefinementProgram) : ∀ count,
    Equivalence.NamedEquivalent (outputSum (copies count programs)).name (natMultiple count (outputSum programs)).name
  | 0 => Equivalence.NamedEquivalent.refl _
  | count + 1 => (outputSum_append programs (copies count programs)).trans
    (Congruence.coherentAdd_respects _ _ _ _ (Equivalence.NamedEquivalent.refl _) (outputSum_copies programs count))

/-- Negating every actual original source integrand negates its actual ordered output sum. -/
def outputSum_negative : ∀ programs : List RefinementProgram,
    Equivalence.NamedEquivalent (outputSum (programs.map (fun program => program.scale (-1)))).name
      (CoherentNamed.neg (outputSum programs)).name
  | [] => Coherent.Additive.zero_equivalent_neg_zero
  | head :: tail =>
    (Congruence.coherentAdd_respects _ _ _ _ (Comparison.negativeProgram_output_equivalent head).symm
      (outputSum_negative tail)).trans (Coherent.Additive.coherentNeg_add _ _)

/-- Retain a signed number of occurrences of the original source bank.

For a negative coefficient the actual minus-one-scaled bank is materialized
once, outside the repetition. Each scaled model retains the original cell
endpoints and corresponding scaled observations and allowances. -/
@[expose] def signedCopies (count : Int) (programs : List RefinementProgram) : List RefinementProgram :=
  match count with
  | .ofNat count => copies count programs
  | .negSucc count =>
    let negative := programs.map (fun program => program.scale (-1))
    copies (count + 1) negative

/-- The signed source combination retains every original occurrence with its multiplicity's absolute count. -/
theorem signedCopies_length (programs : List RefinementProgram) (count : Int) :
    (signedCopies count programs).length = count.natAbs * programs.length := by
  cases count with
  | ofNat count => exact copies_length programs count
  | negSucc count =>
    change (copies (count + 1) (programs.map (fun program => program.scale (-1)))).length =
      (count + 1) * programs.length
    rw [copies_length, Purelib.Data.List.Map.length_map]

/-- A signed bank reads its actual integer scalar times the same retained finite-stage source sample.

The negative branch consumes the original once-scaled bank and its genuine
model integrals. The equality applies at every common finite stage.
-/
theorem geometricSum_signedCopies_sample (programs : List RefinementProgram) (count : Int) (stage : Nat) :
    (geometricSum (signedCopies count programs)).sample stage =
      Data.Gaussian.Cast.integralGaussian count * (geometricSum programs).sample stage := by
  cases count with
  | ofNat count =>
    change (geometricSum (copies count programs)).sample stage = _
    rewrite [geometricSum_copies_sample]
    rfl
  | negSucc count =>
    change (geometricSum (copies (count + 1)
      (programs.map (fun program => program.scale (-1))))).sample stage = _
    rewrite [geometricSum_copies_sample, geometricSum_scale_sample]
    apply Data.Gaussian.Basic.ext <;>
      simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
        Data.Gaussian.Basic.neg_re, Data.Gaussian.Basic.neg_im,
        Data.Gaussian.Basic.one_re, Data.Gaussian.Basic.one_im,
        Data.Gaussian.Cast.integralGaussian, Algebra.Ring.IntCast.cast_negSucc] <;> ring1

/-- Read a signed source combination as the computed integer multiple of its original output sum.

The multiple is proved from actual coefficient integration and finite
operational addition. It is not a value field or an exponential-unit rule. -/
def outputSum_signedCopies (programs : List RefinementProgram) (count : Int) :
    Equivalence.NamedEquivalent (outputSum (signedCopies count programs)).name
      (intMultiple count (outputSum programs)).name := by
  cases count with
  | ofNat count => exact outputSum_copies programs count
  | negSucc count =>
    exact (outputSum_copies _ (count + 1)).trans
      ((natMultiple_respects _ _ (outputSum_negative programs) (count + 1)).trans (natMultiple_neg _ (count + 1)))

/-- A uniformly positive imaginary source-bank sample makes signed operational multiplicity injective.

Both signed banks retain their original occurrence constructors and model
samples. A single finite operational comparison at a common later stage
would contradict the squared gap between different integer coefficients.
-/
theorem signedCopies_injective (programs : List RefinementProgram) (margin : Fraction.Rational)
    (positive : 0 < margin)
    (lower : ∀ stage, margin ≤ ((geometricSum programs).sample stage).im)
    (first second : Int)
    (equivalent : Equivalence.NamedEquivalent (outputSum (signedCopies first programs)).name
      (outputSum (signedCopies second programs)).name) : first = second := by
  have apart : ∀ (small large : Int), small < large →
      Equivalence.NamedEquivalent (outputSum (signedCopies large programs)).name
        (outputSum (signedCopies small programs)).name → False := by
    intro small large less names
    let left := geometricSum (signedCopies large programs)
    let right := geometricSum (signedCopies small programs)
    have geometricNames : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed left).name
        (PeriodMatrix.geometricNamed right).name :=
      (outputSum_equivalent_geometricSum _).symm.trans (names.trans (outputSum_equivalent_geometricSum _))
    have operational : Equivalence.Equivalent left.toApproximation right.toApproximation :=
      (Equivalence.Equivalent.toNamed_sampling left.toApproximation).symm.trans
        (Equivalence.Equivalent.trans geometricNames
          (Equivalence.Equivalent.toNamed_sampling right.toApproximation))
    let gap := ((large : Fraction.Rational) - (small : Fraction.Rational)) * margin
    have differencePositive := Arithmetic.sub_pos_direct
      (Fraction.Cast.Order.intCast_lt_direct less)
    have gapPositive : 0 < gap := Arithmetic.mul_pos_direct differencePositive positive
    let comparison := operational.compare 0 0 (gap ^ 2)
      (Arithmetic.pow_pos_direct gapPositive 2)
    let stage := Nat.max comparison.leftIndex comparison.rightIndex
    have leftOrder : comparison.leftIndex ≤ stage :=
      Data.Nat.Order.le_max_left _ _
    have rightOrder : comparison.rightIndex ≤ stage :=
      Data.Nat.Order.le_max_right _ _
    have displacement : gap ≤ (left.sample stage).im - (right.sample stage).im := by
      dsimp only [left, right]
      rewrite [geometricSum_signedCopies_sample, geometricSum_signedCopies_sample]
      simp only [Data.Gaussian.Cast.integralGaussian, Data.Gaussian.Basic.mul_im,
        Fraction.Field.zero_mul_direct, _root_.add_zero]
      calc
        gap ≤ ((large : Fraction.Rational) - (small : Fraction.Rational)) *
            ((geometricSum programs).sample stage).im :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct (lower stage) differencePositive.le
        _ = _ := by ring1
    have distance := Data.Gaussian.Norm.Bounds.sq_le_normSq_sub_of_imaginary_forward
      gapPositive.le displacement
    have close := comparison.close leftOrder rightOrder
    change Data.Gaussian.Norm.Basic.normSq (left.sample stage - right.sample stage) < gap ^ 2 at close
    exact (not_lt_of_ge distance) close
  by_cases forward : first ≤ second
  · by_cases backward : second ≤ first
    · exact Data.Int.Order.le_antisymm forward backward
    · have strict : first < second := Data.Int.Order.lt_of_not_le backward
      exact False.elim (apart first second strict equivalent.symm)
  · have strict : second < first := Data.Int.Order.lt_of_not_le forward
    exact False.elim (apart second first strict equivalent)

/-- A signed source-bank output vanishes operationally exactly when its retained integer is zero.

The only supplied estimate is a genuine positive uniform bound on the
original bank's finite samples; the zero branch is the original empty bank.
-/
theorem signedCopies_isZero_iff (programs : List RefinementProgram) (margin : Fraction.Rational)
    (positive : 0 < margin)
    (lower : ∀ stage, margin ≤ ((geometricSum programs).sample stage).im) (count : Int) :
    Equivalence.Zero.IsZero (outputSum (signedCopies count programs)) ↔ count = 0 := by
  constructor
  · intro ⟨zero⟩
    exact signedCopies_injective programs margin positive lower count 0 zero
  · intro zero
    cases zero
    exact ⟨Equivalence.NamedEquivalent.refl _⟩

set_option genInjectivity false in
/-- Retain both actual original ordered output folds and their comparison, with exact original-fold identities.

The structure contains existing coherent names and an existing operational
comparison. It is a cache view of the two original program lists, rather
than a new observer or a replacement source bank.
-/
structure OutputSumComparison (source target : List RefinementProgram) where
  /-- The retained actual source output fold. -/
  first : CoherentNamed
  /-- The retained actual target output fold. -/
  last : CoherentNamed
  /-- The retained operational comparison between both output folds. -/
  equivalent : Equivalence.NamedEquivalent first.name last.name
  /-- The retained source fold reads the same original source-program list in its original order. -/
  source_eq : first = outputSum source
  /-- The retained target fold reads the same original target-program list in its original order. -/
  target_eq : last = outputSum target

namespace OutputSumComparison

/-- Adopt both supplied output folds and their actual operational comparison.

Neither original bank is folded again.
-/
@[expose] def ofOutputs {source target : List RefinementProgram} (first last : CoherentNamed)
    (first_eq : first = outputSum source) (last_eq : last = outputSum target)
    (comparison : Equivalence.NamedEquivalent first.name last.name) : OutputSumComparison source target :=
  ⟨first, last, comparison, first_eq, last_eq⟩

/-- Compare two empty original banks while retaining one shared original exact-zero fold. -/
@[expose] def empty : OutputSumComparison [] [] :=
  let zero := CoherentNamed.Coherence.exact 0
  ⟨zero, zero, Equivalence.NamedEquivalent.refl zero.name, rfl, rfl⟩

/-- Extend both original ordered banks, adopting the same already computed tail folds and actual head comparison. -/
@[expose] def cons (source target : RefinementProgram) (sourceTail targetTail : List RefinementProgram)
    (tails : OutputSumComparison sourceTail targetTail)
    (head : Equivalence.NamedEquivalent source.output.name target.output.name) :
    OutputSumComparison (source :: sourceTail) (target :: targetTail) :=
  let first := CoherentNamed.add source.output tails.first
  let last := CoherentNamed.add target.output tails.last
  let comparison := Congruence.coherentAdd_respects source.output target.output tails.first tails.last
    head tails.equivalent
  ⟨first, last, comparison,
    congrArg (CoherentNamed.add source.output) tails.source_eq,
    congrArg (CoherentNamed.add target.output) tails.target_eq⟩

/-- Read the retained comparison at both original output folds without constructing either fold again. -/
def comparison {source target : List RefinementProgram} (retained : OutputSumComparison source target) :
    Equivalence.NamedEquivalent (outputSum source).name (outputSum target).name := by
  rcases retained with ⟨first, last, value, first_eq, last_eq⟩
  cases first_eq
  cases last_eq
  exact value

/-- Read the same completed comparison on its two supplied original output observations.

The exact field readbacks identify the displayed input caches with the
outputs already retained by this comparison. Equality transports only its
indices; the stored relation and all paid comparison behavior are reused.
Neither original bank, output fold nor comparison is constructed again.
-/
def onOutputs {source target : List RefinementProgram} (retained : OutputSumComparison source target)
    (first last : CoherentNamed) (firstOriginal : retained.first = first) (lastOriginal : retained.last = last) :
    Equivalence.NamedEquivalent first.name last.name := by
  let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent name retained.last.name)
    retained.equivalent (congrArg (fun value : CoherentNamed => value.name) firstOriginal)
  exact Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent first.name name) before
    (congrArg (fun value : CoherentNamed => value.name) lastOriginal)

/-- Adopting the displayed outputs preserves the complete original stored comparison through its exact indices. -/
theorem onOutputs_original {source target : List RefinementProgram} (retained : OutputSumComparison source target)
    (first last : CoherentNamed) (firstOriginal : retained.first = first) (lastOriginal : retained.last = last) :
    HEq (retained.onOutputs first last firstOriginal lastOriginal) retained.equivalent := by
  cases firstOriginal
  cases lastOriginal
  rfl

/-- Retain both original prefix and adjoined folds while sharing one supplied original right tail. -/
private def adjoin (right : List RefinementProgram) (tail : CoherentNamed) (tail_eq : tail = outputSum right) :
    (left : List RefinementProgram) →
      Σ first : CoherentNamed, Σ joined : CoherentNamed,
        { _comparison : Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name //
          first = outputSum left ∧ joined = outputSum (left ++ right) }
  | [] =>
    let zero := CoherentNamed.Coherence.exact 0
    ⟨zero, tail, ⟨(Arithmetic.Add.coherentAdd_zero_left tail).symm, rfl, tail_eq⟩⟩
  | head :: remaining =>
    let retained := adjoin right tail tail_eq remaining
    let output := head.output
    let first := CoherentNamed.add output retained.1
    let joined := CoherentNamed.add output retained.2.1
    let equivalent := (Congruence.coherentAdd_respects output output retained.2.1
      (CoherentNamed.add retained.1 tail) (Equivalence.NamedEquivalent.refl output.name) retained.2.2.val).trans
        (Arithmetic.Add.coherentAdd_assoc output retained.1 tail).symm
    ⟨first, joined, ⟨equivalent, congrArg (CoherentNamed.add output) retained.2.2.property.1,
      congrArg (CoherentNamed.add output) retained.2.2.property.2⟩⟩

/-- Adopt the supplied original whole prefix fold and construct only its proper-prefix and new adjoined folds. -/
private def adjoinWith (left right : List RefinementProgram) (first tail : CoherentNamed)
    (first_eq : first = outputSum left) (tail_eq : tail = outputSum right) :
    Σ joined : CoherentNamed,
      { _comparison : Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name //
        joined = outputSum (left ++ right) } :=
  match left with
  | [] => ⟨tail, ⟨by rewrite [first_eq]; exact (Arithmetic.Add.coherentAdd_zero_left tail).symm, tail_eq⟩⟩
  | head :: remaining =>
    let retained := adjoin right tail tail_eq remaining
    let output := head.output
    let joined := CoherentNamed.add output retained.2.1
    let equivalent := (Congruence.coherentAdd_respects output output retained.2.1
      (CoherentNamed.add retained.1 tail) (Equivalence.NamedEquivalent.refl output.name) retained.2.2.val).trans
        (Arithmetic.Add.coherentAdd_assoc output retained.1 tail).symm
    have original : first = CoherentNamed.add output retained.1 :=
      first_eq.trans (congrArg (CoherentNamed.add output) retained.2.2.property.1).symm
    ⟨joined, ⟨by rewrite [original]; exact equivalent,
      congrArg (CoherentNamed.add output) retained.2.2.property.2⟩⟩

/-- Concatenate two actual retained bank comparisons while sharing their original right folds.

The supplied comparisons, their four whole-fold caches and all program
occurrences remain inputs. Only the new concatenated folds and previously
unavailable proper-prefix suffix folds are constructed; each suffix is
retained once by the structural recursion. No whole original fold or head
comparison is recomputed. New folds read each visited retained program's
output presentation again; no source stage or program factory runs.
-/
def append {source target sourceTail targetTail : List RefinementProgram}
    (first : OutputSumComparison source target) (last : OutputSumComparison sourceTail targetTail) :
    OutputSumComparison (source ++ sourceTail) (target ++ targetTail) :=
  let sourceJoined := adjoinWith source sourceTail first.first last.first first.source_eq last.source_eq
  let targetJoined := adjoinWith target targetTail first.last last.last first.target_eq last.target_eq
  let equivalent := sourceJoined.2.val.trans
    ((Congruence.coherentAdd_respects first.first first.last last.first last.last
      first.equivalent last.equivalent).trans targetJoined.2.val.symm)
  ⟨sourceJoined.1, targetJoined.1, equivalent, sourceJoined.2.property, targetJoined.2.property⟩

/-- Flatten retained row comparisons in the displayed occurrence order.

The original materialized vectors supply each row and its actual output
folds. Structural recursion adopts that same row comparison and retains
one recursive tail. Repeated row indices remain repeated occurrences;
no program, model or row-comparison factory is invoked.
-/
@[expose] def flatMap {count : Nat} (source target : VectorData (List RefinementProgram) count)
    (rows : DependentVector (fun index : Fin count => OutputSumComparison (source index) (target index))) :
    (indices : List (Fin count)) →
      OutputSumComparison (indices.flatMap (fun index => source index))
        (indices.flatMap (fun index => target index))
  | [] => empty
  | index :: remaining =>
    let head := rows.get index
    let tails := flatMap source target rows remaining
    head.append tails

/-- The empty occurrence list retains the original shared exact-zero comparison. -/
theorem flatMap_nil {count : Nat} (source target : VectorData (List RefinementProgram) count)
    (rows : DependentVector (fun index : Fin count => OutputSumComparison (source index) (target index))) :
    flatMap source target rows [] = empty := rfl

/-- A displayed head adopts its original row and appends the one retained recursive tail. -/
theorem flatMap_cons {count : Nat} (source target : VectorData (List RefinementProgram) count)
    (rows : DependentVector (fun index : Fin count => OutputSumComparison (source index) (target index)))
    (index : Fin count) (remaining : List (Fin count)) :
    flatMap source target rows (index :: remaining) =
      (rows.get index).append (flatMap source target rows remaining) := rfl

end OutputSumComparison

/-- Adjoin original banks while retaining the supplied whole-prefix and whole-tail observations.

Only the new joined fold and original proper-prefix observations are built.
The actual sum of the supplied whole caches participates in the terminal
reflexive comparison, so choosing and readback retain those same objects.
-/
def outputSum_append_ofOutputs (left right : List RefinementProgram) (first tail : CoherentNamed)
    (first_eq : first = outputSum left) (tail_eq : tail = outputSum right) :
    Σ joined : CoherentNamed,
      { _comparison : Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name //
        joined = outputSum (left ++ right) } :=
  let retained := OutputSumComparison.adjoinWith left right first tail first_eq tail_eq
  let target := CoherentNamed.add first tail
  ⟨retained.1, ⟨retained.2.val.trans (Equivalence.NamedEquivalent.refl target.name), retained.2.property⟩⟩

/-- A retained zero comparison for the actual original ordered paired-source fold. -/
private abbrev PairedZeroFold {Item : Type} (program : Item → RefinementProgram)
    (pairs : List (Item × Item)) :=
  Σ output : CoherentNamed,
    { _comparison : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name //
      output = outputSum ((pairs.flatMap (fun pair => [pair.1, pair.2])).map program) }

/-- Construct each paired-source tail once while retaining its actual operational cancellation. -/
private def pairedZeroFold {Item : Type} (program : Item → RefinementProgram) :
    (pairs : List (Item × Item)) →
    (∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name) → PairedZeroFold program pairs
  | [], _ =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, ⟨Equivalence.NamedEquivalent.refl zero.name, rfl⟩⟩
  | pair :: remaining, comparisons =>
      let retained := pairedZeroFold program remaining
        (fun entry member => comparisons entry (List.Mem.tail pair member))
      let first := (program pair.1).output
      let second := (program pair.2).output
      let zero := CoherentNamed.Coherence.exact 0
      let output := CoherentNamed.add first (CoherentNamed.add second retained.1)
      let comparison := ((Arithmetic.Add.coherentAdd_assoc first second retained.1).symm.trans
        (Congruence.coherentAdd_respects (CoherentNamed.add first second) zero retained.1 zero
          (comparisons pair (List.Mem.head remaining)) retained.2.val)).trans
            (Arithmetic.Add.coherentAdd_zero_right zero)
      ⟨output, ⟨comparison,
        congrArg (fun tail => CoherentNamed.add first (CoherentNamed.add second tail)) retained.2.property⟩⟩

/-- Sew actual original source occurrences while adopting both supplied whole output observations.

The finite incidence permutation and genuine local pair comparisons derive
cancellation. The outer source cache and inventory cache remain the same
objects used for choosing and readback; no whole output fold is recomputed.
Only geometric observations, new joined folds and proper-prefix folds are built.
-/
def outputSum_sewn_zero_ofOutputs {Item : Type} (program : Item → RefinementProgram)
    (inventory outer : List Item) (pairs : List (Item × Item))
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (comparisons : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (program pair.1).output (program pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name)
    (sourceOutput outerOutput : CoherentNamed)
    (source_eq : sourceOutput = outputSum (inventory.map program))
    (outer_eq : outerOutput = outputSum (outer.map program)) :
    Equivalence.NamedEquivalent sourceOutput.name outerOutput.name := by
  let paired := pairedZeroFold program pairs comparisons
  let joined := outputSum_append_ofOutputs (outer.map program)
    ((pairs.flatMap (fun pair => [pair.1, pair.2])).map program)
    outerOutput paired.1 outer_eq paired.2.property
  have order := Permutation.map program incidence
  rewrite [Map.map_append] at order
  let before := geometricSum (inventory.map program)
  let after := geometricSum ((outer.map program) ++ ((pairs.flatMap (fun pair => [pair.1, pair.2])).map program))
  let reordered := outputSum_reordering_ofOutputs order sourceOutput joined.1 before after
    source_eq joined.2.property rfl rfl
  exact reordered.trans (joined.2.val.trans
    ((Congruence.coherentAdd_respects outerOutput outerOutput paired.1 (CoherentNamed.Coherence.exact 0)
      (Equivalence.NamedEquivalent.refl outerOutput.name) paired.2.val).trans
        (Arithmetic.Add.coherentAdd_zero_right outerOutput)))

set_option genInjectivity false in
/-- Three actual source folds with their original ordered-program identities and derived additive comparison. -/
structure OutputSumAddition {Item : Type} (source left right : Item → RefinementProgram) (word : List Item) where
  /-- The retained actual source output fold. -/
  first : CoherentNamed
  /-- The retained actual left output fold. -/
  second : CoherentNamed
  /-- The retained actual right output fold. -/
  third : CoherentNamed
  /-- The retained operational comparison between the source fold and the sum of the left and right folds. -/
  equivalent : Equivalence.NamedEquivalent first.name (CoherentNamed.add second third).name
  /-- The retained source fold reads the same original source-program list. -/
  first_eq : first = outputSum (word.map source)
  /-- The retained left fold reads the same original left-program list. -/
  second_eq : second = outputSum (word.map left)
  /-- The retained right fold reads the same original right-program list. -/
  third_eq : third = outputSum (word.map right)

namespace OutputSumAddition

/-- Adopt three supplied original aggregate outputs in an already derived ordered additive comparison.

The original retained comparison is transported onto the same supplied
source, left and right observations. Their exact ordered-fold identities
are erased provenance; the executable construction uses all three supplied
observations and never constructs another original fold or output.
-/
def ofOutputs {Item : Type} {source left right : Item → RefinementProgram} {word : List Item}
    (retained : OutputSumAddition source left right word)
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (source_eq : sourceOutput = outputSum (word.map source))
    (left_eq : leftOutput = outputSum (word.map left))
    (right_eq : rightOutput = outputSum (word.map right)) : OutputSumAddition source left right word :=
  let first := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent sourceOutput.name name)
    (Equivalence.NamedEquivalent.refl sourceOutput.name)
    (congrArg (fun output : CoherentNamed => output.name)
      (source_eq.trans retained.first_eq.symm))
  let second := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent name leftOutput.name)
    (Equivalence.NamedEquivalent.refl leftOutput.name)
    (congrArg (fun output : CoherentNamed => output.name)
      (left_eq.trans retained.second_eq.symm))
  let third := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent name rightOutput.name)
    (Equivalence.NamedEquivalent.refl rightOutput.name)
    (congrArg (fun output : CoherentNamed => output.name)
      (right_eq.trans retained.third_eq.symm))
  ⟨sourceOutput, leftOutput, rightOutput, first.trans (retained.equivalent.trans
    (Congruence.coherentAdd_respects retained.second leftOutput retained.third rightOutput second third)),
    source_eq, left_eq, right_eq⟩

/-- Whole-fold adoption returns exactly its three supplied original aggregate observations. -/
theorem ofOutputs_outputs {Item : Type} {source left right : Item → RefinementProgram} {word : List Item}
    (retained : OutputSumAddition source left right word)
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (source_eq : sourceOutput = outputSum (word.map source))
    (left_eq : leftOutput = outputSum (word.map left))
    (right_eq : rightOutput = outputSum (word.map right)) :
    (retained.ofOutputs sourceOutput leftOutput rightOutput source_eq left_eq right_eq).first = sourceOutput ∧
      (retained.ofOutputs sourceOutput leftOutput rightOutput source_eq left_eq right_eq).second = leftOutput ∧
      (retained.ofOutputs sourceOutput leftOutput rightOutput source_eq left_eq right_eq).third = rightOutput :=
  ⟨rfl, rfl, rfl⟩

end OutputSumAddition

/-- Combine the same original head and tail additive controllers in one ordered source step. -/
private def outputSum_add_step (first second third tailFirst tailSecond tailThird : CoherentNamed)
    (head : Equivalence.NamedEquivalent first.name (CoherentNamed.add second third).name)
    (tail : Equivalence.NamedEquivalent tailFirst.name (CoherentNamed.add tailSecond tailThird).name) :
    Equivalence.NamedEquivalent (CoherentNamed.add first tailFirst).name
      (CoherentNamed.add (CoherentNamed.add second tailSecond) (CoherentNamed.add third tailThird)).name :=
  (Congruence.coherentAdd_respects first (CoherentNamed.add second third)
    tailFirst (CoherentNamed.add tailSecond tailThird) head tail).trans
      (Coherent.Additive.coherentAdd_interchange second third tailSecond tailThird)

/-- Add actual per-occurrence source comparisons while retaining every supplied output observation.

The structural tail returns all three folds once. Original program identities
are erased readbacks; each executable head reads the supplied observation,
without calling an original output, model or stage factory.
-/
def outputSum_add_ofObservations {Item : Type} (source left right : Item → RefinementProgram)
    (sourceOutput leftOutput rightOutput : Item → CoherentNamed)
    (source_eq : ∀ item, sourceOutput item = (source item).output)
    (left_eq : ∀ item, leftOutput item = (left item).output)
    (right_eq : ∀ item, rightOutput item = (right item).output) :
    (word : List Item) →
    (∀ item ∈ word, Equivalence.NamedEquivalent (sourceOutput item).name
      (CoherentNamed.add (leftOutput item) (rightOutput item)).name) → OutputSumAddition source left right word
  | [], _ =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, zero, zero, (Arithmetic.Add.coherentAdd_zero_left zero).symm, rfl, rfl, rfl⟩
  | item :: remaining, compared =>
      let tail := outputSum_add_ofObservations source left right sourceOutput leftOutput rightOutput
        source_eq left_eq right_eq remaining
        (fun entry member => compared entry (List.Mem.tail item member))
      let first := sourceOutput item
      let second := leftOutput item
      let third := rightOutput item
      let comparison := outputSum_add_step first second third tail.first tail.second tail.third
        (compared item (List.Mem.head remaining)) tail.equivalent
      ⟨CoherentNamed.add first tail.first, CoherentNamed.add second tail.second, CoherentNamed.add third tail.third,
        comparison,
        by
          change CoherentNamed.add (sourceOutput item) tail.first = _
          rewrite [source_eq item, tail.first_eq]
          rfl,
        by
          change CoherentNamed.add (leftOutput item) tail.second = _
          rewrite [left_eq item, tail.second_eq]
          rfl,
        by
          change CoherentNamed.add (rightOutput item) tail.third = _
          rewrite [right_eq item, tail.third_eq]
          rfl⟩

/-- The original observed builder retains its complete head/tail value after extracting the shared comparison step. -/
theorem outputSum_add_ofObservations_cons {Item : Type} (source left right : Item → RefinementProgram)
    (sourceHeads leftHeads rightHeads : Item → CoherentNamed)
    (source_eq : ∀ item, sourceHeads item = (source item).output)
    (left_eq : ∀ item, leftHeads item = (left item).output)
    (right_eq : ∀ item, rightHeads item = (right item).output)
    (item : Item) (remaining : List Item)
    (compared : ∀ entry ∈ item :: remaining, Equivalence.NamedEquivalent (sourceHeads entry).name
      (CoherentNamed.add (leftHeads entry) (rightHeads entry)).name) :
    outputSum_add_ofObservations source left right sourceHeads leftHeads rightHeads source_eq left_eq right_eq
      (item :: remaining) compared =
      (let tail := outputSum_add_ofObservations source left right sourceHeads leftHeads rightHeads
          source_eq left_eq right_eq remaining (fun entry member => compared entry (List.Mem.tail item member))
       let first := sourceHeads item
       let second := leftHeads item
       let third := rightHeads item
       let relation := (Congruence.coherentAdd_respects first (CoherentNamed.add second third)
          tail.first (CoherentNamed.add tail.second tail.third)
          (compared item (List.Mem.head remaining)) tail.equivalent).trans
            (Coherent.Additive.coherentAdd_interchange second third tail.second tail.third)
       (⟨CoherentNamed.add first tail.first, CoherentNamed.add second tail.second,
         CoherentNamed.add third tail.third, relation,
         congrArg₂ CoherentNamed.add (source_eq item) tail.first_eq,
         congrArg₂ CoherentNamed.add (left_eq item) tail.second_eq,
         congrArg₂ CoherentNamed.add (right_eq item) tail.third_eq⟩ :
         OutputSumAddition source left right (item :: remaining))) := by rfl

/-- Adopt three complete supplied source folds without rebuilding their whole productive outputs.

The original observed builder constructs only the proper tail. Its same
head/tail comparison step then supplies the whole additive controller,
transported onto the actual supplied outputs through their retained word
identities. No programme or observation factory is invoked.
-/
def outputSum_add_ofWholeObservations {Item : Type} (source left right : Item → RefinementProgram)
    (sourceHeads leftHeads rightHeads : Item → CoherentNamed)
    (source_eq : ∀ item, sourceHeads item = (source item).output)
    (left_eq : ∀ item, leftHeads item = (left item).output)
    (right_eq : ∀ item, rightHeads item = (right item).output)
    (word : List Item)
    (compared : ∀ item ∈ word, Equivalence.NamedEquivalent (sourceHeads item).name
      (CoherentNamed.add (leftHeads item) (rightHeads item)).name)
    (first second third : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (secondOriginal : second = outputSum (word.map left))
    (thirdOriginal : third = outputSum (word.map right)) : OutputSumAddition source left right word :=
  match word with
  | [] =>
    let retained := outputSum_add_ofObservations source left right sourceHeads leftHeads rightHeads
      source_eq left_eq right_eq [] compared
    retained.ofOutputs first second third firstOriginal secondOriginal thirdOriginal
  | item :: remaining =>
    let tail := outputSum_add_ofObservations source left right sourceHeads leftHeads rightHeads
      source_eq left_eq right_eq remaining (fun entry member => compared entry (List.Mem.tail item member))
    have before : first = CoherentNamed.add (sourceHeads item) tail.first := by
      exact firstOriginal.trans (congrArg₂ CoherentNamed.add (source_eq item).symm tail.first_eq.symm)
    have middle : second = CoherentNamed.add (leftHeads item) tail.second := by
      exact secondOriginal.trans (congrArg₂ CoherentNamed.add (left_eq item).symm tail.second_eq.symm)
    have after : third = CoherentNamed.add (rightHeads item) tail.third := by
      exact thirdOriginal.trans (congrArg₂ CoherentNamed.add (right_eq item).symm tail.third_eq.symm)
    let start := Eq.ndrec (motive := fun target : CoherentNamed => Equivalence.NamedEquivalent first.name target.name)
      (Equivalence.NamedEquivalent.refl first.name) before
    let secondCompared := Eq.ndrec
      (motive := fun target : CoherentNamed => Equivalence.NamedEquivalent second.name target.name)
      (Equivalence.NamedEquivalent.refl second.name) middle
    let thirdCompared := Eq.ndrec
      (motive := fun target : CoherentNamed => Equivalence.NamedEquivalent third.name target.name)
      (Equivalence.NamedEquivalent.refl third.name) after
    let step := outputSum_add_step (sourceHeads item) (leftHeads item) (rightHeads item)
      tail.first tail.second tail.third (compared item (List.Mem.head remaining)) tail.equivalent
    ⟨first, second, third, start.trans (step.trans
      (Congruence.coherentAdd_respects second (CoherentNamed.add (leftHeads item) tail.second)
        third (CoherentNamed.add (rightHeads item) tail.third) secondCompared thirdCompared).symm),
      firstOriginal, secondOriginal, thirdOriginal⟩

/-- Retained whole adoption returns the exact three supplied productive outputs. -/
theorem outputSum_add_ofWholeObservations_outputs {Item : Type} (source left right : Item → RefinementProgram)
    (sourceHeads leftHeads rightHeads : Item → CoherentNamed)
    (source_eq : ∀ item, sourceHeads item = (source item).output)
    (left_eq : ∀ item, leftHeads item = (left item).output)
    (right_eq : ∀ item, rightHeads item = (right item).output)
    (word : List Item)
    (compared : ∀ item ∈ word, Equivalence.NamedEquivalent (sourceHeads item).name
      (CoherentNamed.add (leftHeads item) (rightHeads item)).name)
    (first second third : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (secondOriginal : second = outputSum (word.map left))
    (thirdOriginal : third = outputSum (word.map right)) :
    let retained := outputSum_add_ofWholeObservations source left right sourceHeads leftHeads rightHeads
      source_eq left_eq right_eq word compared first second third firstOriginal secondOriginal thirdOriginal
    retained.first = first ∧ retained.second = second ∧ retained.third = third := by
  cases word <;> exact ⟨rfl, rfl, rfl⟩

/-- An actual observed fold and its same original geometric fold with both retained identities. -/
private abbrev ObservedGeometricFold {Item : Type} (program : Item → RefinementProgram) (word : List Item) :=
  GeometricFoldCache (word.map program)

/-- Build proper observation and geometric tails once, reading only supplied original output caches. -/
private def observedGeometricFold {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output) :
    (word : List Item) → ObservedGeometricFold program word
  | [] =>
      let zero := CoherentNamed.Coherence.exact 0
      let geometric := GeometricApproximation.exact 0
      ⟨zero, geometric, geometricZero_equivalent_exact.symm, rfl, rfl⟩
  | item :: remaining =>
      let tail := observedGeometricFold program observations original remaining
      let head := observations item
      let geometric := (program item).geometric
      let comparison := coherentAdd_equivalent_geometricAdd
        head tail.output geometric tail.geometric
        (Comparison.output_equivalent_geometric_ofOutput (program item) head (original item)) tail.comparison
      ⟨CoherentNamed.add head tail.output, geometric.add tail.geometric, comparison,
        by
          change CoherentNamed.add (observations item) tail.output = _
          rewrite [original item, tail.output_eq]
          rfl,
        congrArg (fun rest => geometric.add rest) tail.geometric_eq⟩

/-- Adopt the actual supplied whole output in its observation-based original geometric comparison. -/
private def observedGeometricOfOutput {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output)
    (word : List Item) (output : CoherentNamed) (output_eq : output = outputSum (word.map program)) :
    Σ geometric : GeometricApproximation,
      { _comparison : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name //
        geometric = geometricSum (word.map program) } :=
  let retained := observedGeometricFold program observations original word
  let same := output_eq.trans retained.output_eq.symm
  let adopted := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
    (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) same)
  ⟨retained.geometric, ⟨adopted.trans retained.comparison, retained.geometric_eq⟩⟩

/-- Compare two supplied folds through an actual permutation of the same retained output observations. -/
private def reorderedObservations {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output)
    {left right : List Item} (order : List.Perm left right)
    (first last : CoherentNamed) (first_eq : first = outputSum (left.map program))
    (last_eq : last = outputSum (right.map program)) : Equivalence.NamedEquivalent first.name last.name := by
  let before := observedGeometricOfOutput program observations original left first first_eq
  let after := observedGeometricOfOutput program observations original right last last_eq
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed before.1).name
      (PeriodMatrix.geometricNamed after.1).name := by
    apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change before.1.sample stage = after.1.sample stage
    rewrite [before.2.property, after.2.property, geometricSum_sample_eq_gaussianSum,
      geometricSum_sample_eq_gaussianSum]
    exact gaussianSum_map_perm _ (Permutation.map program order)
  exact before.2.val.trans (samples.trans after.2.val.symm)

/-- Construct a cancelled paired fold from actual supplied observations and their genuine local comparisons. -/
private def pairedZeroObservations {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output) :
    (pairs : List (Item × Item)) →
    (∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (observations pair.1) (observations pair.2)).name (CoherentNamed.Coherence.exact 0).name) →
    PairedZeroFold program pairs
  | [], _ =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, ⟨Equivalence.NamedEquivalent.refl zero.name, rfl⟩⟩
  | pair :: remaining, comparisons =>
      let tail := pairedZeroObservations program observations original remaining
        (fun entry member => comparisons entry (List.Mem.tail pair member))
      let first := observations pair.1
      let second := observations pair.2
      let zero := CoherentNamed.Coherence.exact 0
      let output := CoherentNamed.add first (CoherentNamed.add second tail.1)
      let comparison := ((Arithmetic.Add.coherentAdd_assoc first second tail.1).symm.trans
        (Congruence.coherentAdd_respects (CoherentNamed.add first second) zero tail.1 zero
          (comparisons pair (List.Mem.head remaining)) tail.2.val)).trans
            (Arithmetic.Add.coherentAdd_zero_right zero)
      ⟨output, ⟨comparison, by
        change CoherentNamed.add (observations pair.1) (CoherentNamed.add (observations pair.2) tail.1) = _
        rewrite [original pair.1, original pair.2, tail.2.property]
        rfl⟩⟩

/-- Retain actual observed prefix and joined folds over the same supplied original right tail. -/
private def adjoinObservations {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output)
    (right : List Item) (tail : CoherentNamed) (tail_eq : tail = outputSum (right.map program)) :
    (left : List Item) → Σ first : CoherentNamed, Σ joined : CoherentNamed,
      { _comparison : Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name //
        first = outputSum (left.map program) ∧ joined = outputSum ((left ++ right).map program) }
  | [] =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, tail, ⟨(Arithmetic.Add.coherentAdd_zero_left tail).symm, rfl, tail_eq⟩⟩
  | item :: remaining =>
      let retained := adjoinObservations program observations original right tail tail_eq remaining
      let head := observations item
      let first := CoherentNamed.add head retained.1
      let joined := CoherentNamed.add head retained.2.1
      let comparison := (Congruence.coherentAdd_respects head head retained.2.1
        (CoherentNamed.add retained.1 tail) (Equivalence.NamedEquivalent.refl head.name) retained.2.2.val).trans
          (Arithmetic.Add.coherentAdd_assoc head retained.1 tail).symm
      ⟨first, joined, ⟨comparison, by
          change CoherentNamed.add (observations item) retained.1 = _
          rewrite [original item, retained.2.2.property.1]
          rfl, by
          change CoherentNamed.add (observations item) retained.2.1 = _
          rewrite [original item, retained.2.2.property.2]
          rfl⟩⟩

/-- Adopt both supplied whole folds while reading only actual retained head observations in new proper tails. -/
def appendObservations {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output)
    (left right : List Item) (first tail : CoherentNamed)
    (first_eq : first = outputSum (left.map program)) (tail_eq : tail = outputSum (right.map program)) :
    Σ joined : CoherentNamed,
      { _comparison : Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name //
        joined = outputSum ((left ++ right).map program) } :=
  let retained := adjoinObservations program observations original right tail tail_eq left
  let same := first_eq.trans retained.2.2.property.1.symm
  let target := CoherentNamed.add first tail
  let adopted := Eq.ndrec (motive := fun name =>
      Equivalence.NamedEquivalent target.name (CoherentNamed.add name tail).name)
    (Equivalence.NamedEquivalent.refl target.name) same
  ⟨retained.2.1, ⟨retained.2.2.val.trans adopted.symm, retained.2.2.property.2⟩⟩

/-- Cancel actual finite seam occurrences while retaining their supplied original head and whole-fold observations.

The constructive incidence permutation accounts for the original positions
and multiplicities. Only genuine local comparisons remove internal pairs;
all choosing and readback use the supplied observations. No original output
factory is called, and no global source balance is supplied.
-/
def outputSum_sewn_zero_ofObservations {Item : Type} (program : Item → RefinementProgram)
    (observations : Item → CoherentNamed) (original : ∀ item, observations item = (program item).output)
    (inventory outer : List Item) (pairs : List (Item × Item))
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (comparisons : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add (observations pair.1) (observations pair.2)).name (CoherentNamed.Coherence.exact 0).name)
    (sourceOutput outerOutput : CoherentNamed)
    (source_eq : sourceOutput = outputSum (inventory.map program))
    (outer_eq : outerOutput = outputSum (outer.map program)) :
    Equivalence.NamedEquivalent sourceOutput.name outerOutput.name := by
  let paired := pairedZeroObservations program observations original pairs comparisons
  let joined := appendObservations program observations original outer
    (pairs.flatMap (fun pair => [pair.1, pair.2])) outerOutput paired.1 outer_eq paired.2.property
  let reordered := reorderedObservations program observations original incidence sourceOutput joined.1
    source_eq joined.2.property
  exact reordered.trans (joined.2.val.trans
    ((Congruence.coherentAdd_respects outerOutput outerOutput paired.1 (CoherentNamed.Coherence.exact 0)
      (Equivalence.NamedEquivalent.refl outerOutput.name) paired.2.val).trans
        (Arithmetic.Add.coherentAdd_zero_right outerOutput)))

/-- Compare two actual mapped source banks by their displayed original occurrences, computing each pair of tails once.

The head adopter receives both actual supplied program entries and their
original-bank identities. Repeated indices remain repeated ordered
occurrences. Each recursive result retains both tail folds, so extending
the comparison never rebuilds an original tail or a program factory.
-/
@[expose] def outputSum_map_compare {Index : Type} (source target : Index → RefinementProgram)
    (compare : ∀ index (first last : RefinementProgram), first = source index → last = target index →
      Equivalence.NamedEquivalent first.output.name last.output.name) :
    (indices : List Index) → OutputSumComparison (indices.map source) (indices.map target)
  | [] => OutputSumComparison.empty
  | index :: remaining =>
      let first := source index
      let last := target index
      let tails := outputSum_map_compare source target compare remaining
      OutputSumComparison.cons first last (remaining.map source) (remaining.map target) tails
        (compare index first last rfl rfl)

/-- Compare original observed head banks while retaining each proper-tail fold exactly once.

The program owners occur only in the exact fold provenance. Every actual
head observation and local comparison is supplied; structural recursion
constructs the previously unavailable ordered tail sums without a program
output factory.
-/
private def comparedObservations {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (targetHeads index).name) :
    (word : List Index) → OutputSumComparison (word.map source) (word.map target)
  | [] => OutputSumComparison.empty
  | index :: remaining =>
      let tails := comparedObservations source target sourceHeads targetHeads
        sourceOriginal targetOriginal compare remaining
      let first := sourceHeads index
      let last := targetHeads index
      let sourceFold := CoherentNamed.add first tails.first
      let targetFold := CoherentNamed.add last tails.last
      let comparison := Congruence.coherentAdd_respects first last tails.first tails.last
        (compare index) tails.equivalent
      ⟨sourceFold, targetFold, comparison,
        congrArg₂ CoherentNamed.add (sourceOriginal index) tails.source_eq,
        congrArg₂ CoherentNamed.add (targetOriginal index) tails.target_eq⟩

/-- Adopt both whole output folds and compare their same ordered original observed head banks.

Every local relation concerns the supplied head observations, whose exact
program provenance remains separate. Only previously unavailable proper
tails are constructed once. The returned original comparison retains both
supplied whole folds; no program output or complete bank is rebuilt, and
no proposed whole-output relation is a premise.
-/
def outputSum_map_compare_ofObservations {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (targetHeads index).name)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (lastOriginal : last = outputSum (word.map target)) :
    OutputSumComparison (word.map source) (word.map target) :=
  match word with
  | [] =>
      have same : first = last := firstOriginal.trans lastOriginal.symm
      let comparison := Eq.ndrec
        (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent first.name value.name)
        (Equivalence.NamedEquivalent.refl first.name) same
      OutputSumComparison.ofOutputs first last firstOriginal lastOriginal comparison
  | index :: remaining =>
      let tails := comparedObservations source target sourceHeads targetHeads
        sourceOriginal targetOriginal compare remaining
      let initial := sourceHeads index
      let terminal := targetHeads index
      have firstView : first = CoherentNamed.add initial tails.first :=
        firstOriginal.trans (congrArg₂ CoherentNamed.add (sourceOriginal index) tails.source_eq).symm
      have lastView : last = CoherentNamed.add terminal tails.last :=
        lastOriginal.trans (congrArg₂ CoherentNamed.add (targetOriginal index) tails.target_eq).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent first.name name)
        (Equivalence.NamedEquivalent.refl first.name) (congrArg (fun value : CoherentNamed => value.name) firstView)
      let after := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent last.name name)
        (Equivalence.NamedEquivalent.refl last.name) (congrArg (fun value : CoherentNamed => value.name) lastView)
      let middle := Congruence.coherentAdd_respects initial terminal tails.first tails.last
        (compare index) tails.equivalent
      OutputSumComparison.ofOutputs first last firstOriginal lastOriginal (before.trans (middle.trans after.symm))

/-- The observed-bank adopter retains both supplied whole output objects exactly.

Only the displayed cache identities are read. The constructor remains
opaque; callers can transport the retained relation to these same original
objects without invoking a canonical output-fold reader.
-/
theorem outputSum_map_compare_ofObservations_original {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (targetHeads index).name)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (lastOriginal : last = outputSum (word.map target)) :
    (outputSum_map_compare_ofObservations source target sourceHeads targetHeads sourceOriginal targetOriginal
      compare word first last firstOriginal lastOriginal).first = first ∧
    (outputSum_map_compare_ofObservations source target sourceHeads targetHeads sourceOriginal targetOriginal
      compare word first last firstOriginal lastOriginal).last = last := by
  cases word <;> exact ⟨Eq.trans rfl rfl, Eq.trans rfl rfl⟩

/-- Compare supplied whole output and geometric folds while reading only retained original head observations.

The same original ordered occurrences index the program and observation
banks. Only proper-tail folds are built; both supplied whole folds provide
choosing and readback through their exact original identities. No program,
output factory or whole geometric fold is rebuilt by this adopter.
-/
def outputSum_equivalent_geometricSum_ofObservations {Item : Type}
    (program : Item → RefinementProgram) (observations : Item → CoherentNamed)
    (original : ∀ item, observations item = (program item).output) (word : List Item)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (output_eq : output = outputSum (word.map program))
    (geometric_eq : geometric = geometricSum (word.map program)) :
    Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name :=
  match word with
  | [] =>
      have first : output = CoherentNamed.Coherence.exact 0 := output_eq
      have last : geometric = GeometricApproximation.exact 0 := geometric_eq
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) first)
      let after := Eq.ndrec
        (motive := fun name => Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed geometric).name name)
        (Equivalence.NamedEquivalent.refl (PeriodMatrix.geometricNamed geometric).name)
        (congrArg (fun value => (PeriodMatrix.geometricNamed value).name) last)
      before.trans (geometricZero_equivalent_exact.symm.trans after.symm)
  | item :: remaining =>
      let retained := observedGeometricFold program observations original remaining
      let headOutput := observations item
      let headGeometric := (program item).geometric
      have first : output = CoherentNamed.add headOutput retained.output :=
        output_eq.trans (congrArg₂ CoherentNamed.add (original item) retained.output_eq).symm
      have last : geometric = headGeometric.add retained.geometric :=
        geometric_eq.trans (congrArg (fun tail => headGeometric.add tail) retained.geometric_eq).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) first)
      let after := Eq.ndrec
        (motive := fun name => Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed geometric).name name)
        (Equivalence.NamedEquivalent.refl (PeriodMatrix.geometricNamed geometric).name)
        (congrArg (fun value => (PeriodMatrix.geometricNamed value).name) last)
      let middle := coherentAdd_equivalent_geometricAdd headOutput retained.output headGeometric retained.geometric
        (Comparison.output_equivalent_geometric_ofOutput (program item) headOutput (original item)) retained.comparison
      before.trans (middle.trans after.symm)

/-- Entrywise original scaling provenance identifies the same retained ordered word structurally. -/
private theorem scaledObservationWord {Index : Type} (source target : Index → RefinementProgram)
    (factor : Canonical) (original : ∀ index, target index = (source index).scale factor) :
    ∀ word : List Index, word.map target = (word.map source).map (fun program => program.scale factor)
  | [] => rfl
  | index :: remaining =>
      congrArg₂ List.cons (original index) (scaledObservationWord source target factor original remaining)

/-- Derive original source scaling from both retained head banks and actual whole output/geometric folds.

The scaled programs retain their entrywise original scaling provenance.
Both actual supplied head banks feed the existing cache-aware geometric
adopters. Scalar sample scaling derives the relation; no desired output
comparison is a premise and no original output head or whole fold is built
again. The exact coefficient and its geometric view are retained once.
-/
def outputSum_scale_ofObservations {Index : Type} (source target : Index → RefinementProgram)
    (factor : Canonical) (scaled : ∀ index, target index = (source index).scale factor)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output) (word : List Index)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum (word.map source))
    (targetOutput_eq : targetOutput = outputSum (word.map target))
    (sourceGeometric_eq : sourceGeometric = geometricSum (word.map source))
    (targetGeometric_eq : targetGeometric = geometricSum (word.map target)) :
    Equivalence.NamedEquivalent targetOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) sourceOutput).name := by
  let coefficient := CoherentNamed.Coherence.exact factor
  let exact := GeometricApproximation.exact factor
  let product := exact.mul sourceGeometric
  let sourceComparison := outputSum_equivalent_geometricSum_ofObservations source sourceHeads sourceOriginal word
    sourceOutput sourceGeometric sourceOutput_eq sourceGeometric_eq
  let targetComparison := outputSum_equivalent_geometricSum_ofObservations target targetHeads targetOriginal word
    targetOutput targetGeometric targetOutput_eq targetGeometric_eq
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    coefficient sourceOutput exact sourceGeometric (geometricExact_equivalent_exact factor).symm sourceComparison
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed targetGeometric).name
      (PeriodMatrix.geometricNamed product).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change targetGeometric.sample stage = factor * sourceGeometric.sample stage
    rewrite [targetGeometric_eq, sourceGeometric_eq, scaledObservationWord source target factor scaled word]
    exact geometricSum_scale_sample (word.map source) factor stage
  exact targetComparison.trans (samples.trans multiplication.symm)

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

end

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum gaussianSum_map_perm)
open Purelib.Data.List
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (coherentNeg_equivalent_geometricNeg)
open Purelib.Riemann.Periods

/-- Negating each retained finite scalar sample negates its same ordered Gaussian sum. -/
private theorem negativeSampleWord {Index : Type} (value : Index → Canonical) : ∀ word : List Index,
    gaussianSum (word.map fun index => -(value index)) =
      -(gaussianSum (word.map value))
  | [] => by change (0 : Canonical) = -0; ring1
  | index :: remaining => by
      change -(value index) +
        gaussianSum (remaining.map fun index => -(value index)) =
          -(value index + gaussianSum (remaining.map value))
      rewrite [negativeSampleWord value remaining]
      ring1

/-- Genuine original parameter-reversed programs negate the same actual finite word sample in reverse order.

The original occurrence list and actual source/target producers remain
supplied. Each target has the exact retained parameter-reversal equation;
finite scalar permutation and negation derive the whole sample identity.
-/
theorem geometricSum_reverseParameter_sample {Index : Type} (source target : Index → RefinementProgram)
    (reversed : ∀ index, target index = (source index).reverseParameter) (word : List Index) (stage : Nat) :
    (geometricSum (word.reverse.map target)).sample stage = -(geometricSum (word.map source)).sample stage := by
  rewrite [geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum, Map.map_map, Map.map_map]
  have heads (index : Index) : ((target index).model stage).integralSample =
      -((source index).model stage).integralSample := by
    rewrite [reversed index]
    exact reverseParameter_integralSample (source index) stage
  have stored : gaussianSum
      (word.reverse.map fun index => ((target index).model stage).integralSample) =
        gaussianSum
          (word.reverse.map fun index => -((source index).model stage).integralSample) :=
    congrArg gaussianSum
      (Map.map_congr_left (fun index _ => heads index))
  exact stored.trans ((gaussianSum_map_perm
    (fun index => -((source index).model stage).integralSample) (Permutation.reverse word).symm).trans
      (negativeSampleWord (fun index => ((source index).model stage).integralSample) word))

/-- Actual reversed source words consume both supplied whole output-to-geometric controllers.

The original source/target programmes, ordered occurrences, heads and whole
folds stay inputs. Exact parameter-reversed model samples derive the
negative whole sampler. Both already completed whole controllers are used
directly, preserving their original requests, starts and payments.
-/
def outputSum_reverseParameter_ofComparisons {Index : Type} (source target : Index → RefinementProgram)
    (reversed : ∀ index, target index = (source index).reverseParameter)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (_sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (_targetOriginal : ∀ index, targetHeads index = (target index).output) (word backwards : List Index)
    (backwardsOriginal : backwards = word.reverse)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (_sourceOutput_eq : sourceOutput = outputSum (word.map source))
    (_targetOutput_eq : targetOutput = outputSum (backwards.map target))
    (sourceGeometric_eq : sourceGeometric = geometricSum (word.map source))
    (targetGeometric_eq : targetGeometric = geometricSum (backwards.map target))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (targetComparison : Equivalence.NamedEquivalent targetOutput.name
      (PeriodMatrix.geometricNamed targetGeometric).name) :
    Equivalence.NamedEquivalent targetOutput.name (CoherentNamed.neg sourceOutput).name := by
  let negative := coherentNeg_equivalent_geometricNeg sourceOutput sourceGeometric sourceComparison
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed targetGeometric).name
      (PeriodMatrix.geometricNamed sourceGeometric.neg).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change targetGeometric.sample stage = -(sourceGeometric.sample stage)
    rewrite [sourceGeometric_eq, targetGeometric_eq, backwardsOriginal]
    exact geometricSum_reverseParameter_sample source target reversed word stage
  exact targetComparison.trans (samples.trans negative.symm)

/-- Build the missing whole-controller factors for actual parameter-reversed source words.

Both original head banks and supplied whole output/geometric folds retain
their actual owners. The original two supplied-observation builders
complete the missing factors once, then the saved-controller operation
derives the negative output relation from genuine stage reversal.
-/
def outputSum_reverseParameter_ofObservations {Index : Type} (source target : Index → RefinementProgram)
    (reversed : ∀ index, target index = (source index).reverseParameter)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output) (word backwards : List Index)
    (backwardsOriginal : backwards = word.reverse)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum (word.map source))
    (targetOutput_eq : targetOutput = outputSum (backwards.map target))
    (sourceGeometric_eq : sourceGeometric = geometricSum (word.map source))
    (targetGeometric_eq : targetGeometric = geometricSum (backwards.map target)) :
    Equivalence.NamedEquivalent targetOutput.name (CoherentNamed.neg sourceOutput).name := by
  let sourceComparison := outputSum_equivalent_geometricSum_ofObservations source sourceHeads sourceOriginal word
    sourceOutput sourceGeometric sourceOutput_eq sourceGeometric_eq
  let targetComparison := outputSum_equivalent_geometricSum_ofObservations target targetHeads targetOriginal
    backwards targetOutput targetGeometric targetOutput_eq targetGeometric_eq
  exact outputSum_reverseParameter_ofComparisons
    source target reversed sourceHeads targetHeads sourceOriginal targetOriginal word backwards
    backwardsOriginal sourceOutput targetOutput sourceGeometric targetGeometric sourceOutput_eq targetOutput_eq
    sourceGeometric_eq targetGeometric_eq sourceComparison targetComparison

/-- The old builder retains its complete original programme/head/fold/controller choices before delegating. -/
theorem outputSum_reverseParameter_ofObservations_original {Index : Type} (source target : Index → RefinementProgram)
    (reversed : ∀ index, target index = (source index).reverseParameter)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output) (word backwards : List Index)
    (backwardsOriginal : backwards = word.reverse)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum (word.map source))
    (targetOutput_eq : targetOutput = outputSum (backwards.map target))
    (sourceGeometric_eq : sourceGeometric = geometricSum (word.map source))
    (targetGeometric_eq : targetGeometric = geometricSum (backwards.map target)) :
    outputSum_reverseParameter_ofObservations
      source target reversed sourceHeads targetHeads sourceOriginal targetOriginal word backwards
    backwardsOriginal sourceOutput targetOutput sourceGeometric targetGeometric sourceOutput_eq targetOutput_eq
    sourceGeometric_eq targetGeometric_eq =
      (let sourceComparison := outputSum_equivalent_geometricSum_ofObservations
        source sourceHeads sourceOriginal word sourceOutput sourceGeometric sourceOutput_eq sourceGeometric_eq
       let targetComparison := outputSum_equivalent_geometricSum_ofObservations
         target targetHeads targetOriginal backwards targetOutput targetGeometric targetOutput_eq targetGeometric_eq
       outputSum_reverseParameter_ofComparisons
         source target reversed sourceHeads targetHeads sourceOriginal targetOriginal word backwards
    backwardsOriginal sourceOutput targetOutput sourceGeometric targetGeometric sourceOutput_eq targetOutput_eq
    sourceGeometric_eq targetGeometric_eq sourceComparison targetComparison) := by rfl

/-- The complete old constructor value keeps its original ordered finite-sampling and controller algorithm. -/
theorem outputSum_reverseParameter_ofObservations_agrees {Index : Type} (source target : Index → RefinementProgram)
    (reversed : ∀ index, target index = (source index).reverseParameter)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output) (word backwards : List Index)
    (backwardsOriginal : backwards = word.reverse)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutput_eq : sourceOutput = outputSum (word.map source))
    (targetOutput_eq : targetOutput = outputSum (backwards.map target))
    (sourceGeometric_eq : sourceGeometric = geometricSum (word.map source))
    (targetGeometric_eq : targetGeometric = geometricSum (backwards.map target)) :
    outputSum_reverseParameter_ofObservations
      source target reversed sourceHeads targetHeads sourceOriginal targetOriginal word backwards
    backwardsOriginal sourceOutput targetOutput sourceGeometric targetGeometric sourceOutput_eq targetOutput_eq
    sourceGeometric_eq targetGeometric_eq = (by
      let sourceComparison := outputSum_equivalent_geometricSum_ofObservations source sourceHeads sourceOriginal word
        sourceOutput sourceGeometric sourceOutput_eq sourceGeometric_eq
      let targetComparison := outputSum_equivalent_geometricSum_ofObservations target targetHeads targetOriginal
        backwards targetOutput targetGeometric targetOutput_eq targetGeometric_eq
      let negative := coherentNeg_equivalent_geometricNeg sourceOutput sourceGeometric sourceComparison
      have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed targetGeometric).name
          (PeriodMatrix.geometricNamed sourceGeometric.neg).name := by
        apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
        intro stage
        change targetGeometric.sample stage = -(sourceGeometric.sample stage)
        rewrite [sourceGeometric_eq, targetGeometric_eq, backwardsOriginal]
        exact geometricSum_reverseParameter_sample source target reversed word stage
      exact targetComparison.trans (samples.trans negative.symm)
    ) := by rfl

section SampleComparisons

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- Genuine per-entry sample payments compare both saved original whole output and geometric folds.

The ordered word retains both original program banks and their saved
output heads. Its heterogeneous sample budgets derive the whole geometric
sample bound internally. Existing supplied-observation adopters consume
both actual whole folds; no separate per-head geometric observation, output
factory, program constructor or desired whole relation is supplied.
-/
def outputSum_map_close_ofObservations {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (rates : Index → Fraction.Rational) (nonnegative : ∀ index, 0 ≤ rates index)
    (bounded : ∀ index stage, Norm.Basic.normSq
      (((source index).model stage).integralSample - ((target index).model stage).integralSample) ≤
        quarterRadius (rates index) stage)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source)) (lastOriginal : last = outputSum (word.map target))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometricOriginal : firstGeometric = geometricSum (word.map source))
    (lastGeometricOriginal : lastGeometric = geometricSum (word.map target)) :
    OutputSumComparison (word.map source) (word.map target) := by
  let scale := (word.length : Fraction.Rational) * Squares.coordinateSum (word.map rates)
  have positive : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative rates word (fun index _ => nonnegative index))
  have samples (stage : Nat) : Norm.Basic.normSq
      (firstGeometric.sample stage - lastGeometric.sample stage) ≤ quarterRadius scale stage := by
    rewrite [firstGeometricOriginal, lastGeometricOriginal,
      geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum, Map.map_map, Map.map_map]
    exact Norm.Sum.Bounds.normSq_gaussianSum_map_sub_quarter_le_sum word
      (fun index => ((source index).model stage).integralSample)
      (fun index => ((target index).model stage).integralSample) rates stage
      (fun index _ => bounded index stage)
  let before := outputSum_equivalent_geometricSum_ofObservations source sourceHeads sourceOriginal word
    first firstGeometric firstOriginal firstGeometricOriginal
  let after := outputSum_equivalent_geometricSum_ofObservations target targetHeads targetOriginal word
    last lastGeometric lastOriginal lastGeometricOriginal
  let middle := Comparison.geometricNamed_equivalent_of_samples_close firstGeometric lastGeometric
    scale positive samples
  exact OutputSumComparison.ofOutputs first last firstOriginal lastOriginal
    (before.trans (middle.trans after.symm))

/-- The sample-derived whole comparison retains both actual supplied output objects unchanged. -/
theorem outputSum_map_close_ofObservations_original {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (rates : Index → Fraction.Rational) (nonnegative : ∀ index, 0 ≤ rates index)
    (bounded : ∀ index stage, Norm.Basic.normSq
      (((source index).model stage).integralSample - ((target index).model stage).integralSample) ≤
        quarterRadius (rates index) stage)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source)) (lastOriginal : last = outputSum (word.map target))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometricOriginal : firstGeometric = geometricSum (word.map source))
    (lastGeometricOriginal : lastGeometric = geometricSum (word.map target)) :
    (outputSum_map_close_ofObservations source target sourceHeads targetHeads sourceOriginal targetOriginal
      rates nonnegative bounded word first last firstOriginal lastOriginal firstGeometric lastGeometric
      firstGeometricOriginal lastGeometricOriginal).first = first ∧
    (outputSum_map_close_ofObservations source target sourceHeads targetHeads sourceOriginal targetOriginal
      rates nonnegative bounded word first last firstOriginal lastOriginal firstGeometric lastGeometric
      firstGeometricOriginal lastGeometricOriginal).last = last := ⟨rfl, rfl⟩

/-- Derive a heterogeneous source-word comparison from both saved original whole-program controllers.

The original ordered programme banks, heads and complete output/geometric
folds retain their exact factory equations. Actual per-occurrence sample
payments derive only the missing middle geometric comparison; both supplied
same-program controller payloads are consumed directly.
-/
def outputSum_map_close_ofComparisons {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (rates : Index → Fraction.Rational) (nonnegative : ∀ index, 0 ≤ rates index)
    (bounded : ∀ index stage, Norm.Basic.normSq
      (((source index).model stage).integralSample - ((target index).model stage).integralSample) ≤
        quarterRadius (rates index) stage)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source)) (lastOriginal : last = outputSum (word.map target))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometricOriginal : firstGeometric = geometricSum (word.map source))
    (lastGeometricOriginal : lastGeometric = geometricSum (word.map target))
    (firstMeaning : Equivalence.NamedEquivalent first.name (PeriodMatrix.geometricNamed firstGeometric).name)
    (lastMeaning : Equivalence.NamedEquivalent last.name (PeriodMatrix.geometricNamed lastGeometric).name)
    (_firstMeaningOriginal : firstMeaning = outputSum_equivalent_geometricSum_ofObservations
      source sourceHeads sourceOriginal word first firstGeometric firstOriginal firstGeometricOriginal)
    (_lastMeaningOriginal : lastMeaning = outputSum_equivalent_geometricSum_ofObservations
      target targetHeads targetOriginal word last lastGeometric lastOriginal lastGeometricOriginal) :
    OutputSumComparison (word.map source) (word.map target) := by
  let scale := (word.length : Fraction.Rational) * Squares.coordinateSum (word.map rates)
  have positive : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative rates word (fun index _ => nonnegative index))
  have samples (stage : Nat) : Norm.Basic.normSq
      (firstGeometric.sample stage - lastGeometric.sample stage) ≤ quarterRadius scale stage := by
    rewrite [firstGeometricOriginal, lastGeometricOriginal,
      geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum, Map.map_map, Map.map_map]
    exact Norm.Sum.Bounds.normSq_gaussianSum_map_sub_quarter_le_sum word
      (fun index => ((source index).model stage).integralSample)
      (fun index => ((target index).model stage).integralSample) rates stage
      (fun index _ => bounded index stage)
  let middle := Comparison.geometricNamed_equivalent_of_samples_close firstGeometric lastGeometric
    scale positive samples
  exact OutputSumComparison.ofOutputs first last firstOriginal lastOriginal
    (firstMeaning.trans (middle.trans lastMeaning.symm))

/-- Adopting the saved canonical controllers preserves the complete original comparison on every input. -/
theorem outputSum_map_close_ofComparisons_eq {Index : Type} (source target : Index → RefinementProgram)
    (sourceHeads targetHeads : Index → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (rates : Index → Fraction.Rational) (nonnegative : ∀ index, 0 ≤ rates index)
    (bounded : ∀ index stage, Norm.Basic.normSq
      (((source index).model stage).integralSample - ((target index).model stage).integralSample) ≤
        quarterRadius (rates index) stage)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source)) (lastOriginal : last = outputSum (word.map target))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometricOriginal : firstGeometric = geometricSum (word.map source))
    (lastGeometricOriginal : lastGeometric = geometricSum (word.map target))
    (firstMeaning : Equivalence.NamedEquivalent first.name (PeriodMatrix.geometricNamed firstGeometric).name)
    (lastMeaning : Equivalence.NamedEquivalent last.name (PeriodMatrix.geometricNamed lastGeometric).name)
    (firstMeaningOriginal : firstMeaning = outputSum_equivalent_geometricSum_ofObservations
      source sourceHeads sourceOriginal word first firstGeometric firstOriginal firstGeometricOriginal)
    (lastMeaningOriginal : lastMeaning = outputSum_equivalent_geometricSum_ofObservations
      target targetHeads targetOriginal word last lastGeometric lastOriginal lastGeometricOriginal) :
    outputSum_map_close_ofComparisons source target sourceHeads targetHeads sourceOriginal targetOriginal
      rates nonnegative bounded word first last firstOriginal lastOriginal firstGeometric lastGeometric
      firstGeometricOriginal lastGeometricOriginal firstMeaning lastMeaning
      firstMeaningOriginal lastMeaningOriginal =
    outputSum_map_close_ofObservations source target sourceHeads targetHeads sourceOriginal targetOriginal
      rates nonnegative bounded word first last firstOriginal lastOriginal firstGeometric lastGeometric
      firstGeometricOriginal lastGeometricOriginal := by
  cases firstMeaningOriginal
  cases lastMeaningOriginal
  rfl

end SampleComparisons

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.List
open Purelib.Integration.Program
open Purelib.Data.Rat.Fraction (Rational)

/-- Compare an actual whole programme with the saved observations of its independently indexed programme word.

The ordered word retains its exact bank readback, all original output and
geometric heads, both whole folds and their completed controllers. A finite
bound on those actual programme samples pays only the missing comparison;
no output, geometric observation or recursive fold factory is replayed.
-/
def whole_word_output_equivalent_ofObservations (wholeProgram : RefinementProgram)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal)
    (payment : Rational) (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    NamedEquivalent wholeHead.name summed.name := by
  have wholeSample (depth : Nat) :
      wholeGeometric.sample depth = (wholeProgram.model depth).integralSample :=
    congrArg (fun actual : GeometricApproximation => actual.sample depth) wholeGeometricOriginal
  have summedSample (depth : Nat) : summedGeometric.sample depth =
      gaussianSum (word.map fun actual => (actual.model depth).integralSample) := by
    have folded := Sum.geometricList_sample (positions.map geometries) depth
    have composed := Map.map_map (fun actual : GeometricApproximation => actual.sample depth) geometries positions
    have rowsOriginal := Map.map_congr_left
      (function := fun index : Index => (geometries index).sample depth)
      (other := fun index => ((sourcePrograms index).model depth).integralSample)
      (values := positions) (fun index _member =>
        congrArg (fun actual : GeometricApproximation => actual.sample depth) (geometriesOriginal index))
    have composedPrograms := Map.map_map
      (fun actual : RefinementProgram => (actual.model depth).integralSample) sourcePrograms positions
    have order := congrArg (fun values : List RefinementProgram =>
      values.map fun actual => (actual.model depth).integralSample) wordOriginal
    exact (congrArg (fun actual : GeometricApproximation => actual.sample depth) summedGeometricOriginal).trans
      (folded.trans (congrArg gaussianSum
        (composed.trans (rowsOriginal.trans (composedPrograms.symm.trans order)))))
  have paid (depth : Nat) : normSq (wholeGeometric.sample depth - summedGeometric.sample depth) ≤
      quarterRadius payment depth := by
    rewrite [wholeSample depth, summedSample depth]
    exact samples depth
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    wholeGeometric summedGeometric payment nonnegative paid
  exact wholeCompared.trans (compared.trans summedCompared.symm)

/-- The retained whole-word comparison keeps its exact original observation and paid composition branch. -/
private theorem whole_word_output_equivalent_ofObservations_original_proof (wholeProgram : RefinementProgram)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal)
    (payment : Rational) (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    whole_word_output_equivalent_ofObservations wholeProgram sourcePrograms positions word wordOriginal heads
      geometries headsOriginal geometriesOriginal wholeHead summed wholeGeometric summedGeometric wholeHeadOriginal
      wholeGeometricOriginal summedOriginal summedGeometricOriginal comparisons _comparisonsOriginal wholeCompared
      _wholeComparedOriginal summedCompared _summedComparedOriginal payment nonnegative samples =
      (by
        have wholeSample (depth : Nat) :
            wholeGeometric.sample depth = (wholeProgram.model depth).integralSample :=
          congrArg (fun actual : GeometricApproximation => actual.sample depth) wholeGeometricOriginal
        have summedSample (depth : Nat) : summedGeometric.sample depth =
            gaussianSum (word.map fun actual => (actual.model depth).integralSample) := by
          have folded := Sum.geometricList_sample (positions.map geometries) depth
          have composed := Map.map_map (fun actual : GeometricApproximation => actual.sample depth) geometries positions
          have rowsOriginal := Map.map_congr_left
            (function := fun index : Index => (geometries index).sample depth)
            (other := fun index => ((sourcePrograms index).model depth).integralSample)
            (values := positions) (fun index _member =>
              congrArg (fun actual : GeometricApproximation => actual.sample depth) (geometriesOriginal index))
          have composedPrograms := Map.map_map
            (fun actual : RefinementProgram => (actual.model depth).integralSample) sourcePrograms positions
          have order := congrArg (fun values : List RefinementProgram =>
            values.map fun actual => (actual.model depth).integralSample) wordOriginal
          exact (congrArg (fun actual : GeometricApproximation => actual.sample depth) summedGeometricOriginal).trans
            (folded.trans (congrArg gaussianSum
              (composed.trans (rowsOriginal.trans (composedPrograms.symm.trans order)))))
        have paid (depth : Nat) : normSq (wholeGeometric.sample depth - summedGeometric.sample depth) ≤
            quarterRadius payment depth := by
          rewrite [wholeSample depth, summedSample depth]
          exact samples depth
        let compared := Comparison.geometricNamed_equivalent_of_samples_close
          wholeGeometric summedGeometric payment nonnegative paid
        exact wholeCompared.trans (compared.trans summedCompared.symm)
      ) := rfl

/-- Opaque readback retains the complete original paid observation branch for every supplied bank. -/
theorem whole_word_output_equivalent_ofObservations_original (wholeProgram : RefinementProgram)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal)
    (payment : Rational) (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    whole_word_output_equivalent_ofObservations wholeProgram sourcePrograms positions word wordOriginal heads
      geometries headsOriginal geometriesOriginal wholeHead summed wholeGeometric summedGeometric wholeHeadOriginal
      wholeGeometricOriginal summedOriginal summedGeometricOriginal comparisons _comparisonsOriginal wholeCompared
      _wholeComparedOriginal summedCompared _summedComparedOriginal payment nonnegative samples =
      (by
        have wholeSample (depth : Nat) :
            wholeGeometric.sample depth = (wholeProgram.model depth).integralSample :=
          congrArg (fun actual : GeometricApproximation => actual.sample depth) wholeGeometricOriginal
        have summedSample (depth : Nat) : summedGeometric.sample depth =
            gaussianSum (word.map fun actual => (actual.model depth).integralSample) := by
          have folded := Sum.geometricList_sample (positions.map geometries) depth
          have composed := Map.map_map (fun actual : GeometricApproximation => actual.sample depth) geometries positions
          have rowsOriginal := Map.map_congr_left
            (function := fun index : Index => (geometries index).sample depth)
            (other := fun index => ((sourcePrograms index).model depth).integralSample)
            (values := positions) (fun index _member =>
              congrArg (fun actual : GeometricApproximation => actual.sample depth) (geometriesOriginal index))
          have composedPrograms := Map.map_map
            (fun actual : RefinementProgram => (actual.model depth).integralSample) sourcePrograms positions
          have order := congrArg (fun values : List RefinementProgram =>
            values.map fun actual => (actual.model depth).integralSample) wordOriginal
          exact (congrArg (fun actual : GeometricApproximation => actual.sample depth) summedGeometricOriginal).trans
            (folded.trans (congrArg gaussianSum
              (composed.trans (rowsOriginal.trans (composedPrograms.symm.trans order)))))
        have paid (depth : Nat) : normSq (wholeGeometric.sample depth - summedGeometric.sample depth) ≤
            quarterRadius payment depth := by
          rewrite [wholeSample depth, summedSample depth]
          exact samples depth
        let compared := Comparison.geometricNamed_equivalent_of_samples_close
          wholeGeometric summedGeometric payment nonnegative paid
        exact wholeCompared.trans (compared.trans summedCompared.symm)
      ) := whole_word_output_equivalent_ofObservations_original_proof wholeProgram sourcePrograms positions word
        wordOriginal heads geometries headsOriginal geometriesOriginal wholeHead summed wholeGeometric summedGeometric
        wholeHeadOriginal wholeGeometricOriginal summedOriginal summedGeometricOriginal comparisons
        _comparisonsOriginal wholeCompared _wholeComparedOriginal summedCompared _summedComparedOriginal payment
        nonnegative samples

section ObservedRows

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Finite retained head provenance identifies the corresponding ordered program output sum. -/
theorem outputSum_ofFn_heads {count : Nat} (programs : Fin count → RefinementProgram)
    (heads : Fin count → CoherentNamed) (original : ∀ cell, heads cell = (programs cell).output) :
    Coherent.Additive.Sum.sumList (List.ofFn heads) =
      RefinementProgram.outputSum (List.ofFn programs) :=
  (congrArg Coherent.Additive.Sum.sumList
    ((Purelib.Data.List.OfFn.Basic.ofFn_congr original).trans
      (Purelib.Data.List.OfFn.Basic.map_ofFn (function := programs)
        (transform := fun program : RefinementProgram => program.output)).symm)).trans
    (RefinementProgram.outputSum_eq_sumList _).symm
/-- Adopt a supplied concatenated fold while grouping its retained heads beside the same original tail. -/
def appendComparisonOfObservations {Cell : Type} (program : Cell → RefinementProgram)
    (heads : Cell → CoherentNamed) (headsOriginal : ∀ cell, heads cell = (program cell).output)
    (left right : List Cell) (first tail joined : CoherentNamed)
    (firstOriginal : first = outputSum (left.map program))
    (tailOriginal : tail = outputSum (right.map program))
    (joinedOriginal : joined = outputSum ((left ++ right).map program)) :
    Equivalence.NamedEquivalent joined.name (CoherentNamed.add first tail).name :=
  match left with
  | [] =>
      have firstZero : first = CoherentNamed.Coherence.exact 0 := firstOriginal
      have same : joined = tail := joinedOriginal.trans tailOriginal.symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent joined.name name)
        (Equivalence.NamedEquivalent.refl joined.name) (congrArg (fun value : CoherentNamed => value.name) same)
      have zeroRelation : Equivalence.NamedEquivalent tail.name
          (CoherentNamed.add (CoherentNamed.Coherence.exact 0) tail).name :=
        (Arithmetic.Add.coherentAdd_zero_left tail).symm
      let target := Eq.ndrec (motive := fun value : CoherentNamed =>
          Equivalence.NamedEquivalent tail.name (CoherentNamed.add value tail).name)
        zeroRelation firstZero.symm
      before.trans target
  | cell :: remaining =>
      let retained := adjoinObservations program heads headsOriginal right tail tailOriginal remaining
      let head := heads cell
      have firstView : first = CoherentNamed.add head retained.1 :=
        firstOriginal.trans (congrArg₂ CoherentNamed.add (headsOriginal cell)
          retained.2.2.property.1).symm
      have joinedView : joined = CoherentNamed.add head retained.2.1 :=
        joinedOriginal.trans (congrArg₂ CoherentNamed.add (headsOriginal cell)
          retained.2.2.property.2).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent joined.name name)
        (Equivalence.NamedEquivalent.refl joined.name)
        (congrArg (fun value : CoherentNamed => value.name) joinedView)
      let after := Eq.ndrec (motive := fun value : CoherentNamed =>
          Equivalence.NamedEquivalent (CoherentNamed.add first tail).name (CoherentNamed.add value tail).name)
        (Equivalence.NamedEquivalent.refl (CoherentNamed.add first tail).name) firstView
      let middle := (Congruence.coherentAdd_respects head head retained.2.1
        (CoherentNamed.add retained.1 tail) (Equivalence.NamedEquivalent.refl head.name)
        retained.2.2.val).trans (Arithmetic.Add.coherentAdd_assoc head retained.1 tail).symm
      before.trans (middle.trans after.symm)

/-- Retain each newly required proper-tail fold while replacing observed source heads by their actual cell rows. -/
private def comparedRowsObservations {Index Cell : Type} (source : Index → RefinementProgram)
    (cells : Index → List Cell) (program : Cell → RefinementProgram)
    (sourceHeads : Index → CoherentNamed) (cellHeads : Cell → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (cellOriginal : ∀ cell, cellHeads cell = (program cell).output)
    (rowOutputs : Index → CoherentNamed)
    (rowOriginal : ∀ index, rowOutputs index = outputSum ((cells index).map program))
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (rowOutputs index).name) :
    (word : List Index) → OutputSumComparison (word.map source) ((word.flatMap cells).map program)
  | [] => OutputSumComparison.empty
  | index :: remaining =>
      let tails := comparedRowsObservations source cells program sourceHeads cellHeads sourceOriginal cellOriginal
        rowOutputs rowOriginal compare remaining
      let joined := appendObservations program cellHeads cellOriginal (cells index) (remaining.flatMap cells)
        (rowOutputs index) tails.last (rowOriginal index) tails.target_eq
      let first := CoherentNamed.add (sourceHeads index) tails.first
      let relation := (Congruence.coherentAdd_respects (sourceHeads index) (rowOutputs index) tails.first tails.last
        (compare index) tails.equivalent).trans joined.2.val.symm
      OutputSumComparison.ofOutputs first joined.1
        (congrArg₂ CoherentNamed.add (sourceOriginal index) tails.source_eq) joined.2.property relation

/-- Compare a supplied whole source fold to the supplied flattened cell fold through genuine retained row comparisons.

The original signed occurrence word determines every row and cell order.
Both completed whole outputs are adopted exactly. Only missing proper-tail
folds are materialized from the supplied source and cell heads, and the
existing observed append branch retains each original tail. No source,
head-output factory or complete supplied fold is reconstructed.
-/
def outputSum_flatMap_compare_ofObservations {Index Cell : Type} (source : Index → RefinementProgram)
    (cells : Index → List Cell) (program : Cell → RefinementProgram)
    (sourceHeads : Index → CoherentNamed) (cellHeads : Cell → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (cellOriginal : ∀ cell, cellHeads cell = (program cell).output)
    (rowOutputs : Index → CoherentNamed)
    (rowOriginal : ∀ index, rowOutputs index = outputSum ((cells index).map program))
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (rowOutputs index).name)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (lastOriginal : last = outputSum ((word.flatMap cells).map program)) :
    OutputSumComparison (word.map source) ((word.flatMap cells).map program) :=
  match word with
  | [] =>
      have same : first = last := firstOriginal.trans lastOriginal.symm
      let relation := Eq.ndrec (motive := fun value : CoherentNamed =>
          Equivalence.NamedEquivalent first.name value.name)
        (Equivalence.NamedEquivalent.refl first.name) same
      OutputSumComparison.ofOutputs first last firstOriginal lastOriginal relation
  | index :: remaining =>
      let tails := comparedRowsObservations source cells program sourceHeads cellHeads sourceOriginal cellOriginal
        rowOutputs rowOriginal compare remaining
      let grouped := appendComparisonOfObservations program cellHeads cellOriginal (cells index)
        (remaining.flatMap cells) (rowOutputs index) tails.last last (rowOriginal index) tails.target_eq lastOriginal
      have firstView : first = CoherentNamed.add (sourceHeads index) tails.first :=
        firstOriginal.trans (congrArg₂ CoherentNamed.add (sourceOriginal index) tails.source_eq).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent first.name name)
        (Equivalence.NamedEquivalent.refl first.name)
        (congrArg (fun value : CoherentNamed => value.name) firstView)
      let middle := Congruence.coherentAdd_respects (sourceHeads index) (rowOutputs index) tails.first tails.last
        (compare index) tails.equivalent
      OutputSumComparison.ofOutputs first last firstOriginal lastOriginal
        (before.trans (middle.trans grouped.symm))

/-- The flattened observed-row comparison retains both supplied whole output objects exactly. -/
theorem outputSum_flatMap_compare_ofObservations_original {Index Cell : Type} (source : Index → RefinementProgram)
    (cells : Index → List Cell) (program : Cell → RefinementProgram)
    (sourceHeads : Index → CoherentNamed) (cellHeads : Cell → CoherentNamed)
    (sourceOriginal : ∀ index, sourceHeads index = (source index).output)
    (cellOriginal : ∀ cell, cellHeads cell = (program cell).output)
    (rowOutputs : Index → CoherentNamed)
    (rowOriginal : ∀ index, rowOutputs index = outputSum ((cells index).map program))
    (compare : ∀ index, Equivalence.NamedEquivalent (sourceHeads index).name (rowOutputs index).name)
    (word : List Index) (first last : CoherentNamed)
    (firstOriginal : first = outputSum (word.map source))
    (lastOriginal : last = outputSum ((word.flatMap cells).map program)) :
    (outputSum_flatMap_compare_ofObservations source cells program sourceHeads cellHeads sourceOriginal
      cellOriginal rowOutputs rowOriginal compare word first last firstOriginal lastOriginal).first = first ∧
    (outputSum_flatMap_compare_ofObservations source cells program sourceHeads cellHeads sourceOriginal
      cellOriginal rowOutputs rowOriginal compare word first last firstOriginal lastOriginal).last = last := by
  cases word <;> exact ⟨Eq.trans rfl rfl, Eq.trans rfl rfl⟩

end ObservedRows

namespace OutputSumComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- A missing joined fold reads supplied cached entry heads over its same already completed original tail. -/
theorem foldHeads_original {Cell : Type} (program : Cell → RefinementProgram)
    (heads : Cell → CoherentNamed) (original : ∀ cell, heads cell = (program cell).output)
    (right : List Cell) (tail : CoherentNamed) (tailOriginal : tail = outputSum (right.map program)) :
    ∀ left : List Cell,
      left.foldr (fun cell total => CoherentNamed.add (heads cell) total) tail =
        outputSum ((left ++ right).map program) := by
  intro left
  induction left with
  | nil => exact tailOriginal
  | cons cell remaining induction =>
      exact congrArg₂ CoherentNamed.add (original cell) induction

/-- Original cached programme-head readbacks identify each ordered head fold. -/
theorem headWord_original {Cell : Type} (program : Cell → RefinementProgram)
    (heads : Cell → CoherentNamed) (original : ∀ cell, heads cell = (program cell).output) :
    ∀ word : List Cell, Coherent.Additive.Sum.sumList (word.map heads) = outputSum (word.map program)
  | [] => rfl
  | cell :: remaining => congrArg₂ CoherentNamed.add (original cell)
      (headWord_original program heads original remaining)

/-- Read each complete original row through its exact head-word equations without rebuilding any operand. -/
private def headRows {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceProgram : SourceCell → RefinementProgram) (targetProgram : TargetCell → RefinementProgram)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
    (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
    (rows : DependentVector (fun index : Fin count =>
      OutputSumComparison ((source index).map sourceProgram) ((target index).map targetProgram))) :
    DependentVector (fun index : Fin count => Coherent.Additive.Sum.OutputComparison
      ((source index).map sourceHeads) ((target index).map targetHeads)) :=
  DependentVector.ofFn fun index =>
    let kept := rows.get index
    ⟨kept.first, kept.last, kept.equivalent,
      kept.source_eq.trans (headWord_original sourceProgram sourceHeads sourceOriginal (source index)).symm,
      kept.target_eq.trans (headWord_original targetProgram targetHeads targetOriginal (target index)).symm⟩

/-- Flatten original compared rows while adopting both supplied whole outputs and every saved entry head.

The original occurrence word determines each source and target cell order.
Each row retains its complete comparison and programme folds. The supplied
whole operands are never reconstructed: only genuinely missing proper-tail
folds are materialized, and the final row adopts its complete saved tuple.
The existing observed append controllers compare both supplied wholes;
callbacks read the given heads without preparing programmes or observers.
-/
def flatMap_ofObservations {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceProgram : SourceCell → RefinementProgram) (targetProgram : TargetCell → RefinementProgram)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
    (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
    (rows : DependentVector (fun index : Fin count =>
      OutputSumComparison ((source index).map sourceProgram) ((target index).map targetProgram)))
    (word : List (Fin count)) (first last : CoherentNamed)
    (firstOriginal : first = outputSum ((word.flatMap fun index => source index).map sourceProgram))
    (lastOriginal : last = outputSum ((word.flatMap fun index => target index).map targetProgram)) :
    OutputSumComparison ((word.flatMap fun index => source index).map sourceProgram)
      ((word.flatMap fun index => target index).map targetProgram) :=
  let compared := Coherent.Additive.Sum.flatMap_ofObservations source target sourceHeads targetHeads
    (headRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows)
    word first last
    (firstOriginal.trans (headWord_original sourceProgram sourceHeads sourceOriginal _).symm)
    (lastOriginal.trans (headWord_original targetProgram targetHeads targetOriginal _).symm)
  ofOutputs compared.first compared.last
    (compared.source_eq.trans (headWord_original sourceProgram sourceHeads sourceOriginal _))
    (compared.target_eq.trans (headWord_original targetProgram targetHeads targetOriginal _)) compared.comparison

/-- The flattening constructor retains both supplied complete original whole-output operands literally. -/
theorem flatMap_ofObservations_original {count : Nat} {SourceCell TargetCell : Type}
    (source : VectorData (List SourceCell) count) (target : VectorData (List TargetCell) count)
    (sourceProgram : SourceCell → RefinementProgram) (targetProgram : TargetCell → RefinementProgram)
    (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
    (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
    (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
    (rows : DependentVector (fun index : Fin count =>
      OutputSumComparison ((source index).map sourceProgram) ((target index).map targetProgram)))
    (word : List (Fin count)) (first last : CoherentNamed)
    (firstOriginal : first = outputSum ((word.flatMap fun index => source index).map sourceProgram))
    (lastOriginal : last = outputSum ((word.flatMap fun index => target index).map targetProgram)) :
    (flatMap_ofObservations source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal
      targetOriginal rows word first last firstOriginal lastOriginal).first = first ∧
    (flatMap_ofObservations source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal
      targetOriginal rows word first last firstOriginal lastOriginal).last = last := by
  exact Coherent.Additive.Sum.flatMap_ofObservations_original source target sourceHeads targetHeads
    (headRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows)
    word first last
    (firstOriginal.trans (headWord_original sourceProgram sourceHeads sourceOriginal _).symm)
    (lastOriginal.trans (headWord_original targetProgram targetHeads targetOriginal _).symm)

end OutputSumComparison

section ObservedWholeWords

/-- The retained observed fold reads the original ordered program samples at the same stage.

The supplied head observations, geometric fold and original word are
read directly; no observation, program or fold is reconstructed.
-/
theorem observedFold_sample {Index : Type}
    (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (observations : ∀ index, (sourcePrograms index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) positions) (depth : Nat) :
    fold.geometric.sample depth = gaussianSum (word.map fun actual => (actual.model depth).integralSample) := by
  have folded := Sum.geometricList_sample (positions.map fun index => (observations index).geometric) depth
  have composed := Map.map_map (fun actual : GeometricApproximation => actual.sample depth)
    (fun index => (observations index).geometric) positions
  have rows := Map.map_congr_left
    (function := fun index : Index => (observations index).geometric.sample depth)
    (other := fun index => ((sourcePrograms index).model depth).integralSample)
    (values := positions) (fun index _member =>
      congrArg (fun actual : GeometricApproximation => actual.sample depth) (observations index).geometric_original)
  have composedPrograms := Map.map_map
    (fun actual : RefinementProgram => (actual.model depth).integralSample) sourcePrograms positions
  have order := congrArg (fun values : List RefinementProgram =>
    values.map fun actual => (actual.model depth).integralSample) wordOriginal
  exact (congrArg (fun actual : GeometricApproximation => actual.sample depth) fold.geometric_eq).trans
    (folded.trans (congrArg gaussianSum (composed.trans (rows.trans (composedPrograms.symm.trans order)))))

/-- Actual programme sample bounds transport to the same supplied whole observation and retained ordered fold.

Each programme retains its original observation. The saved fold's genuine
geometric-list equation identifies the same ordered finite samples without
constructing another head, geometric stream or comparison controller.
-/
theorem whole_word_observedFold_sample_le (wholeProgram : RefinementProgram) {Index : Type}
    (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (whole : wholeProgram.Observation) (observations : ∀ index, (sourcePrograms index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) positions)
    (payment : Rational)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    ∀ depth, normSq (whole.geometric.sample depth - fold.geometric.sample depth) ≤ quarterRadius payment depth := by
  have wholeSample (depth : Nat) :
      whole.geometric.sample depth = (wholeProgram.model depth).integralSample :=
    congrArg (fun actual : GeometricApproximation => actual.sample depth) whole.geometric_original
  intro depth
  rewrite [wholeSample depth, observedFold_sample sourcePrograms positions word wordOriginal observations fold depth]
  exact samples depth

/-- Complete a whole-to-word comparison using the exact supplied observation and saved fold controller.

The original model-sample bound pays only the missing geometric comparison.
The outer factors remain whole.comparison and the supplied fold relation,
with their original choosing, payment and readback operations. No fold or
observation factory, desired output relation or count identity is an input.
-/
def whole_word_output_equivalent_ofObservedFold (wholeProgram : RefinementProgram) {Index : Type}
    (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (whole : wholeProgram.Observation) (observations : ∀ index, (sourcePrograms index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) positions)
    (payment : Rational)
    (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    NamedEquivalent whole.output.name fold.value.name :=
  whole.comparison.trans
    ((Comparison.geometricNamed_equivalent_of_samples_close whole.geometric fold.geometric payment nonnegative
      (whole_word_observedFold_sample_le wholeProgram sourcePrograms positions word wordOriginal
        whole observations fold payment samples)).trans fold.relation.symm)

/-- The supplied-cache completion preserves its exact three-factor controller and both retained outer values. -/
theorem whole_word_output_equivalent_ofObservedFold_original (wholeProgram : RefinementProgram) {Index : Type}
    (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (word : List RefinementProgram) (wordOriginal : positions.map sourcePrograms = word)
    (whole : wholeProgram.Observation) (observations : ∀ index, (sourcePrograms index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) positions)
    (payment : Rational)
    (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq ((wholeProgram.model depth).integralSample -
      gaussianSum (word.map fun actual => (actual.model depth).integralSample)) ≤ quarterRadius payment depth) :
    whole_word_output_equivalent_ofObservedFold wholeProgram sourcePrograms positions word wordOriginal
      whole observations fold payment nonnegative samples =
      whole.comparison.trans
        ((Comparison.geometricNamed_equivalent_of_samples_close whole.geometric fold.geometric payment nonnegative
          (whole_word_observedFold_sample_le wholeProgram sourcePrograms positions word wordOriginal
            whole observations fold payment samples)).trans fold.relation.symm) := by rfl

end ObservedWholeWords

section ObservedWordReadbacks

/-- Original programme geometric sums are exactly the ordered sum of their retained programme views. -/
theorem geometricSum_eq_geometricList : ∀ programs : List RefinementProgram,
    geometricSum programs = Sum.geometricList (programs.map fun program => program.geometric)
  | [] => Sum.geometricList_nil.symm
  | program :: remaining => by
      change program.geometric.add (geometricSum remaining) = _
      exact (congrArg (GeometricApproximation.add program.geometric)
        (geometricSum_eq_geometricList remaining)).trans (Sum.geometricList_cons _ _).symm

/-- A supplied programme-observation fold keeps the exact ordered original programme-output word. -/
theorem observedFold_output {Index : Type} (programs : Index → RefinementProgram)
    (observations : ∀ index, (programs index).Observation) (word : List Index)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) word) :
    fold.value = outputSum (word.map programs) := by
  have heads := Map.map_congr_left
    (function := fun index => (observations index).output) (other := fun index => (programs index).output)
    (values := word) (fun index _member => (observations index).output_original)
  have mapped := Map.map_map (fun program : RefinementProgram => program.output) programs word
  exact fold.value_eq.trans
    ((congrArg Sum.sumList (heads.trans mapped.symm)).trans (outputSum_eq_sumList _).symm)

/-- The same saved observation fold keeps the complete geometric sum of its original programme word. -/
theorem observedFold_geometric {Index : Type} (programs : Index → RefinementProgram)
    (observations : ∀ index, (programs index).Observation) (word : List Index)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) word) :
    fold.geometric = geometricSum (word.map programs) := by
  have fields : ∀ items : List Index,
      Sum.geometricList (items.map fun index => (observations index).geometric) =
        geometricSum (items.map programs) := by
    intro items
    induction items with
    | nil => exact Sum.geometricList_nil
    | cons index remaining induction =>
        change Sum.geometricList ((observations index).geometric ::
          (remaining.map fun entry => (observations entry).geometric)) =
            (programs index).geometric.add (geometricSum (remaining.map programs))
        exact (Sum.geometricList_cons _ _).trans
          (congrArg₂ GeometricApproximation.add (observations index).geometric_original induction)
  exact fold.geometric_eq.trans (fields word)

end ObservedWordReadbacks

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

end
