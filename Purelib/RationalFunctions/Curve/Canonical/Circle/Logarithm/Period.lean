module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.Approximation.Gaussian.Process.Imaginary.Positive
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.CCL.Encoding.Cylinder.Regular
import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Operational separation of the retained circle source period

The same twelve ordered original source programs have a uniform finite
imaginary lower bound. Their existing geometric source-bank comparison
transports a positive enclosure to the original operational increment;
no geometric winding or completed integral supplies that separation.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period

open Purelib.Approximation.Matrix.Operational

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Process.Imaginary.Positive.Basic (PositiveEnclosure)
open Purelib.Approximation.Rational.Geometric
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Curves.Hyperelliptic.Periods

/-- The twelve original circle programs have purely imaginary samples of height between `47/8` and `13/2`.

Each quarter uses the same three reduced imaginary inputs. Their rational Horner tails bound both
endpoints uniformly, including depth zero. -/
theorem unitLoop_sample_range (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs) (depth : Nat) :
    let z := (RefinementProgram.geometricSum programs).sample depth
    z.re = 0 ∧ 47 / 8 ≤ z.im ∧ z.im ≤ 13 / 2 := by
  let height := fun y : Rational => (Local.Horner.Sample.sample ⟨0, y⟩ depth).im
  have realZero (y : Rational) : (Local.Horner.Sample.sample ⟨0, y⟩ depth).re = 0 :=
    congrArg Gaussian.Basic.re (Local.Horner.Sample.sample_imaginary y depth)
  have samples := unitLoop_samples seed depth
  rewrite [← retained] at samples
  have coordinates : (RefinementProgram.geometricSum programs).sample depth =
      (⟨0, 4 * (height (1 / 3) + (height (3 / 11) + height (1 / 5)))⟩ : Canonical) := by
    rw [RefinementProgram.geometricSum_sample_eq_gaussianSum, samples, Norm.Sum.Basic.gaussianSum_append,
      Norm.Sum.Basic.gaussianSum_append, Norm.Sum.Basic.gaussianSum_append]
    apply Gaussian.Basic.ext <;>
      simp only [Norm.Sum.Basic.gaussianSum, Gaussian.Basic.add_re, Gaussian.Basic.zero_re,
        Gaussian.Basic.add_im, Gaussian.Basic.zero_im, realZero, height] <;> ring1
  dsimp only
  rw [coordinates]
  have first := Local.Horner.Sample.sample_imaginary_bounds (y := 1 / 3) (by decide) (by decide) depth
  have second := Local.Horner.Sample.sample_imaginary_bounds (y := 3 / 11) (by decide) (by decide) depth
  have third := Local.Horner.Sample.sample_imaginary_bounds (y := 1 / 5) (by decide) (by decide) depth
  have four : (0 : Rational) ≤ 4 := by decide
  let lower := fun y : Rational => 2 * y * (1 - y * y)
  have endpoint : (47 / 8 : Rational) ≤ 4 * (lower (1 / 3) + (lower (3 / 11) + lower (1 / 5))) := by decide +kernel
  have upper : 4 * (2 * (1 / 3 : Rational) + (2 * (3 / 11) + 2 * (1 / 5))) ≤ 13 / 2 := by decide +kernel
  exact ⟨rfl, endpoint.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add first.1 (add_le_add second.1 third.1)) four),
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add first.2 (add_le_add second.2 third.2)) four).trans upper⟩

/-- Every finite sample of the original twelve-program circle source bank has imaginary coordinate at least three. -/
theorem unitLoop_sample_im (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs) (depth : Nat) :
    (3 : Rational) ≤ ((RefinementProgram.geometricSum programs).sample depth).im :=
  (by decide +kernel : (3 : Rational) ≤ 47 / 8).trans (unitLoop_sample_range seed programs retained depth).2.1

open _root_.Purelib.Data.CCL.Encoding.Cylinder (CompletedProjectivePrefixCertificate)
open _root_.Purelib.Data.CCL.Encoding.Cylinder.Projective (ProjectiveRealizes)
open _root_.Purelib.Geometry.Projective

/-- The first canonical block shared by the entire retained circle-period enclosure. -/
@[expose] def periodBlock : Data.CCL.Encoding.Block := ⟨.regular, 5, .southWest⟩

private abbrev scale := Power.natPow Gaussian.Basic.Canonical.gamma 5

/-- Every valid realization with the period block first has imaginary coordinate at least four. -/
theorem periodBlock_im {suffix : List Data.CCL.Encoding.Block} {point : Line.GaussianLine}
    (realizes : ProjectiveRealizes (periodBlock :: suffix) point) :
    point.q ≠ 0 ∧ 4 ≤ (Line.Gaussian.Proj.affineReading point).im := by
  obtain ⟨v, _, holds, finite, reading⟩ := realizes.regular_head
  change v.re ≤ -1 / 2 ∧ v.im ≤ -1 / 2 at holds
  have h := Arithmetic.neg_le_neg_direct (add_le_add holds.1 holds.2)
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 4)
  refine ⟨finite, ?_⟩
  rw [reading]
  change 4 ≤ (scale * v).im
  rw [show scale = (⟨-4, -4⟩ : Canonical) by decide +kernel, Gaussian.Basic.mul_im]
  exact (by decide +kernel : (4 : Rational) ≤ 4 * -(-1 / 2 + -1 / 2)).trans
    (bound.trans_eq (by ring1))

/-- Realize the period block throughout its rational rectangle, including every possible source-ball reading. -/
def periodBlockCertificate (z : Canonical) (left : -(1 / 8 : Rational) ≤ z.re)
    (right : z.re ≤ 1 / 8) (bottom : 23 / 4 ≤ z.im) (top : z.im ≤ 27 / 4) :
    {cert : CompletedProjectivePrefixCertificate // cert.blocks = [periodBlock] ∧
      cert.witness.Equivalent (Line.Proj.affine z)} := by
  let v := scale⁻¹ * z
  have reconstruct : scale * v = z := by
    dsimp only [v]
    rw [← Gaussian.Basic.mul_assoc, Gaussian.Basic.Canonical.mul_inv_cancel scale (by decide +kernel),
      Gaussian.Basic.one_mul]
  have eighth : (0 : Rational) ≤ 1 / 8 := by decide
  have imagNN := (by decide : (0 : Rational) ≤ 23 / 4).trans bottom
  have imLower := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 23 / 4) bottom 2
  have imUpper := Arithmetic.pow_le_pow_direct imagNN top 2
  have reUpper := Rat.Bounds.Square.sq_le_sq_of_bounds left right
  have reNN := Arithmetic.sq_nonneg_direct z.re
  have lower : 32 ≤ Gaussian.Norm.Basic.normSq z :=
    (by decide +kernel : (32 : Rational) ≤ 0 + (23 / 4) ^ 2).trans (add_le_add reNN imLower)
  have upper : Gaussian.Norm.Basic.normSq z ≤ 64 :=
    (add_le_add reUpper imUpper).trans (by decide +kernel)
  have norm : Gaussian.Basic.Canonical.normSq v = (1 / 32 : Rational) * Gaussian.Norm.Basic.normSq z := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_mul]
    exact congrArg (fun q => q * Gaussian.Norm.Basic.normSq z)
      (by decide +kernel : Gaussian.Norm.Basic.normSq scale⁻¹ = 1 / 32)
  have nn : (0 : Rational) ≤ 1 / 32 := by decide +kernel
  have band : Data.ComplexContinuedFraction.Encoding.Sector.Band v := by
    unfold Data.ComplexContinuedFraction.Encoding.Sector.Band
    rw [norm]
    exact ⟨(by decide +kernel : (1 : Rational) ≤ 1 / 32 * 32).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lower nn),
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper nn).trans (by decide +kernel)⟩
  have sum : 4 ≤ z.re + z.im :=
    (by decide : (4 : Rational) ≤ -(1 / 8) + 23 / 4).trans (add_le_add left bottom)
  have difference : 4 ≤ -z.re + z.im :=
    (by decide : (4 : Rational) ≤ -(1 / 8) + 23 / 4).trans (add_le_add (Arithmetic.neg_le_neg_direct right) bottom)
  have cutoff (a : Rational) (h : 4 ≤ a) : -((1 / 8) * a) ≤ -1 / 2 :=
    (Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct h eighth)).trans_eq (by decide)
  have sw : Data.ComplexContinuedFraction.Encoding.Sector.southWest.Holds v := by
    change v.re ≤ -1 / 2 ∧ v.im ≤ -1 / 2
    dsimp only [v]
    rw [show scale⁻¹ = (⟨-(1 / 8), 1 / 8⟩ : Canonical) by decide +kernel, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    exact ⟨(by ring1 : -(1 / 8) * z.re - 1 / 8 * z.im = -((1 / 8) * (z.re + z.im))).trans_le (cutoff _ sum),
      (by ring1 : -(1 / 8) * z.im + 1 / 8 * z.re = -((1 / 8) * (-z.re + z.im))).trans_le (cutoff _ difference)⟩
  let cert := CompletedProjectivePrefixCertificate.ofRegular 5 .southWest v band sw
  exact ⟨cert.val, cert.property.1, reconstruct ▸ cert.property.2⟩

/-- Every reading in a sufficiently fine original source ball realizes the very same completed period block.

The returned certificate reconstructs the supplied reading. Its block is independent of the seed,
source representative, program depth, and chosen point of the ball. -/
def sourcePrefix (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs)
    (depth : Nat) (accurate : quarterRadius source.errorScale depth ≤ (1 / 8 : Rational) ^ 2)
    (z : Canonical) (inside : Norm.Basic.normSq (z - source.sample depth) ≤ quarterRadius source.errorScale depth) :
    {cert : CompletedProjectivePrefixCertificate // cert.blocks = [periodBlock] ∧
      cert.witness.Equivalent (Line.Proj.affine z)} := by
  have center : (source.sample depth).re = 0 ∧ 47 / 8 ≤ (source.sample depth).im ∧
      (source.sample depth).im ≤ 13 / 2 := source_eq.symm ▸ unitLoop_sample_range seed programs retained depth
  have bounds := Norm.Bounds.coordinate_bounds_of_normSq_le (r := (1 / 8 : Rational)) (by decide)
    (inside.trans accurate)
  rw [Gaussian.Basic.sub_re, center.1, show z.re - 0 = z.re by ring1, Gaussian.Basic.sub_im] at bounds
  apply periodBlockCertificate z bounds.1 bounds.2.1
  · have lower := add_le_add center.2.1 bounds.2.2.1
    exact (by decide +kernel : (23 / 4 : Rational) ≤ 47 / 8 + -(1 / 8)).trans (lower.trans_eq (by ring1))
  · have upper := add_le_add center.2.2 bounds.2.2.2
    exact (by ring1 : z.im = (source.sample depth).im + (z.im - (source.sample depth).im)).trans_le
      (upper.trans (by decide +kernel))

/-- One saved stage at which all subsequent source balls share the first completed circle-period block. -/
structure SourcePrefix (source : GeometricApproximation) (current : Nat) where
  /-- The first stage selected from the caller's current source stage. -/
  stage : Nat
  /-- The acquisition preserves the caller's stage floor. -/
  advances : current ≤ stage
  /-- Every later ball reading has a certificate for the same block, with its own homogeneous witness. -/
  read : ∀ {later}, stage ≤ later → (z : Canonical) →
    Norm.Basic.normSq (z - source.sample later) ≤ quarterRadius source.errorScale later →
    {cert : CompletedProjectivePrefixCertificate // cert.blocks = [periodBlock] ∧
      cert.witness.Equivalent (Line.Proj.affine z)}

constructive_injectivity SourcePrefix

/-- Acquire the period block once, paying the boundary gap for every subsequent source ball. -/
def requestSourcePrefix (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs)
    (current : Nat) : SourcePrefix source current := by
  let target := (1 / 8 : Rational) ^ 2
  let stage := Search.firstQuarterBelow source.errorScale current target
  have paid := Search.firstQuarterBelow_accurate source.errorScale source.errorScale_nonneg current target (by decide)
  exact ⟨stage, Search.firstQuarterBelow_ge _ _ _, fun {later} ordered z inside =>
    sourcePrefix seed programs retained source source_eq later
      ((quarterRadius_antitone source.errorScale_nonneg ordered).trans paid.le) z inside⟩

/-- Read the certified lower bound of four on any later source ball without acquiring the block again. -/
@[expose] def SourcePrefix.positiveAt {source : GeometricApproximation} {current : Nat}
    (saved : SourcePrefix source current) (later : Nat) (ordered : saved.stage ≤ later) :
    PositiveEnclosure (Named.geometricNamed source) where
  state := later
  lower := 4
  positive := by decide
  inside_lower := by
    intro value inside
    let cert := saved.read ordered value inside
    have realizes : ProjectiveRealizes [periodBlock] cert.val.witness :=
      Eq.mp (congrArg (fun bs => ProjectiveRealizes bs cert.val.witness) cert.property.1) cert.val.witnessRealizes
    have height := periodBlock_im realizes
    exact Line.Gaussian.Proj.affineReading_eq_of_equivalent height.1 cert.property.2 ▸ height.2

/-- The first paid source ball has imaginary coordinate at least four throughout its period block. -/
@[expose] def positiveEnclosure (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs) :
    PositiveEnclosure (Named.geometricNamed source) :=
  let saved := requestSourcePrefix seed programs retained source source_eq 0
  saved.positiveAt saved.stage (Nat.le_refl _)

/-- The same original ordered source-bank output is operationally nonzero.

The source-bank output comparison and the retained positive enclosure are
both derived from the supplied original program and geometric caches.
-/
theorem output_not_isZero (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs) :
    ¬ Equivalence.Zero.IsZero (RefinementProgram.outputSum programs) := by
  have positive := positiveEnclosure seed programs retained source source_eq
  have agreement := RefinementProgram.outputSum_equivalent_geometricSum programs
  rewrite [← source_eq] at agreement
  exact fun zero => positive.not_isZero ((Equivalence.Zero.isZero_respects agreement).mp zero)

/-- The original retained circle primitive-path increment is operationally nonzero. -/
theorem integralSum_not_isZero (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum path.programs) :
    ¬ Equivalence.Zero.IsZero path.integralSum := by
  rewrite [path.integralSum_eq_outputSum]
  exact output_not_isZero seed path.programs retained source source_eq

/-- Signed multiples of the same retained circle source increment have unique integer coefficients.

The finite source FTC identifies the original path increment with its
ordered output bank. Actual signed-bank model samples provide separation;
no exponential-unit or geometric-winding claim selects the coefficient.
-/
theorem intMultiple_injective (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (first second : Int)
    (equivalent : Equivalence.NamedEquivalent
      (Multiple.intMultiple first path.integralSum).name
      (Multiple.intMultiple second path.integralSum).name) : first = second := by
  rewrite [path.integralSum_eq_outputSum] at equivalent
  exact RefinementProgram.signedCopies_injective path.programs 3 (by decide)
    (unitLoop_sample_im seed path.programs retained) first second
    ((RefinementProgram.outputSum_signedCopies path.programs first).trans
      (equivalent.trans (RefinementProgram.outputSum_signedCopies path.programs second).symm))

/-- A signed multiple of the retained circle source increment is operationally zero exactly at integer zero. -/
theorem intMultiple_isZero_iff (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (count : Int) :
    Equivalence.Zero.IsZero (Multiple.intMultiple count path.integralSum) ↔ count = 0 := by
  rewrite [path.integralSum_eq_outputSum]
  exact (Equivalence.Zero.isZero_respects (RefinementProgram.outputSum_signedCopies path.programs count)).symm.trans
    (RefinementProgram.signedCopies_isZero_iff path.programs 3 (by decide)
      (unitLoop_sample_im seed path.programs retained) count)

/-- Decide operational zero for this exact signed family by the retained integer alone.

The success and nonzero branches use the original source separation laws;
execution performs integer equality and never evaluates a source program.
-/
@[expose] def intMultipleZeroDecidable
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (count : Int) :
    Decidable (Equivalence.Zero.IsZero (Multiple.intMultiple count path.integralSum)) :=
  if zero : count = 0 then
    .isTrue ((intMultiple_isZero_iff seed terminal path retained count).mpr zero)
  else
    .isFalse (fun identity => zero ((intMultiple_isZero_iff seed terminal path retained count).mp identity))

section

variable (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
  (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
  (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
  (retained : path.programs = (unitLoop seed).2.programs)

include retained

/-- A supplied source-derived period reading vanishes exactly at its retained integer zero.

The original channel and canonical source path remain the two comparison
owners. This law consumes an already proved operational reading; it does
not construct a period classification for an arbitrary channel.
-/
theorem isZero_iff_of_reading (value : CoherentNamed) (count : Int)
    (reading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple count path.integralSum).name) :
    Equivalence.Zero.IsZero value ↔ count = 0 :=
  (Equivalence.Zero.isZero_respects reading).trans
    (intMultiple_isZero_iff seed terminal path retained count)

/-- Two source-derived readings of the same original channel have identical signed period coefficients.

Both operational comparisons are supplied explicitly. Separation concerns
the actual retained canonical source increment, with no exponential or
universal path-classification premise.
-/
theorem coefficient_unique_of_readings (value : CoherentNamed) (first second : Int)
    (firstReading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple first path.integralSum).name)
    (secondReading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple second path.integralSum).name) : first = second :=
  intMultiple_injective seed terminal path retained first second (firstReading.symm.trans secondReading)

/-- An already classified original directed difference identifies its outputs exactly at coefficient zero.

The forward direction uses the original operational difference-of-equals
law; the reverse direction uses its original cancellation law. The source
comparison, original output owners and sign are retained throughout.
-/
theorem equivalent_iff_of_reading (source target : CoherentNamed) (count : Int)
    (reading : Equivalence.NamedEquivalent (Name.Coherent.Difference.difference source target).name
      (Multiple.intMultiple count path.integralSum).name) :
    Nonempty (Equivalence.NamedEquivalent target.name source.name) ↔ count = 0 := by
  constructor
  · intro ⟨same⟩
    exact (isZero_iff_of_reading seed terminal path retained _ count reading).mp
      ⟨Name.Coherent.Difference.difference_zero_of_equivalent source target same⟩
  · intro zero
    cases zero
    exact ⟨Name.Coherent.Difference.equivalent_of_difference_zero source target reading⟩

end

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period

end
