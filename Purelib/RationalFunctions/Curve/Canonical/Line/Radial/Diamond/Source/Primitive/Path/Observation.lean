module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Additive
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Topology.Chain.PathBoundary
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence
import Purelib.Approximation.Rational.Budget.Quotient
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-!
# Requested normalization of the same original open-word source

The actual source and both endpoint channels retain their original owners.
One genuine paid period preparation is shared by all three ordinary cached
quotients. Their residual uses exactly the independently scanned original
count, with finite operational comparison derived from the true source
estimate rather than an integer selected by division.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division.Prepared renaming Quotient → PreparedQuotient
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

/-- Three original cached quotients share one actual paid denominator and one retained affine reading.

This reducible view contains only existing preparations, quotient owners,
coherent names and their operational comparison. The original factor is an
index; the construction neither creates a replacement producer nor infers
an integer from any numerical observation.
-/
abbrev Normalized (numerator firstNumerator lastNumerator channel : CoherentNamed) (factor : Canonical) :=
  (denominator : Division.Prepared channel) ×
  (value : PreparedQuotient numerator channel) ×
  (first : PreparedQuotient firstNumerator channel) ×
  (last : PreparedQuotient lastNumerator channel) ×
  (reading : CoherentNamed) ×
    { _comparison : NamedEquivalent value.output.name reading.name //
      value.prepared = denominator ∧ first.prepared = denominator ∧ last.prepared = denominator ∧
        reading = CoherentNamed.add (Coherent.Additive.subtractName last.output first.output)
          (CoherentNamed.Coherence.exact factor) }

namespace Normalized

variable {numerator firstNumerator lastNumerator channel : CoherentNamed} {factor : Canonical}

/-- Read the same original paid period preparation shared by all three actual quotients. -/
@[expose] def denominator (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    Division.Prepared channel := actual.1

/-- Read the retained original physical-source quotient. -/
@[expose] def source (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    PreparedQuotient numerator channel := actual.2.1

/-- Read the retained original initial-endpoint quotient. -/
@[expose] def initial (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    PreparedQuotient firstNumerator channel := actual.2.2.1

/-- Read the retained original terminal-endpoint quotient. -/
@[expose] def terminal (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    PreparedQuotient lastNumerator channel := actual.2.2.2.1

/-- Read the same actual endpoint residual and exact original factor channel. -/
@[expose] def reading (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    CoherentNamed := actual.2.2.2.2.1

/-- The actual retained source quotient realizes its same retained affine residual. -/
def equivalent (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    NamedEquivalent actual.source.output.name actual.reading.name := actual.2.2.2.2.2.val

/-- Every original quotient retains the same stored paid period preparation. -/
theorem shared (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    actual.source.prepared = actual.denominator ∧ actual.initial.prepared = actual.denominator ∧
      actual.terminal.prepared = actual.denominator :=
  ⟨actual.2.2.2.2.2.property.1, actual.2.2.2.2.2.property.2.1, actual.2.2.2.2.2.property.2.2.1⟩

/-- The exact original factor is the retained scalar term in the actual normalized residual. -/
theorem reading_eq (actual : Normalized numerator firstNumerator lastNumerator channel factor) :
    actual.reading = CoherentNamed.add (Coherent.Additive.subtractName actual.terminal.output actual.initial.output)
      (CoherentNamed.Coherence.exact factor) := actual.2.2.2.2.2.property.2.2.2

/-- Adopt three original quotient caches and derive their normalized open endpoint reading.

The actual shared denominator retains its paid whole-ball apartness. Each
supplied quotient keeps its complete original numerator/process/output
owner. The genuine numerator reading supplies the independently computed
signed count; finite affine cancellation derives the residual, without
repeating division, period preparation or any source comparison.
-/
def ofQuotients (denominator : Division.Prepared channel)
    (value : PreparedQuotient numerator channel)
    (first : PreparedQuotient firstNumerator channel)
    (last : PreparedQuotient lastNumerator channel)
    (sourceOriginal : value.prepared = denominator) (initialOriginal : first.prepared = denominator)
    (terminalOriginal : last.prepared = denominator) (count : Int)
    (numerators : Endpoint.Reading numerator firstNumerator lastNumerator channel count)
    (reading : CoherentNamed) (readingOriginal : reading = CoherentNamed.add
      (Coherent.Additive.subtractName last.output first.output) (CoherentNamed.Coherence.exact (count : Canonical))) :
    Normalized numerator firstNumerator lastNumerator channel (count : Canonical) :=
  let compared := PreparedQuotient.affine value first last (count : Canonical)
    numerators reading readingOriginal
  ⟨denominator, value, first, last, reading,
    ⟨compared, sourceOriginal, initialOriginal, terminalOriginal, readingOriginal⟩⟩

/-- The adopter preserves its complete original constructor branch and actual affine comparison value. -/
private theorem ofQuotients_original_proof (denominator : Division.Prepared channel)
    (value : PreparedQuotient numerator channel)
    (first : PreparedQuotient firstNumerator channel)
    (last : PreparedQuotient lastNumerator channel)
    (sourceOriginal : value.prepared = denominator) (initialOriginal : first.prepared = denominator)
    (terminalOriginal : last.prepared = denominator) (count : Int)
    (numerators : Endpoint.Reading numerator firstNumerator lastNumerator channel count)
    (reading : CoherentNamed) (readingOriginal : reading = CoherentNamed.add
      (Coherent.Additive.subtractName last.output first.output) (CoherentNamed.Coherence.exact (count : Canonical))) :
    ofQuotients denominator value first last sourceOriginal initialOriginal terminalOriginal
      count numerators reading readingOriginal =
      ⟨denominator, value, first, last, reading,
        ⟨PreparedQuotient.affine value first last (count : Canonical) numerators reading readingOriginal,
          sourceOriginal, initialOriginal, terminalOriginal, readingOriginal⟩⟩ := rfl

/-- The complete adopted normalization retains its original caches, proofs and derived affine controller. -/
theorem ofQuotients_original (denominator : Division.Prepared channel)
    (value : PreparedQuotient numerator channel)
    (first : PreparedQuotient firstNumerator channel)
    (last : PreparedQuotient lastNumerator channel)
    (sourceOriginal : value.prepared = denominator) (initialOriginal : first.prepared = denominator)
    (terminalOriginal : last.prepared = denominator) (count : Int)
    (numerators : Endpoint.Reading numerator firstNumerator lastNumerator channel count)
    (reading : CoherentNamed) (readingOriginal : reading = CoherentNamed.add
      (Coherent.Additive.subtractName last.output first.output) (CoherentNamed.Coherence.exact (count : Canonical))) :
    ofQuotients denominator value first last sourceOriginal initialOriginal terminalOriginal
      count numerators reading readingOriginal =
      ⟨denominator, value, first, last, reading,
        ⟨PreparedQuotient.affine value first last (count : Canonical) numerators reading readingOriginal,
          sourceOriginal, initialOriginal, terminalOriginal, readingOriginal⟩⟩ :=
  ofQuotients_original_proof denominator value first last sourceOriginal initialOriginal terminalOriginal
    count numerators reading readingOriginal

/-- Internal projection proof for the five complete supplied normalization caches. -/
private theorem ofQuotients_readback_proof (denominator : Division.Prepared channel)
    (value : PreparedQuotient numerator channel)
    (first : PreparedQuotient firstNumerator channel)
    (last : PreparedQuotient lastNumerator channel)
    (sourceOriginal : value.prepared = denominator) (initialOriginal : first.prepared = denominator)
    (terminalOriginal : last.prepared = denominator) (count : Int)
    (numerators : Endpoint.Reading numerator firstNumerator lastNumerator channel count)
    (reading : CoherentNamed) (readingOriginal : reading = CoherentNamed.add
      (Coherent.Additive.subtractName last.output first.output) (CoherentNamed.Coherence.exact (count : Canonical))) :
    let actual := ofQuotients denominator value first last sourceOriginal initialOriginal terminalOriginal
      count numerators reading readingOriginal
    actual.denominator = denominator ∧ actual.source = value ∧ actual.initial = first ∧
      actual.terminal = last ∧ actual.reading = reading := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Read all five complete original caches without rerunning their factories or the affine comparison. -/
theorem ofQuotients_readback (denominator : Division.Prepared channel)
    (value : PreparedQuotient numerator channel)
    (first : PreparedQuotient firstNumerator channel)
    (last : PreparedQuotient lastNumerator channel)
    (sourceOriginal : value.prepared = denominator) (initialOriginal : first.prepared = denominator)
    (terminalOriginal : last.prepared = denominator) (count : Int)
    (numerators : Endpoint.Reading numerator firstNumerator lastNumerator channel count)
    (reading : CoherentNamed) (readingOriginal : reading = CoherentNamed.add
      (Coherent.Additive.subtractName last.output first.output) (CoherentNamed.Coherence.exact (count : Canonical))) :
    let actual := ofQuotients denominator value first last sourceOriginal initialOriginal terminalOriginal
      count numerators reading readingOriginal
    actual.denominator = denominator ∧ actual.source = value ∧ actual.initial = first ∧
      actual.terminal = last ∧ actual.reading = reading :=
  ofQuotients_readback_proof denominator value first last sourceOriginal initialOriginal terminalOriginal
    count numerators reading readingOriginal

/-- Form the three missing quotients once with one shared paid denominator. -/
private def ofReading (denominator : Division.Prepared channel) (count : Int)
    (meaning : Endpoint.Reading numerator firstNumerator lastNumerator channel count) :
    Normalized numerator firstNumerator lastNumerator channel (count : Canonical) :=
  let value := PreparedQuotient.quotient numerator denominator
  let first := PreparedQuotient.quotient firstNumerator denominator
  let last := PreparedQuotient.quotient lastNumerator denominator
  let reading := CoherentNamed.add (Coherent.Additive.subtractName last.output first.output)
    (CoherentNamed.Coherence.exact (count : Canonical))
  ofQuotients denominator value first last rfl rfl rfl count meaning reading rfl

/-- Transport only the period term of a signed endpoint reading along the supplied output comparison. -/
private def withPeriod {original target : CoherentNamed} {count : Int}
    (meaning : Endpoint.Reading numerator firstNumerator lastNumerator original count)
    (periodComparison : NamedEquivalent original.name target.name) :
    Endpoint.Reading numerator firstNumerator lastNumerator target count :=
  let scalar := CoherentNamed.Coherence.exact (count : Canonical)
  let difference := Coherent.Additive.subtractName lastNumerator firstNumerator
  let countedPeriod := Congruence.coherentMul_respects scalar scalar original target
    (NamedEquivalent.refl scalar.name) periodComparison
  meaning.trans (coherentAdd_respects difference difference
    (CoherentNamed.mul scalar original) (CoherentNamed.mul scalar target)
    (NamedEquivalent.refl difference.name) countedPeriod)

/-- Normalize an original signed open reading in its retained canonical period.

The original period observation indexes the source reading. The saved
period comparison transports its period term to the channel of the paid
denominator. All three quotients consume that exact preparation and retain
the original source head, endpoints and signed count.
-/
@[noinline] def ofPeriodReading {parameter : Rational} {source : Source parameter}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    (input : source.PeriodInputs outputs period) {count : Int}
    (meaning : Endpoint.Reading numerator firstNumerator lastNumerator period.1 count) :
    Normalized numerator firstNumerator lastNumerator input.comparison.first (count : Canonical) :=
  let periodComparison := input.comparison.onOutputs input.comparison.first period.1 rfl input.period_output.symm
  ofReading input.denominator count (withPeriod meaning periodComparison.symm)

/-- The normalized source and endpoints share the complete originally paid period preparation. -/
theorem ofPeriodReading_denominator {parameter : Rational} {source : Source parameter}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    (input : source.PeriodInputs outputs period) {count : Int}
    (meaning : Endpoint.Reading numerator firstNumerator lastNumerator period.1 count) :
    (ofPeriodReading input meaning).denominator = input.denominator := (rfl)

section PhysicalComparison

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent.Division
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Rat.Fraction.Order

variable (actual : Normalized numerator firstNumerator lastNumerator channel factor)

/-- Reserve the unnormalized source tolerance using only its already paid period.

The denominator's magnitude and apartness are available before choosing the
physical word request. The retained source's magnitude pays the separate
denominator comparison once that source is available.
-/
def numeratorTarget (denominator : Division.Prepared channel) (target : Rational) : Rational :=
  Quotient.comparisonTarget 0 (Sampling.approximation denominator.denominator.name).centerBound
    (SampleEquivalence.commonLower denominator.apart denominator.apart) (target / 16 / 2)

/-- Every positive normalized request reserves a positive unnormalized source tolerance. -/
theorem numeratorTarget_positive (denominator : Division.Prepared channel)
    {target : Rational} (positive : 0 < target) : 0 < numeratorTarget denominator target :=
  Quotient.comparisonTarget_positive (by decide)
    (Sampling.approximation denominator.denominator.name).centerBound_nonneg
    (SampleEquivalence.commonLower_positive denominator.apart denominator.apart).le
    (Field.div_pos_direct (Field.div_pos_direct positive (by decide)) (by decide))

/-- The two finite quotient error terms are paid independently by their own operand tolerances. -/
private theorem quotientBound_split (numerator denominator floor sourceMove periodMove : Rational) :
    Quotient.quotientBound 1 numerator denominator floor sourceMove periodMove =
      Quotient.quotientBound 1 0 denominator floor sourceMove sourceMove +
      Quotient.quotientBound 1 numerator 0 floor periodMove periodMove := by
  unfold Quotient.quotientBound
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Both original quotient names keep the actual division by their same retained denominator and guard. -/
private theorem quotient_name {numerator channel : CoherentNamed}
    (quotient : PreparedQuotient numerator channel)
    (denominator : Division.Prepared channel) (same : quotient.prepared = denominator) :
    quotient.output.name = Named.div numerator.name denominator.denominator.name denominator.apart :=
  congrArg (fun (output : CoherentNamed) => output.name)
    (quotient.output_eq.trans (congrArg (fun prepared => Division.Prepared.quotient prepared numerator) same))

/-- The paid division variation and two accuracy reserves fit the caller's original target. -/
private theorem comparison_bound (bound target : Rational)
    (positive : 0 < target) (paid : bound < target / 16) :
    2 * ((4 * bound + target / 16) + target / 16) ≤ target := by
  let reserve := target / 16
  have four := Arithmetic.mul_le_mul_of_nonneg_left_direct paid.le (by decide : (0 : Rational) ≤ 4)
  have summed := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct four (Basic.le_refl reserve))
    (Basic.le_refl reserve)
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct summed (by decide : (0 : Rational) ≤ 2)
  have scalar (x : Rational) : 2 * ((4 * x + x) + x) = 12 * x := by ring1
  have scaled : (12 : Rational) * reserve ≤ 16 * reserve :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) (Field.div_pos_direct positive (by decide)).le
  have total : (16 : Rational) * reserve = target :=
    (Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans
      (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact doubled.trans ((scalar reserve).trans_le (scaled.trans_eq total))

/-- Compare the original physical connection quotient with the normalized open endpoint reading.

The finite source-to-word comparison can carry nonzero error. A shared
saved period pays division on the same unnormalized comparison and an
independent denominator request. The signed endpoint controller then
pays the residual in the same period units.
-/
@[noinline] def comparePhysical {physical : CoherentNamed}
    (quotient : PreparedQuotient physical channel)
    (shared : quotient.prepared = actual.denominator)
    {numeratorLeftStart numeratorRightStart : Nat}
    (target : Rational) (positive : 0 < target)
    (paid : Equivalence.Comparison (Sampling.approximation physical.name) (Sampling.approximation numerator.name)
      numeratorLeftStart numeratorRightStart (numeratorTarget actual.denominator target))
    (leftStart rightStart : Nat) :
    Equivalence.Comparison (Sampling.approximation quotient.output.name) (Sampling.approximation actual.reading.name)
      leftStart rightStart target := by
  let denominator := actual.denominator
  let reserve := target / 16
  have reservePositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 16)
  let share := reserve / 2
  have sharePositive := Field.div_pos_direct reservePositive (by decide : (0 : Rational) < 2)
  let floor := SampleEquivalence.commonLower denominator.apart denominator.apart
  have floorPositive := SampleEquivalence.commonLower_positive denominator.apart denominator.apart
  let numer := Sampling.approximation numerator.name
  let denom := Sampling.approximation denominator.denominator.name
  let sourceMove := numeratorTarget denominator target
  let periodMove := Quotient.comparisonTarget numer.centerBound 0 floor share
  have periodPositive : 0 < periodMove := Quotient.comparisonTarget_positive numer.centerBound_nonneg
    (by decide) floorPositive.le sharePositive
  let samePeriod := (NamedEquivalent.refl denominator.denominator.name).compare
    numeratorLeftStart numeratorRightStart periodMove periodPositive
  let compared := Equivalence.coherentDiv_comparison physical numerator denominator.denominator denominator.denominator
    denominator.apart denominator.apart paid samePeriod leftStart 0 reserve reservePositive
  let leftName := quotient_name quotient denominator shared
  let rightName := quotient_name actual.source denominator actual.shared.1
  let bound := Quotient.quotientBound 1 numer.centerBound denom.centerBound floor sourceMove periodMove
  let divided : Equivalence.Comparison (Sampling.approximation quotient.output.name)
      (Sampling.approximation actual.source.output.name) leftStart 0 (4 * bound + reserve) :=
    Eq.mpr (congrArg₂ (fun (left right : Named) => Equivalence.Comparison
      (Sampling.approximation left) (Sampling.approximation right) leftStart 0 (4 * bound + reserve))
      leftName rightName) compared
  have sourcePaid : Quotient.quotientBound 1 0 denom.centerBound floor sourceMove sourceMove < share :=
    Quotient.comparison_budget_lt (by decide) denom.centerBound_nonneg floorPositive.le sharePositive
  have periodPaid : Quotient.quotientBound 1 numer.centerBound 0 floor periodMove periodMove < share :=
    Quotient.comparison_budget_lt numer.centerBound_nonneg (by decide) floorPositive.le sharePositive
  have shares (value : Rational) : value / 2 + value / 2 = value := calc
    _ = (value / 2) * 2 := by ring1
    _ = value := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have boundPaid : bound < reserve :=
    (quotientBound_split numer.centerBound denom.centerBound floor sourceMove periodMove).trans_lt
      ((Arithmetic.add_lt_add_direct sourcePaid periodPaid).trans_eq (shares reserve))
  let endpoint := actual.equivalent.compare divided.rightIndex rightStart reserve reservePositive
  exact (divided.trans endpoint).weaken target (comparison_bound bound target positive boundPaid)

end PhysicalComparison

end Normalized

variable {Vertex : Type} {count : Nat} {parameter : Rational}

/-- Genuine original source admissions derive a requested normalization of the actual open-word residual.

The full-period comparison retains its actual original word and canonical
source bank. The one supplied period state pays apartness once; all three
ordinary quotients reuse that same preparation. The source comparison is
constructed from the actual geometry and admissions, and its exact factor
is the original independent scanner count.
-/
def normalize_word (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (matrices restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (matrices_original : ∀ entry cell, (matrices.get entry) cell = parameterMatrix
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)))
    (restricted_original : ∀ entry cell, (restricted.get entry) cell = Parameter.restrict ((matrices.get entry) cell)
      (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (minimum_original : ∀ entry cell, (minimum.get entry) cell = Radial.floor
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (projected : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((matrices.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (admitted : ∀ entry cell, ((programs.get entry) cell).Admits
      (((physical.get entry).get cell).turningCoefficient parameter))
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstEntry lastEntry : Quadrant)
    (firstContains : Quadrant.Contains firstEntry ⟨(point first).re, (point first).im⟩)
    (lastContains : Quadrant.Contains lastEntry ⟨(point last).re, (point last).im⟩)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (firstTime lastTime : Rational)
    (firstTime_original : firstTime =
      (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y /
        ((Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).x +
          (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y))
    (lastTime_original : lastTime =
      (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y /
        ((Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).x +
          (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y))
    (firstInterval : Prepared (canonical.curves firstEntry) 0 firstTime)
    (lastInterval : Prepared (canonical.curves lastEntry) 0 lastTime)
    (firstProgram lastProgram : RefinementProgram)
    (firstAdmitted : firstProgram.Admits (firstInterval.turningCoefficient parameter))
    (lastAdmitted : lastProgram.Admits (lastInterval.turningCoefficient parameter))
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences firstEntry).map (Endpoint.program canonical firstProgram)))
    (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences lastEntry).map (Endpoint.program canonical lastProgram)))
    (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstFold_original : firstFold = Endpoint.ofFolds firstEntry firstTime firstRaw periodFold)
    (lastFold_original : lastFold = Endpoint.ofFolds lastEntry lastTime lastRaw periodFold)
    (headOutputs : CellOccurrence partitions → CoherentNamed)
    (heads_original : ∀ occurrence, headOutputs occurrence =
      ((programs.get occurrence.1) occurrence.2).output)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutput_original : firstOutput = firstProgram.output)
    (lastOutput_original : lastOutput = lastProgram.output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences firstEntry).map (Endpoint.program canonical firstProgram)))
    (lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences lastEntry).map (Endpoint.program canonical lastProgram)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word)
    {periodWord : List RefinementProgram}
    (periodComparison : RefinementProgram.OutputSumComparison periodWord canonical.word)
    {request : CertifiedProgram.Request} (periodPrepared : period.Prepared request) :
    Normalized sourceOutput firstFold.1 lastFold.1 periodComparison.first
      (wordCrossings comparisons word : Canonical) := by
  let semantic := word_output_equivalent canonical period period_original point starts finishes curves curves_original
    whole comparisons partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original geometric geometric_original
    firstEntry lastEntry firstContains lastContains firstNonzero lastNonzero firstTime lastTime firstTime_original
    lastTime_original firstInterval lastInterval firstProgram lastProgram firstAdmitted lastAdmitted
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original headOutputs heads_original quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original sourceOutput sourceOutput_original
    firstRaw_output lastRaw_output periodOutput_original
  have target_original : periodFold.1 = periodComparison.last :=
    periodOutput_original.trans periodComparison.target_eq.symm
  let target := Eq.ndrec (motive := fun name => NamedEquivalent periodFold.1.name name)
    (NamedEquivalent.refl periodFold.1.name) (congrArg (fun actual => actual.name) target_original)
  let periodRelation := target.trans periodComparison.equivalent.symm
  let denominator := canonical.preparePeriod periodComparison period period_original periodPrepared.toState
  exact Normalized.ofReading denominator (wordCrossings comparisons word)
    (Normalized.withPeriod semantic periodRelation)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
