module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Interval
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Winding
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Tactic.Ring

/-!
# Actual source banks for an included-cut endpoint potential

Every preceding full quarter retains its original bounded source occurrence.
One independently admitted actual prefix completes the bank. The shared
positive-cut endpoint subtracts the same retained period from both output
and geometric folds; the original period primitive pays the source estimate.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Projective.Homography
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods

variable {parameter : Rational}

/-- Enumerate the original full-quarter occurrences before a bounded quadrant, followed by its one actual prefix. -/
@[expose] def occurrences (entry : Quadrant) : List (Option Quadrant) :=
  List.ofFn (fun index : Fin entry.val => some ⟨index.val, Nat.lt_trans index.isLt entry.isLt⟩) ++ [none]

/-- Each full-quarter occurrence reads the same original program; the final occurrence reads the supplied prefix. -/
@[expose] def program (source : Source parameter) (initialProgram : RefinementProgram) :
    Option Quadrant → RefinementProgram
  | some entry => source.programs entry
  | none => initialProgram

/-- Each occurrence reads its actual retained original output observation. -/
@[expose] def observation (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    Option Quadrant → CoherentNamed
  | some entry => outputs entry
  | none => initialOutput

/-- Actual occurrence observations retain their same original program outputs. -/
theorem observation_original (source : Source parameter) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (initial_original : initialOutput = initialProgram.output) (item : Option Quadrant) :
    observation outputs initialOutput item = (program source initialProgram item).output := by
  cases item with
  | none => exact initial_original
  | some entry => exact outputs_original entry

/-- Materialize the two actual ordered folds once, reading retained original head observations.

The pair contains the true source-output fold and its equal-index geometric
fold. Both preserve the same exhaustive quarter occurrences and prefix,
without regenerating any curve, preparation, model or source program.
-/
def folds (source : Source parameter) (entry : Quadrant) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    CoherentNamed × GeometricApproximation :=
  let word := occurrences entry
  let output := Additive.Sum.sumList (word.map (observation outputs initialOutput))
  let geometric := RefinementProgram.geometricSum (word.map (program source initialProgram))
  (output, geometric)

/-- The actual materialized output is the same supplied original head fold in its exhaustive occurrence order. -/
private theorem folds_observations_readback (source : Source parameter) (entry : Quadrant)
    (initialProgram : RefinementProgram) (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    (folds source entry initialProgram outputs initialOutput).1 =
      Additive.Sum.sumList ((occurrences entry).map (observation outputs initialOutput)) := rfl

/-- Read the literal supplied head fold without exposing or rerunning the original endpoint-fold constructor. -/
theorem folds_observations (source : Source parameter) (entry : Quadrant) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    (folds source entry initialProgram outputs initialOutput).1 =
      Additive.Sum.sumList ((occurrences entry).map (observation outputs initialOutput)) :=
  folds_observations_readback source entry initialProgram outputs initialOutput

/-- The materialized output retains the exact original ordered program fold. -/
theorem folds_output (source : Source parameter) (entry : Quadrant) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (initial_original : initialOutput = initialProgram.output) :
    (folds source entry initialProgram outputs initialOutput).1 =
      RefinementProgram.outputSum ((occurrences entry).map (program source initialProgram)) := by
  dsimp only [folds]
  rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
  apply congrArg Additive.Sum.sumList
  exact Map.map_congr_left (fun item _ => observation_original source initialProgram outputs initialOutput
    outputs_original initial_original item)

/-- The geometric fold retains its same original occurrences. -/
private theorem folds_geometric_readback (source : Source parameter) (entry : Quadrant)
    (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    (folds source entry initialProgram outputs initialOutput).2 =
      RefinementProgram.geometricSum
        ((occurrences entry).map (program source initialProgram)) := rfl

/-- The same retained geometric projection reads its original ordered source fold. -/
theorem folds_geometric (source : Source parameter) (entry : Quadrant) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed) :
    (folds source entry initialProgram outputs initialOutput).2 =
      RefinementProgram.geometricSum ((occurrences entry).map (program source initialProgram)) :=
  folds_geometric_readback source entry initialProgram outputs initialOutput

/-- Apply the actual included-positive-cut correction to supplied endpoint and period folds.

At quadrant three's terminal endpoint both readings subtract the same
original period. Every other endpoint retains the supplied pair literally;
this operation does not reconstruct any original fold or output factory.
-/
@[expose] def ofFolds (entry : Quadrant) (time : Rational)
    (actual period : CoherentNamed × GeometricApproximation) : CoherentNamed × GeometricApproximation :=
  if entry.val = 3 then
    if time = 1 then (Additive.subtractName actual.1 period.1, actual.2.sub period.2) else actual
  else actual

/-- The actual corrected pair realizes the same equal-index endpoint source.

Both supplied pairs are used by choosing and readback. Their original
operational comparisons transport the genuine branch subtraction; no
endpoint reading or source-period equality is a premise.
-/
def equivalent (entry : Quadrant) (time : Rational)
    (raw period actual : CoherentNamed × GeometricApproximation)
    (actual_original : actual = ofFolds entry time raw period)
    (raw_equivalent : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name)
    (period_equivalent : NamedEquivalent period.1.name (PeriodMatrix.geometricNamed period.2).name) :
    NamedEquivalent actual.1.name (PeriodMatrix.geometricNamed actual.2).name := by
  let before := Eq.ndrec (motive := fun name => NamedEquivalent actual.1.name name)
    (NamedEquivalent.refl actual.1.name) (congrArg (fun pair => pair.1.name) actual_original)
  let after := Eq.ndrec (motive := fun name => NamedEquivalent (PeriodMatrix.geometricNamed actual.2).name name)
    (NamedEquivalent.refl (PeriodMatrix.geometricNamed actual.2).name)
    (congrArg (fun pair => (PeriodMatrix.geometricNamed pair.2).name) actual_original)
  have middle : NamedEquivalent (ofFolds entry time raw period).1.name
      (PeriodMatrix.geometricNamed (ofFolds entry time raw period).2).name := by
    by_cases third : entry.val = 3
    · by_cases terminal : time = 1
      · rewrite [ofFolds, ite_eq_left third, ite_eq_left terminal]
        exact coherentSub_equivalent_geometricSub raw.1 period.1 raw.2 period.2 raw_equivalent period_equivalent
      · rewrite [ofFolds, ite_eq_left third, ite_eq_right terminal]
        exact raw_equivalent
    · rewrite [ofFolds, ite_eq_right third]
      exact raw_equivalent
  exact before.trans (middle.trans after.symm)

/-- Supplied original head observations and both whole folds derive the uncorrected source comparison. -/
def folds_equivalent (source : Source parameter) (entry : Quadrant) (initialProgram : RefinementProgram)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (initial_original : initialOutput = initialProgram.output)
    (actual : CoherentNamed × GeometricApproximation)
    (output_original : actual.1 = RefinementProgram.outputSum ((occurrences entry).map (program source initialProgram)))
    (geometric_original : actual.2 = RefinementProgram.geometricSum
      ((occurrences entry).map (program source initialProgram))) :
    NamedEquivalent actual.1.name (PeriodMatrix.geometricNamed actual.2).name :=
  RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (program source initialProgram) (observation outputs initialOutput)
    (observation_original source initialProgram outputs initialOutput outputs_original initial_original)
    (occurrences entry) actual.1 actual.2 output_original geometric_original

/-- Every bounded original quadrant is one of its four actual coordinate positions. -/
private theorem indices : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide

/-- The uncorrected geometric fold reads the same preceding quarters and actual prefix sample. -/
theorem raw_sample (source : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Quadrant) (initialProgram : RefinementProgram) (raw : GeometricApproximation)
    (raw_original : raw = RefinementProgram.geometricSum
      ((occurrences entry).map (program source initialProgram))) :
    raw.sample prepared.index = Primitive.preceding prepared.cache.model entry +
      (initialProgram.model prepared.index).integralSample := by
  have reading (index : Quadrant) : (prepared.cache.model index).sample =
      ((source.programs index).model prepared.index).integralSample :=
    (prepared.cache.model index).sample_eq.trans
      (congrArg Path.Basic.PathModel.integralSample (source.prepared_model period period_original prepared index))
  rewrite [raw_original, Primitive.preceding_eq]
  rcases indices entry with rfl | rfl | rfl | rfl
  · change (initialProgram.model prepared.index).integralSample + 0 =
      0 + (initialProgram.model prepared.index).integralSample
    ring1
  · change ((source.programs 0).model prepared.index).integralSample +
      ((initialProgram.model prepared.index).integralSample + 0) =
        ((prepared.cache.model 0).sample + 0) + (initialProgram.model prepared.index).integralSample
    rewrite [reading 0]
    ring1
  · change ((source.programs 0).model prepared.index).integralSample +
      (((source.programs 1).model prepared.index).integralSample +
        ((initialProgram.model prepared.index).integralSample + 0)) =
      ((prepared.cache.model 0).sample + ((prepared.cache.model 1).sample + 0)) +
        (initialProgram.model prepared.index).integralSample
    rewrite [reading 0, reading 1]
    ring1
  · change ((source.programs 0).model prepared.index).integralSample +
      (((source.programs 1).model prepared.index).integralSample +
        (((source.programs 2).model prepared.index).integralSample +
          ((initialProgram.model prepared.index).integralSample + 0))) =
      ((prepared.cache.model 0).sample + ((prepared.cache.model 1).sample +
        ((prepared.cache.model 2).sample + 0))) + (initialProgram.model prepared.index).integralSample
    rewrite [reading 0, reading 1, reading 2]
    ring1

/-- The corrected actual geometric reading uses precisely the original primitive branch correction. -/
theorem sample (source : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Quadrant) (time : Rational) (initialProgram : RefinementProgram)
    (raw periodFold actual : CoherentNamed × GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((occurrences entry).map (program source initialProgram)))
    (period_sample : periodFold.2.sample prepared.index = prepared.cache.sample)
    (actual_original : actual = ofFolds entry time raw periodFold) :
    actual.2.sample prepared.index = Primitive.preceding prepared.cache.model entry +
      (initialProgram.model prepared.index).integralSample -
        Primitive.branchCorrection prepared.cache.sample entry time := by
  have reading := raw_sample source period period_original prepared entry initialProgram raw.2 raw_original
  rewrite [actual_original, Primitive.branchCorrection_eq]
  by_cases third : entry.val = 3
  · by_cases terminal : time = 1
    · rewrite [ofFolds, ite_eq_left third, ite_eq_left terminal, GeometricApproximation.sub_sample,
      reading, period_sample,
        ite_eq_left third, ite_eq_left terminal]
      rfl
    · rewrite [ofFolds, ite_eq_left third, ite_eq_right terminal, reading, ite_eq_left third, ite_eq_right terminal]
      ring1
  · rewrite [ofFolds, ite_eq_right third, reading, ite_eq_right third]
    ring1

/-- Genuine prefix admission pays the actual corrected endpoint reading against the same cached source primitive.

Every full preceding-quarter sample cancels exactly. The prefix's genuine
admission supplies the finite error payment, while the included-cut branch
subtracts the same retained period on both sides.
-/
theorem sample_le (source : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cells_original : ∀ entry, cells entry = source.preparedCell period period_original prepared entry)
    (bank : Primitive.Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (interval : Prepared (source.curves entry) 0 time)
    (initialProgram : RefinementProgram) (admitted : initialProgram.Admits (interval.turningCoefficient parameter))
    (raw periodFold actual : CoherentNamed × GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((occurrences entry).map (program source initialProgram)))
    (period_sample : periodFold.2.sample prepared.index = prepared.cache.sample)
    (actual_original : actual = ofFolds entry time raw periodFold) :
    Norm.Basic.normSq (Primitive.branchValue bank prepared entry time - actual.2.sample prepared.index) ≤
      quarterRadius (4 * ((time - 0) ^ 2 * (source.programs entry).errorScale + initialProgram.errorScale))
        prepared.index := by
  have paid := Primitive.interval_sample_le source period period_original prepared cells cells_original
    bank bank_original
    entry 0 time ⟨by decide, by decide⟩ inside interval initialProgram admitted
  rewrite [Primitive.branchValue_eq,
    sample source period period_original prepared entry time initialProgram raw periodFold actual raw_original
      period_sample actual_original]
  exact (congrArg Norm.Basic.normSq (show Primitive.preceding prepared.cache.model entry +
      ((bank.get entry).value.eval (⟨time, 0⟩ : Canonical) - (bank.get entry).value.eval 0) -
        Primitive.branchCorrection prepared.cache.sample entry time -
        (Primitive.preceding prepared.cache.model entry + (initialProgram.model prepared.index).integralSample -
          Primitive.branchCorrection prepared.cache.sample entry time) =
      (bank.get entry).value.eval (⟨time, 0⟩ : Canonical) - (bank.get entry).value.eval 0 -
        (initialProgram.model prepared.index).integralSample by ring1)).trans_le paid

/-- The actual geometric endpoint reads the same included-cut branch in every admitted closed quadrant. -/
theorem point_sample_le (source : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cells_original : ∀ entry, cells entry = source.preparedCell period period_original prepared entry)
    (bank : Primitive.Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (point : Point Rational) (entry : Quadrant) (contains : Quadrant.Contains entry point)
    (nonzero : point ≠ ⟨0, 0⟩) (time : Rational)
    (time_original : time = (Quadrant.unrotate entry point).y /
      ((Quadrant.unrotate entry point).x + (Quadrant.unrotate entry point).y))
    (interval : Prepared (source.curves entry) 0 time)
    (initialProgram : RefinementProgram) (admitted : initialProgram.Admits (interval.turningCoefficient parameter))
    (raw periodFold actual : CoherentNamed × GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((occurrences entry).map (program source initialProgram)))
    (period_sample : periodFold.2.sample prepared.index = prepared.cache.sample)
    (actual_original : actual = ofFolds entry time raw periodFold) :
    Norm.Basic.normSq (Primitive.pointValue bank prepared point - actual.2.sample prepared.index) ≤
      quarterRadius (4 * ((time - 0) ^ 2 * (source.programs entry).errorScale + initialProgram.errorScale))
        prepared.index := by
  let actualPoint : Canonical := ⟨point.x, point.y⟩
  have coordinates : Radial.coordinates actualPoint actualPoint 0 = point := by
    rewrite [Radial.coordinates_eq]
    apply Point.ext <;> dsimp only [actualPoint] <;> ring1
  have branch := Primitive.pointValue_at source period period_original prepared cells cells_original bank bank_original
    entry actualPoint actualPoint 0 (coordinates.symm ▸ contains) (coordinates.symm ▸ nonzero)
  rewrite [parameterMatrix_value, coordinates, ← time_original] at branch
  rewrite [← branch]
  have inside := Quadrant.parameter_bounds entry point contains nonzero
  rewrite [← time_original] at inside
  exact sample_le source period period_original prepared cells cells_original bank bank_original
    entry time inside interval initialProgram admitted raw periodFold actual raw_original period_sample actual_original

/-- Select the supplied original geometric head at a full quarter or at the final prefix. -/
private def geometricObservation (views : VectorData GeometricApproximation 4)
    (initial : GeometricApproximation) : Option Quadrant → GeometricApproximation
  | some entry => views entry
  | none => initial

/-- The same finite word of supplied geometric heads is its original program fold. -/
private theorem geometricObservations_original (source : Source parameter) (initial : RefinementProgram)
    (views : VectorData GeometricApproximation 4) (initialView : GeometricApproximation)
    (viewsOriginal : ∀ entry, views entry = (source.programs entry).geometric)
    (initialOriginal : initialView = initial.geometric) (word : List (Option Quadrant)) :
    Additive.Sum.geometricList (word.map (geometricObservation views initialView)) =
      RefinementProgram.geometricSum (word.map (program source initial)) := by
  induction word with
  | nil => exact Additive.Sum.geometricList_nil
  | cons item tail retained =>
      have head : geometricObservation views initialView item = (program source initial item).geometric := by
        cases item with
        | none => exact initialOriginal
        | some entry => exact viewsOriginal entry
      change Additive.Sum.geometricList (geometricObservation views initialView item ::
        tail.map (geometricObservation views initialView)) =
          (program source initial item).geometric.add
            (RefinementProgram.geometricSum (tail.map (program source initial)))
      rewrite [Additive.Sum.geometricList_cons]
      exact congrArg₂ GeometricApproximation.add head retained

/-- Fold supplied quarter and prefix heads and geometric views in the original endpoint order.

Only the two missing ordered folds are constructed. Every shared quarter
and prefix observation remains supplied, so repeated endpoint queries do
not reconstruct their original program views.
-/
def foldsOfObservations (entry : Quadrant)
    (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed)
    (views : VectorData GeometricApproximation 4) (initialView : GeometricApproximation) :
    CoherentNamed × GeometricApproximation :=
  let word := occurrences entry
  (Additive.Sum.sumList (word.map (observation outputs initialOutput)),
    Additive.Sum.geometricList (word.map (geometricObservation views initialView)))

/-- Supplied original geometric observations give the complete original endpoint fold value.

The equation preserves both whole folds, their ordering and all original
head inputs. It is a mathematical readback; the supplied-cache constructor
uses the retained geometric heads directly at runtime.
-/
theorem foldsOfObservations_eq (source : Source parameter) (entry : Quadrant)
    (initialProgram : RefinementProgram) (outputs : VectorData CoherentNamed 4) (initialOutput : CoherentNamed)
    (views : VectorData GeometricApproximation 4) (initialView : GeometricApproximation)
    (viewsOriginal : ∀ position, views position = (source.programs position).geometric)
    (initialOriginal : initialView = initialProgram.geometric) :
    foldsOfObservations entry outputs initialOutput views initialView =
      folds source entry initialProgram outputs initialOutput := by
  apply Prod.ext
  · rfl
  · exact geometricObservations_original source initialProgram views initialView
      viewsOriginal initialOriginal (occurrences entry)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
