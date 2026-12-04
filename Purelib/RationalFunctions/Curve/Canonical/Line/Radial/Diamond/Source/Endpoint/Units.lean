module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-! # Positive parameter transport of original endpoint units -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

/-- A common change of units preserves the signed count of an original endpoint reading.

The supplied heads are related by the same scalar, including both endpoint
observations and the independently observed period.
-/
def scale (head first last period nextHead nextFirst nextLast nextPeriod coefficient : CoherentNamed)
    (count : Int) (original : Reading head first last period count)
    (headScale : NamedEquivalent nextHead.name (CoherentNamed.mul coefficient head).name)
    (firstScale : NamedEquivalent nextFirst.name (CoherentNamed.mul coefficient first).name)
    (lastScale : NamedEquivalent nextLast.name (CoherentNamed.mul coefficient last).name)
    (periodScale : NamedEquivalent nextPeriod.name (CoherentNamed.mul coefficient period).name) :
    Reading nextHead nextFirst nextLast nextPeriod count := by
  let turns := CoherentNamed.Coherence.exact (count : Canonical)
  let delta := subtractName last first
  let periods := CoherentNamed.mul turns period
  let anchored := CoherentNamed.add delta periods
  have nextDelta : NamedEquivalent (CoherentNamed.mul delta coefficient).name
      (subtractName nextLast nextFirst).name := by
    unfold delta subtractName
    exact (Arithmetic.Distributive.coherentAdd_mul_right last (CoherentNamed.neg first) coefficient).trans
      (coherentAdd_respects (CoherentNamed.mul last coefficient) nextLast
        (CoherentNamed.mul (CoherentNamed.neg first) coefficient) (CoherentNamed.neg nextFirst)
        ((Laws.coherentMul_comm last coefficient).trans lastScale.symm)
        ((Arithmetic.Mul.coherentNeg_mul first coefficient).trans
          (coherentNeg_respects _ _ ((Laws.coherentMul_comm first coefficient).trans firstScale.symm))))
  have nextTurns : NamedEquivalent (CoherentNamed.mul periods coefficient).name
      (CoherentNamed.mul turns nextPeriod).name :=
    (Laws.coherentMul_assoc turns period coefficient).trans
      (Congruence.coherentMul_respects turns turns (CoherentNamed.mul period coefficient) nextPeriod
        (NamedEquivalent.refl turns.name)
        ((Laws.coherentMul_comm period coefficient).trans periodScale.symm))
  change NamedEquivalent head.name anchored.name at original
  let moved := Congruence.coherentMul_respects head anchored coefficient coefficient original
    (NamedEquivalent.refl coefficient.name)
  let expanded := Arithmetic.Distributive.coherentAdd_mul_right delta periods coefficient
  let arrived := coherentAdd_respects (CoherentNamed.mul delta coefficient) (subtractName nextLast nextFirst)
    (CoherentNamed.mul periods coefficient) (CoherentNamed.mul turns nextPeriod) nextDelta nextTurns
  exact headScale.trans ((Laws.coherentMul_comm coefficient head).trans (moved.trans (expanded.trans arrived)))

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading


namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Original quarter and prefix comparisons transport the two observed anchors in their native units.

The certified selected prefixes already use the included positive cut.
Their retained raw folds and entire endpoint folds therefore read the
same head, including when the input direction is an axis.
-/
def parameter_scale {source target : Rational} (change : Pair.ParameterMap Rational source target)
    (positive : 0 < change.factor) {sourceBank : Source source} {targetBank : Source target}
    {sourcePeriod targetPeriod : CoherentNamed × GeometricApproximation} {phase : Direction source}
    (first : Observation sourceBank sourcePeriod phase)
    (last : Observation targetBank targetPeriod (Direction.transport change phase))
    (coefficient : CoherentNamed) (sourceHeads targetHeads : VectorData CoherentNamed 4)
    (sourceOriginal : ∀ side, sourceHeads side = (sourceBank.programs side).output)
    (targetOriginal : ∀ side, targetHeads side = (targetBank.programs side).output)
    (quarters : DependentVector (fun side : Quadrant => NamedEquivalent (targetHeads side).name
      (CoherentNamed.mul coefficient (sourceHeads side)).name))
    (prefixScaled : NamedEquivalent last.head.name (CoherentNamed.mul coefficient first.head).name)
    (word : List (Option Quadrant)) (wordOriginal : word = occurrences first.initial.quadrant) :
    NamedEquivalent last.fold.1.name (CoherentNamed.mul coefficient first.fold.1).name := by
  have firstOriginal : first.raw.1 = (folds sourceBank first.initial.quadrant first.initial.program
      sourceHeads first.head).1 :=
    first.raw_output.trans (folds_output sourceBank first.initial.quadrant first.initial.program
      sourceHeads first.head sourceOriginal first.head_eq).symm
  have lastOriginal : last.raw.1 = (folds targetBank last.initial.quadrant last.initial.program
      targetHeads last.head).1 :=
    last.raw_output.trans (folds_output targetBank last.initial.quadrant last.initial.program
      targetHeads last.head targetOriginal last.head_eq).symm
  let raw := Prefix.transport_raw_output change positive first.initial last.initial coefficient
    sourceHeads targetHeads first.head last.head quarters prefixScaled word wordOriginal
    first.raw.1 last.raw.1 firstOriginal lastOriginal
  have firstFold := first.fold_eq.trans (ofFolds_prefix sourceBank phase first.initial first.raw sourcePeriod)
  have lastFold := last.fold_eq.trans
    (ofFolds_prefix targetBank (Direction.transport change phase) last.initial last.raw targetPeriod)
  rewrite [firstFold, lastFold]
  exact raw

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

end
