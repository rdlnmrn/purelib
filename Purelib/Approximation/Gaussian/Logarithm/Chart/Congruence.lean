module
import Purelib.Approximation.Gaussian.Name.Coherent.Homography
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Approximation.Gaussian.Logarithm.Chart.Coherent
import Purelib.Approximation.Gaussian.Logarithm.Chart.Name
import Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction
public import Purelib.Approximation.Gaussian.Logarithm.Local.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Basic
import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local.Coherent
import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Gaussian.Basic

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Logarithm.Chart

open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored

open Purelib.Approximation.Gaussian.Logarithm.Local

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Approximation.Gaussian.Name.Coherent.Division

section
@[expose] public section

/-!
# Operational congruence for anchored logarithm charts

Two finite chart constructions may use different based process state types and
different proofs of denominator and disk safety.  When their inputs are
operationally equivalent and they retain the same rational factor and
operationally equivalent branch corrections, their actual charted logarithm
outputs are operationally equivalent.

This is the schedule-coherence bridge needed by retryable anchored logarithm
preflight.  It compares finite programs directly; it does not identify
independently selected branches from equality of their exponentials.
-/

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Congruence

/-- Fixed-factor reduced outputs respect input equivalence with independently prepared denominator floors. -/
def reduced_respects (left right : Coherent.CoherentNamed)
    (leftBranch : Anchored.AnchoredChart left) (rightBranch : Anchored.AnchoredChart right)
    (inputEquivalent : Gaussian.Equivalence.NamedEquivalent left.name right.name)
    (factorEqual : leftBranch.chart.factor = rightBranch.chart.factor) :
    Gaussian.Equivalence.NamedEquivalent (Coherent.reducedName left leftBranch).name
      (Coherent.reducedName right rightBranch).name := by
  let first := Reduction.denominatorFloor left.name leftBranch.chart.factor leftBranch.chart.denominatorApart
  let last := Reduction.denominatorFloor right.name rightBranch.chart.factor rightBranch.chart.denominatorApart
  have same := congrArg Geometry.Projective.Homography.Cayley.Basic.reducedMatrix factorEqual
  exact CoherentNamed.homography_respects_of_matrix_eq left right first last same inputEquivalent

/-- The local finite logarithms respect fixed-factor chart input equivalence, independently of the particular
disk-certificate proofs. -/
def localOutput_respects
    (left right : Coherent.CoherentNamed)
    (leftBranch : Anchored.AnchoredChart left) (rightBranch : Anchored.AnchoredChart right)
    (inputEquivalent : Gaussian.Equivalence.NamedEquivalent left.name right.name)
    (factorEqual : leftBranch.chart.factor = rightBranch.chart.factor) :
    Gaussian.Equivalence.NamedEquivalent (Coherent.localOutputName left leftBranch).name
      (Coherent.localOutputName right rightBranch).name :=
  Congruence.localLogNamed_respects
    leftBranch.chart.reducedDisk rightBranch.chart.reducedDisk
    (reduced_respects left right leftBranch rightBranch
      inputEquivalent factorEqual)

/-- Full anchored chart congruence. Correction equivalence is an explicit premise because matching exponentials alone
does not identify a logarithm branch. -/
def output_respects
    (left right : Coherent.CoherentNamed)
    (leftBranch : Anchored.AnchoredChart left) (rightBranch : Anchored.AnchoredChart right)
    (inputEquivalent : Gaussian.Equivalence.NamedEquivalent left.name right.name)
    (factorEqual : leftBranch.chart.factor = rightBranch.chart.factor)
    (correctionEquivalent : Gaussian.Equivalence.NamedEquivalent
      leftBranch.chart.correction rightBranch.chart.correction) :
    Gaussian.Equivalence.NamedEquivalent leftBranch.output.name rightBranch.output.name := by
  simpa only [AnchoredChart.output,
    Name.named, Name.localOutput,
    Coherent.localOutputName, Coherent.correctionName,
    Coherent.CoherentNamed.add] using
    Congruence.coherentAdd_respects
      (Coherent.localOutputName left leftBranch) (Coherent.localOutputName right rightBranch)
      (Coherent.correctionName leftBranch) (Coherent.correctionName rightBranch)
      (localOutput_respects left right leftBranch rightBranch
        inputEquivalent factorEqual)
      correctionEquivalent
end Purelib.Approximation.Gaussian.Logarithm.Chart.Congruence

end
