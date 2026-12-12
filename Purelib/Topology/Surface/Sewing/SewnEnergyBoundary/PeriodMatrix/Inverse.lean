module

public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix.Energy
public import Purelib.Integration.Rectangular.RawEnergyTail
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Persistent coercivity from the original sewn handle energy -/

namespace Purelib.Topology.Surface.Sewing.SewnEnergyBoundary

open Purelib.Approximation.Matrix.Operational

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector unnormalizedEnergyForm)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix sampledMatrix)
open Purelib.Approximation.Matrix.Operational.Named.NamedMatrix (SampleBounds)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Nat → Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Spending half the lower coefficient leaves exactly the remaining half. -/
private theorem half_loss (lower quadrance : Rational) :
    (lower / 2) * quadrance = lower * quadrance - (lower / 2) * quadrance := by
  have twice : lower / 2 * 2 = lower :=
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne lower 2 (by decide)
  calc
    _ = (lower / 2 * 2) * quadrance - (lower / 2) * quadrance := by ring1
    _ = _ := congrArg (fun value => value * quadrance - (lower / 2) * quadrance) twice

/-- A uniform signed handle floor pays a common raw energy tail of the original named A/B matrices.

The comparison pays half the available energy per unit coefficient
quadrance at one common stage. Both matrices are retained values,
and every later reading uses the same signed
handle rows and original chord programs.
-/
public def prepareNamedRawEnergyTail
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (names : {value : NamedMatrix dimension × NamedMatrix dimension //
      value = prepared.namedMatrices count weights models})
    (bounds : SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    (floor : Nat) (lower : Rational) (positive : 0 < lower)
    (surfaces : ∀ stage, EnergySurfaces patch (localValues stage))
    (readings : ∀ stage (coefficients : GaussianVector dimension),
      prepared.2.2.PrimitiveSample (combinedValues (surfaces stage) coefficients))
    (rows : ∀ stage coefficients, prepared.2.2.IncrementRows (readings stage coefficients))
    (floorBound : ∀ stage, floor ≤ stage → ∀ coefficients,
      lower * coefficientNormSq coefficients ≤ ((rows stage coefficients).area prepared.2.1).im / 2)
    (paid : ∀ stage, floor ≤ stage → ∀ basis chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := ((surfaces stage).get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage) :
    RawEnergyTail names.val.1 names.val.2 := by
  let half := lower / 2
  have halfPositive : 0 < half := div_pos_direct positive (by decide)
  let selection := prepareNamedEnergyComparison prepared count weights models rates bounds floor half halfPositive
  refine ⟨selection.stage, half, halfPositive, ?_⟩
  intro stage later coefficients
  have floorPaid := selection.lower.trans later
  have matrixEnergy := namedMatrixEnergy_lower_at_selection (surfaces stage) coefficients prepared count
    (rows stage coefficients) weights models rates bounds halfPositive selection later (paid stage floorPaid)
  have normRead : sumFin (fun index => normSq (coefficients index)) = coefficientNormSq coefficients :=
    sumFin_congr (fun index => normSq_eq_canonical (coefficients index))
  let energy (pair : NamedMatrix dimension × NamedMatrix dimension) :=
    unnormalizedEnergyForm coefficients (sampledMatrix pair.1 stage) (sampledMatrix pair.2 stage)
  calc
    half * coefficientNormSq coefficients =
        lower * coefficientNormSq coefficients - half * coefficientNormSq coefficients :=
      half_loss lower (coefficientNormSq coefficients)
    _ ≤ ((rows stage coefficients).area prepared.2.1).im / 2 - half * coefficientNormSq coefficients :=
      Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_le_sub_right_direct
        (floorBound stage floorPaid coefficients) _
    _ ≤ energy (prepared.namedMatrices count weights models) :=
      (congrArg (fun norm => ((rows stage coefficients).area prepared.2.1).im / 2 - half * norm)
        normRead).symm.trans_le matrixEnergy
    _ = energy names.val := congrArg energy names.property.symm

end Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
