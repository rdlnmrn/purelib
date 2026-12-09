module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame

/-! # Gauss-map readings at the original retained implicit face tags -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3} {prepared : Prepared input equation}
  {firstIndex lastIndex : Fin prepared.flat.faceCount} {firstWeights lastWeights : Fin 3 → Rational}
  {firstLift : FaceLift prepared firstIndex firstWeights}
  {lastLift : FaceLift prepared lastIndex lastWeights} {depth : Nat}

/-- Matched original face occurrences give the same ambient normal at a synchronized finite depth.

The two retained samples may have different face indices and derivative
caches. Their common original linear point identifies the exact sampled
spatial point through the checked intersection of the two tetrahedra.
-/
public theorem gaussNormal_eq_of_linearPosition_eq
    (first : firstLift.CrossingSample depth) (last : lastLift.CrossingSample depth)
    (firstJet : DerivativeRanges equation (input.partition.leaves.get (divNat firstLift.cell)))
    (lastJet : DerivativeRanges equation (input.partition.leaves.get (divNat lastLift.cell)))
    (common : prepared.linearPosition firstIndex firstWeights = prepared.linearPosition lastIndex lastWeights) :
    PolynomialJet.gradient firstJet 2 first.point = PolynomialJet.gradient lastJet 2 last.point := by
  have spatial := firstLift.sample_eq_of_linearPosition_eq lastLift common depth
  have coordinates (axis : Fin 3) : first.point axis = last.point axis :=
    (first.sample_eq axis).trans
      ((congrArg (fun point => spatialCoordinate point axis) spatial).trans (last.sample_eq axis).symm)
  rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  exact Vector3.ext ((equation.coordinateDerivative 0).eval_congr _ _ coordinates)
    ((equation.coordinateDerivative 1).eval_congr _ _ coordinates)
    ((equation.coordinateDerivative 2).eval_congr _ _ coordinates)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat} {scale chord : Cell}

namespace Sample

/-- Read the Gauss-map determinant at the same cached original tag and its actual retained fiber clock. -/
public def gaussMapPeriod (sample : Sample seed jet quarter extraDepth scale chord) (auxiliary : Rational) : Rational :=
  let time := sample.crossing.bracket.interval.lower
  GaussMap.periodDensity (PolynomialJet.gradient first 2 sample.crossing.point) sample.lift.clockDirection
    (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)
    (jet.hessian 2 sample.crossing.point) auxiliary

/-- The original cached gradient points along the positive clock. -/
public theorem gradient_clock_pos (sample : Sample seed jet quarter extraDepth scale chord) :
    0 < (PolynomialJet.gradient first 2 sample.crossing.point).dot sample.lift.clockDirection := by
  let localFirst : DerivativeRanges equation (input.partition.leaves.get (divNat sample.lift.cell)) :=
    Eq.mp (congrArg (fun cell => DerivativeRanges equation (input.partition.leaves.get (divNat cell)))
      sample.cell_eq.symm) first
  have gradient_eq := (PolynomialJet.gradient_original first 2 sample.crossing.point).trans
    (PolynomialJet.gradient_original localFirst 2 sample.crossing.point).symm
  have positive := sample.crossing.gradient_dot_clockDirection_pos localFirst
    (Nat.le_add_right sample.lift.interiorDepth extraDepth)
  rw [← gradient_eq] at positive
  exact positive

/-- The Gauss-map evaluation reads the actual signed period of the same original sample. -/
public theorem gaussMapPeriod_eq (sample : Sample seed jet quarter extraDepth scale chord) (auxiliary : Rational) :
    sample.gaussMapPeriod auxiliary = sample.period auxiliary := by
  have sufficient := Nat.le_add_right sample.lift.interiorDepth extraDepth
  have interior := sample.crossing.clock_interior sufficient
  unfold gaussMapPeriod
  exact (GaussMap.periodDensity_eq _ _ _ _ _ _ sample.gradient_clock_pos.ne'
    (sample.lift.chartFrame_ne_zero _ interior.1 interior.2)).trans (sample.period_eq auxiliary).symm

/-- The original outward face reads the same sign as its oriented Gauss-map numerator. -/
public theorem period_sign_gaussMap (sample : Sample seed jet quarter extraDepth scale chord) (auxiliary : Rational) :
    let time := sample.crossing.bracket.interval.lower
    sign (sample.period auxiliary) = sign (GaussMap.transversalNumerator
      (PolynomialJet.gradient first 2 sample.crossing.point) sample.lift.clockDirection
      (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point)) := by
  have interior := sample.crossing.clock_interior (Nat.le_add_right sample.lift.interiorDepth extraDepth)
  rw [← sample.gaussMapPeriod_eq auxiliary]
  exact GaussMap.periodDensity_sign _ _ _ _ _ _
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_direct (sample.lift.chartFrame_pos _ interior.1 interior.2)
      sample.gradient_clock_pos)

/-- The original quarter fold equals the Gauss-map reading at the same ordered auxiliary tags. -/
public theorem quarterRead_eq_gaussMap (sample : Sample seed jet quarter extraDepth scale chord) :
    sample.quarterRead = Cell.taggedReading quarter.cells sample.gaussMapPeriod :=
  sample.quarterRead_eq.trans (Cell.taggedReading_congr quarter.cells
    (fun cell _ => (sample.gaussMapPeriod_eq cell.start).symm))

/-- The exact signed source term equals the Gauss-map fold with the original radial weight. -/
public theorem term_eq_gaussMap (sample : Sample seed jet quarter extraDepth scale chord) :
    sample.term = scale.signedLength * chord.signedLength * sample.parameter.x *
      Cell.taggedReading quarter.cells sample.gaussMapPeriod := by
  rw [sample.term_factor, sample.quarterRead_eq_gaussMap]

end Sample

/-- Fold the signed Gauss-map read in the original chart's exact spatial grid and full-turn units. -/
public def gaussMapValue {spatialDepth : Nat}
    (saved : CurvatureObservation seed spatialDepth extraDepth quarter) : Rational :=
  (sumFin (fun row : Fin saved.cells.length => sumFin (fun column : Fin saved.cells.length =>
    let sample := (saved.samples.get row).get column
    (saved.cells.get row).signedLength * (saved.cells.get column).signedLength * sample.parameter.x *
      Cell.taggedReading quarter.cells sample.gaussMapPeriod))) / quarter.fullTurnDenominator

/-- The retained face value is precisely the original signed Gauss-map sum in full-turn units.

The equality keeps the original square tags, both derivative caches,
auxiliary cells, radial weights and original normalizer. It is an
identity of finite readings at every supplied depth.
-/
public theorem value_eq_gaussMap {spatialDepth : Nat}
    (saved : CurvatureObservation seed spatialDepth extraDepth quarter) :
    saved.value = saved.gaussMapValue := by
  unfold gaussMapValue
  rw [saved.value_eq]
  exact congrArg (fun value : Rational => value / quarter.fullTurnDenominator)
    (sumFin_congr fun row => sumFin_congr fun column =>
      ((saved.samples.get row).get column).term_eq_gaussMap)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

/-- The whole checked mesh reading folds the Gauss-map values on its own original face occurrences. -/
public theorem value_eq_gaussMap (saved : CurvatureReading prepared spatialDepth extraDepth quarter) :
    saved.value = sumFin (fun face : Fin prepared.flat.faceCount => (saved.faces.get face).2.gaussMapValue) :=
  saved.value_eq.trans (sumFin_congr fun face => (saved.faces.get face).2.value_eq_gaussMap)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
