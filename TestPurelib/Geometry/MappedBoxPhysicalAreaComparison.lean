module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

/-! The mapped words use each original requested physical bank. -/

namespace TestPurelib.Geometry.MappedBoxPhysicalAreaComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane.Metric.Curvature.Values
open Purelib.Examples.RationalFunctions.MappedBoxSewing
open Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

example (saved : Refined.State 0) (width sourceAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    let actual := Refined.requested 0 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    (MappedOccurrences.pairs 0 actual.1.last).map Prod.fst = actual.1.last.val.bank.samples :=
  MappedOccurrences.pair_sources 0 _

example (saved : Refined.State 1) (width sourceAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    let actual := Refined.requested 1 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    (MappedOccurrences.pairs 1 actual.1.last).map Prod.fst = actual.1.last.val.bank.samples :=
  MappedOccurrences.pair_sources 1 _

/-- Both original initial banks have positive widths for the rate denominators. -/
example : 0 < (physical 0).bank.bound.width ∧ 0 < (Target.physical 0).bank.bound.width :=
  ⟨physical_width_positive 0, Target.physical_width_positive 0⟩

example : 0 < (physical 1).bank.bound.width ∧ 0 < (Target.physical 1).bank.bound.width :=
  ⟨physical_width_positive 1, Target.physical_width_positive 1⟩

/-- Each actual requested source occurrence has the explicit inverse-secant ceiling. -/
example (cell : Fin 2) (saved : Refined.State cell) (width sourceAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy)
    (index : Fin (Refined.requested cell saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive).1.last.val.bank.samples.length) :
    let actual := Refined.requested cell saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    ((1 : Rational) / ((1 + (MappedOccurrences.sample cell actual.1.last index).box.xLower) *
      (1 + (MappedOccurrences.sample cell actual.1.last index).box.xUpper)))⁻¹ ^ 2 ≤ 16 :=
  MappedOccurrences.secant_inverse_sq_le cell _ index

/-- The further target request retains its prior result and pays the supplied width. -/
example (cell : Fin 2) (width : Rational) (positive : 0 < width) :
    (Target.requested cell width positive).first = (Target.laterRequest cell).last ∧
      (Target.requested cell width positive).last.val.bank.bound.width < width :=
  ⟨Target.requested_first cell width positive, Target.requested_width cell width positive⟩

/-- Cell 0 pays the target density residual on its independently requested bank. -/
example (width : Rational) (positive : 0 < width)
    (sample : Area.Sample connectionExpressions)
    (member : sample ∈ (Target.requested 0 width positive).last.val.bank.samples)
    (point : Purelib.Geometry.Plane.Point Rational) (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (Target.integrand ⟨point.x, point.y⟩ + Target.physicalReading point) ^ 2 ≤ (sample.span / 4) ^ 2 ∧
      (sample.signed - Target.physicalReading point) ^ 2 ≤ (Target.factor 0 / 2 - 1) * sample.span ^ 2 :=
  Target.physical_payment 0 (Target.requested 0 width positive).last sample member point inside

/-- Cell 1 pays the target density residual on its independently requested bank. -/
example (width : Rational) (positive : 0 < width)
    (sample : Area.Sample connectionExpressions)
    (member : sample ∈ (Target.requested 1 width positive).last.val.bank.samples)
    (point : Purelib.Geometry.Plane.Point Rational) (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (Target.integrand ⟨point.x, point.y⟩ + Target.physicalReading point) ^ 2 ≤ (sample.span / 4) ^ 2 ∧
      (sample.signed - Target.physicalReading point) ^ 2 ≤ (Target.factor 1 / 2 - 1) * sample.span ^ 2 :=
  Target.physical_payment 1 (Target.requested 1 width positive).last sample member point inside

/-- Both image-box programs integrate their own target density. -/
example (cell : Fin 2) :
    Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates
      (Target.boundaries cell) Target.integrand (Target.scale cell) (Target.program cell) :=
  Target.integrates cell

/-- Cell 0 compares its target output with the same independently requested target bank. -/
example (width modelAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (modelPositive : 0 < modelAccuracy) (outputPositive : 0 < outputAccuracy) :
    let target := (Target.requested 0 width widthPositive).last
    Norm.Basic.normSq ((Target.outputBall 0 outputAccuracy outputPositive).center - ⟨-target.val.bank.signed, 0⟩) ≤
      8 * ((Target.preparation 0 target modelAccuracy modelPositive).radiusSq +
        (Target.outputBall 0 outputAccuracy outputPositive).radiusSq) + 2 * target.val.bank.bound.width ^ 2 :=
  Target.output_signed_error 0 _ modelAccuracy outputAccuracy modelPositive outputPositive

/-- Cell 1 compares its target output with the same independently requested target bank. -/
example (width modelAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (modelPositive : 0 < modelAccuracy) (outputPositive : 0 < outputAccuracy) :
    let target := (Target.requested 1 width widthPositive).last
    Norm.Basic.normSq ((Target.outputBall 1 outputAccuracy outputPositive).center - ⟨-target.val.bank.signed, 0⟩) ≤
      8 * ((Target.preparation 1 target modelAccuracy modelPositive).radiusSq +
        (Target.outputBall 1 outputAccuracy outputPositive).radiusSq) + 2 * target.val.bank.bound.width ^ 2 :=
  Target.output_signed_error 1 _ modelAccuracy outputAccuracy modelPositive outputPositive

/-- Cell 0 compares its own paid source output with its independently requested target bank. -/
example (saved : Refined.State 0) (width sourceAccuracy outputAccuracy targetWidth : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) (targetPositive : 0 < targetWidth) :
    let source := Refined.requested 0 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := (Target.requested 0 targetWidth targetPositive).last
    Norm.Basic.normSq (source.2.2.2.2.2.center - ⟨-target.val.bank.signed, 0⟩) ≤
      16 * (source.2.1.2.2.val.radiusSq + source.2.2.2.2.2.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 +
          2 * MappedOccurrences.rateBound 0 source.1.last target :=
  MappedOccurrences.requested_output_rate 0 saved width sourceAccuracy outputAccuracy targetWidth
    widthPositive sourcePositive outputPositive targetPositive

/-- Cell 1 compares its own paid source output with its independently requested target bank. -/
example (saved : Refined.State 1) (width sourceAccuracy outputAccuracy targetWidth : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) (targetPositive : 0 < targetWidth) :
    let source := Refined.requested 1 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := (Target.requested 1 targetWidth targetPositive).last
    Norm.Basic.normSq (source.2.2.2.2.2.center - ⟨-target.val.bank.signed, 0⟩) ≤
      16 * (source.2.1.2.2.val.radiusSq + source.2.2.2.2.2.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 +
          2 * MappedOccurrences.rateBound 1 source.1.last target :=
  MappedOccurrences.requested_output_rate 1 saved width sourceAccuracy outputAccuracy targetWidth
    widthPositive sourcePositive outputPositive targetPositive

/-- The original cell 0 retains independent source and target observations and their finite comparison. -/
example (saved : Refined.State 0)
    (width sourceAccuracy outputAccuracy targetWidth targetModelAccuracy targetOutputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy)
    (targetPositive : 0 < targetWidth) (targetModelPositive : 0 < targetModelAccuracy)
    (targetOutputPositive : 0 < targetOutputAccuracy) :
    let source := Refined.requested 0 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := Target.requestedReading 0 targetWidth targetModelAccuracy targetOutputAccuracy
      targetPositive targetModelPositive targetOutputPositive
    Norm.Basic.normSq (source.2.2.2.2.2.center - target.2.2.2.2.2.center) ≤
      2 * (16 * (source.2.1.2.2.val.radiusSq + source.2.2.2.2.2.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 +
        2 * MappedOccurrences.rateBound 0 source.1.last target.1.last +
        (8 * (target.2.1.radiusSq + target.2.2.2.2.2.radiusSq) + 2 * target.1.last.val.bank.bound.width ^ 2)) :=
  MappedOccurrences.requested_outputs_rate 0 saved width sourceAccuracy outputAccuracy targetWidth
    targetModelAccuracy targetOutputAccuracy widthPositive sourcePositive outputPositive targetPositive
    targetModelPositive targetOutputPositive

/-- The original cell 1 retains independent source and target observations and their finite comparison. -/
example (saved : Refined.State 1)
    (width sourceAccuracy outputAccuracy targetWidth targetModelAccuracy targetOutputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy)
    (targetPositive : 0 < targetWidth) (targetModelPositive : 0 < targetModelAccuracy)
    (targetOutputPositive : 0 < targetOutputAccuracy) :
    let source := Refined.requested 1 saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := Target.requestedReading 1 targetWidth targetModelAccuracy targetOutputAccuracy
      targetPositive targetModelPositive targetOutputPositive
    Norm.Basic.normSq (source.2.2.2.2.2.center - target.2.2.2.2.2.center) ≤
      2 * (16 * (source.2.1.2.2.val.radiusSq + source.2.2.2.2.2.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 +
        2 * MappedOccurrences.rateBound 1 source.1.last target.1.last +
        (8 * (target.2.1.radiusSq + target.2.2.2.2.2.radiusSq) + 2 * target.1.last.val.bank.bound.width ^ 2)) :=
  MappedOccurrences.requested_outputs_rate 1 saved width sourceAccuracy outputAccuracy targetWidth
    targetModelAccuracy targetOutputAccuracy widthPositive sourcePositive outputPositive targetPositive
    targetModelPositive targetOutputPositive

/-- A positive tolerance selects the original cell 0 source and independent target outputs. -/
example (saved : Refined.State 0) (tolerance : Rational) (positive : 0 < tolerance) :
    let source := MappedOccurrences.selectedSource 0 saved tolerance positive
    let target := MappedOccurrences.selectedTarget 0 tolerance positive
    Norm.Basic.normSq (source.2.2.2.2.2.center - target.2.2.2.2.2.center) < tolerance :=
  MappedOccurrences.selected_outputs_close 0 saved tolerance positive

/-- A positive tolerance selects the original cell 1 source and independent target outputs. -/
example (saved : Refined.State 1) (tolerance : Rational) (positive : 0 < tolerance) :
    let source := MappedOccurrences.selectedSource 1 saved tolerance positive
    let target := MappedOccurrences.selectedTarget 1 tolerance positive
    Norm.Basic.normSq (source.2.2.2.2.2.center - target.2.2.2.2.2.center) < tolerance :=
  MappedOccurrences.selected_outputs_close 1 saved tolerance positive


/-- Cell 0 compares the original area programme with its independent image-box programme. -/
example : Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
    (areaPrograms.get 0).output.name (Target.program 0).output.name :=
  MappedOccurrences.program_outputs_equivalent 0

/-- Cell 1 compares the original area programme with its independent image-box programme. -/
example : Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
    (areaPrograms.get 1).output.name (Target.program 1).output.name :=
  MappedOccurrences.program_outputs_equivalent 1

end TestPurelib.Geometry.MappedBoxPhysicalAreaComparison
