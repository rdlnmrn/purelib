module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Quarter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-!
# Closed original circle source paths

The four original circle quarters use the actual consecutive axis bases.
The original endpoint equalities transport only their indices, preserving
all twelve original source programs and the supplied seed branch. The
resulting increment is read from the actual retained primitive path.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive (PrimitivePath)

/-- Continue a supplied original unit branch around four actual consecutive circle quarters.

The final input is the same original rational unit, but its continued
branch is retained separately. Exact endpoint transports preserve each
original chart and path cache; no output equivalence or winding is used
to identify branches. The dependent pair retains the final chart and
that same twelve-cell source primitive path.
-/
@[expose] def unitLoop (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) :
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output := by
  have firstPoint : (1 : Canonical) = (circle 1).point 0 := (circle_point_zero 1).symm
  let firstSource := seed.castExact firstPoint
  let first := quarter 1 (by decide) firstSource
  have secondPoint : (circle 1).point 1 = (circle Gaussian.Constants.imaginaryUnit).point 0 := by
    rw [circle_point_one, circle_point_zero, Gaussian.Basic.one_mul]
  let secondSource := first.1.castExact secondPoint
  let second := quarter Gaussian.Constants.imaginaryUnit (by decide) secondSource
  have thirdPoint : (circle Gaussian.Constants.imaginaryUnit).point 1 = (circle (-1)).point 0 := by
    rw [circle_point_one, circle_point_zero]
    decide
  let thirdSource := second.1.castExact thirdPoint
  let third := quarter (-1) (by decide) thirdSource
  have fourthPoint : (circle (-1)).point 1 = (circle (-Gaussian.Constants.imaginaryUnit)).point 0 := by
    rw [circle_point_one, circle_point_zero]
    decide
  let fourthSource := third.1.castExact fourthPoint
  let fourth := quarter (-Gaussian.Constants.imaginaryUnit) (by decide) fourthSource
  have closePoint : (circle (-Gaussian.Constants.imaginaryUnit)).point 1 = (1 : Canonical) := by
    rw [circle_point_one]
    decide
  let terminal := fourth.1.castExact closePoint
  let firstPath := first.2.castEndpoints (seed.castExact_output firstPoint) rfl
  let secondPath := second.2.castEndpoints (first.1.castExact_output secondPoint) rfl
  let thirdPath := third.2.castEndpoints (second.1.castExact_output thirdPoint) rfl
  let fourthPath := fourth.2.castEndpoints (third.1.castExact_output fourthPoint) rfl
  let path := ((firstPath.append secondPath).append thirdPath).append fourthPath
  exact ⟨terminal, path.castEndpoints rfl (fourth.1.castExact_output closePoint).symm⟩

/-- The closed original source path retains all twelve original source programs in their quarter order. -/
theorem unitLoop_programs_length (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) :
    (unitLoop seed).2.programs.length = 12 := by
  simp only [-eq_self, -iff_self, unitLoop, PrimitivePath.castEndpoints_programs, PrimitivePath.append_programs,
    List.length_append, quarter_programs_length]
  rfl

/-- Every original retained loop occurrence keeps its same actual singleton source cell at each stage.

The original endpoint transports and quarter concatenations preserve the
program list. Each displayed member is read through its same original
quarter's stored stage model; no quarter or source program is rebuilt.
-/
theorem unitLoop_model_singletons (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) :
    ∀ program, program ∈ (unitLoop seed).2.programs →
      ∀ stage, ∃ cell, (program.model stage).cells = [cell] := by
  intro program member stage
  dsimp only [unitLoop] at member
  rewrite [PrimitivePath.castEndpoints_programs, PrimitivePath.append_programs,
    PrimitivePath.append_programs, PrimitivePath.append_programs,
    PrimitivePath.castEndpoints_programs, PrimitivePath.castEndpoints_programs,
    PrimitivePath.castEndpoints_programs, PrimitivePath.castEndpoints_programs] at member
  rcases Membership.mem_append.mp member with member | member
  · rcases Membership.mem_append.mp member with member | member
    · rcases Membership.mem_append.mp member with member | member
      · exact quarter_model_singletons _ _ _ program member stage
      · exact quarter_model_singletons _ _ _ program member stage
    · exact quarter_model_singletons _ _ _ program member stage
  · exact quarter_model_singletons _ _ _ program member stage

/-- The actual twelve source-program model integrals repeat the same three genuine increments on each axis quarter. -/
theorem unitLoop_samples (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) (depth : Nat) :
    (unitLoop seed).2.programs.map (fun program => (program.model depth).integralSample) =
      let entries := [Local.Horner.Sample.sample (⟨0, 1 / 3⟩ : Canonical) depth,
        Local.Horner.Sample.sample (⟨0, 3 / 11⟩ : Canonical) depth,
        Local.Horner.Sample.sample (⟨0, 1 / 5⟩ : Canonical) depth]
      ((entries ++ entries) ++ entries) ++ entries := by
  simp only [-eq_self, -iff_self, unitLoop, PrimitivePath.castEndpoints_programs,
    PrimitivePath.append_programs, Data.List.Map.map_append, quarter_samples]
  rfl

/-- All twelve actual source programs retain whole-cell admission to their four supplied original circle differentials.

The four witnesses are the original ordered quarter program lists, with
their exact concatenation into the retained loop. Each quarter keeps the
same three restoring windows and original cell allowances.
-/
theorem unitLoop_admission (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Gaussian.Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Gaussian.Constants.imaginaryUnit))) :
    ∃ first second third fourth : List Integration.Program.Gaussian.Basic.RefinementProgram,
      (unitLoop seed).2.programs = ((first ++ second) ++ third) ++ fourth ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission firstDifferential program window.1 window.2)
        first [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission secondDifferential program window.1 window.2)
        second [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission thirdDifferential program window.1 window.2)
        third [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission fourthDifferential program window.1 window.2)
        fourth [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] := by
  let first := quarter 1 (by decide) (seed.castExact (circle_point_zero 1).symm)
  have secondPoint : (circle 1).point 1 = (circle Gaussian.Constants.imaginaryUnit).point 0 := by
    rw [circle_point_one, circle_point_zero, Gaussian.Basic.one_mul]
  let second := quarter Gaussian.Constants.imaginaryUnit (by decide) (first.1.castExact secondPoint)
  have thirdPoint : (circle Gaussian.Constants.imaginaryUnit).point 1 = (circle (-1)).point 0 := by
    rw [circle_point_one, circle_point_zero]
    decide
  let third := quarter (-1) (by decide) (second.1.castExact thirdPoint)
  have fourthPoint : (circle (-1)).point 1 = (circle (-Gaussian.Constants.imaginaryUnit)).point 0 := by
    rw [circle_point_one, circle_point_zero]
    decide
  let fourth := quarter (-Gaussian.Constants.imaginaryUnit) (by decide) (third.1.castExact fourthPoint)
  refine ⟨first.2.programs, second.2.programs, third.2.programs, fourth.2.programs, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [-eq_self, -iff_self, unitLoop, PrimitivePath.castEndpoints_programs, PrimitivePath.append_programs]
    rfl
  · exact quarter_admission _ _ _ firstDifferential
  · exact quarter_admission _ _ _ secondDifferential
  · exact quarter_admission _ _ _ thirdDifferential
  · exact quarter_admission _ _ _ fourthDifferential

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
