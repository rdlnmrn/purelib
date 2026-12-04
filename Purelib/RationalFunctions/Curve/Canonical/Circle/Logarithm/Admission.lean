module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Singleton admission of original circle logarithm sources

Original restoring-chart admission and the retained singleton cells give the
same programs their integration admission. Actual minus-imaginary integrand
scaling reads the real circle kernel, with the original restoring domains,
program occurrences and model allowances. The ordered quarter and loop laws
retain the original anchored paths rather than constructing another bank.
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
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive (PrimitivePath)

namespace RestoredAdmission

variable {base : Canonical} {differential : RationalCurve.Differential (circle base)}
variable {program : RefinementProgram} {anchor stop : Rational}

/-- Original restoring admission adopts the same retained singleton source cells and allowances. -/
theorem admits (admission : RestoredAdmission differential program anchor stop)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    program.Admits (fun parameter =>
      (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) :=
  RefinementProgram.Admits.ofCells program _ singletons
    (fun stage parameter lower upper => (admission stage parameter lower upper).2)

/-- Scaling the original singleton program by minus the imaginary unit admits its real restored turning coefficient.

The scaled cells and their paid residuals come from the same original
singleton program. No source stages, primitive paths or charts are rebuilt.
-/
theorem real_admits (admission : RestoredAdmission differential program anchor stop)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
      (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical)) := by
  apply ((admission.admits singletons).scale (⟨0, -1⟩ : Canonical)).congr
  intro parameter _ _
  apply Gaussian.Basic.ext
  · change (0 : Rational) * 0 - (-1) * _ = _
    ring1
  · change (0 : Rational) * _ + (-1) * 0 = 0
    ring1

/-- A nonzero original circle base identifies the actual real source coefficient with its original rational kernel.

The restoring denominator guard is recovered from the supplied admission's
actual domain evidence. The original differential pullback identifies the
coefficient throughout each retained source cell, including both endpoints.
-/
theorem real_kernel_admits (admission : RestoredAdmission differential program anchor stop)
    (baseNonzero : base ≠ 0)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
      (⟨stop * (kernel.eval (Gaussian.Cast.Path.ofCoordinate (parameter * stop))).re, 0⟩ : Canonical)) := by
  apply (admission.real_admits singletons).congr
  intro parameter lower upper
  have domain := (admission 0 parameter lower upper).1
  have guard : 1 - anchor * (parameter * stop) ≠ 0 := by
    intro zero
    apply domain
    rewrite [Parameter.restore_denominator, zero]
    rfl
  rewrite [restored_eta base baseNonzero differential anchor (parameter * stop) guard]
  rfl

end RestoredAdmission

/-- A retained restoring-word member has its own genuinely admitted purely imaginary coefficient. -/
private theorem imaginary_admits_member {base : Canonical}
    {differential : RationalCurve.Differential (circle base)}
    {programs : List RefinementProgram} {windows : List (Rational × Rational)}
    (admitted : List.Forall₂ (fun program window =>
      RestoredAdmission differential program window.1 window.2) programs windows)
    (program : RefinementProgram) (member : program ∈ programs)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    ∃ coefficient : Rational → Rational, program.Admits (fun time => (⟨0, coefficient time⟩ : Canonical)) := by
  induction admitted with
  | nil => cases member
  | @cons head window remaining rest paid tail retained =>
      cases member with
      | head => exact ⟨fun time => window.2 * restoredTurning base differential window.1 (time * window.2),
          paid.admits singletons⟩
      | tail _ present => exact retained present

/-- Every original loop occurrence retains its own purely imaginary source admission.

The four actual quarter differentials and original restoring admissions
supply the coefficient witnesses. The ordered original path and its
singleton model caches stay unchanged, including all axis seams and
repetitions. Neither a source comparison nor an integer is assumed.
-/
theorem unitLoop_imaginary_admits
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Gaussian.Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Gaussian.Constants.imaginaryUnit)))
    (program : RefinementProgram) (member : program ∈ (unitLoop seed).2.programs) :
    ∃ coefficient : Rational → Rational, program.Admits (fun time => (⟨0, coefficient time⟩ : Canonical)) := by
  have singletons := unitLoop_model_singletons seed program member
  obtain ⟨first, second, third, fourth, original, firstPaid, secondPaid, thirdPaid, fourthPaid⟩ :=
    unitLoop_admission seed firstDifferential secondDifferential thirdDifferential fourthDifferential
  rewrite [original] at member
  rcases Membership.mem_append.mp member with earlier | fourthMember
  · rcases Membership.mem_append.mp earlier with earlier | thirdMember
    · rcases Membership.mem_append.mp earlier with firstMember | secondMember
      · exact imaginary_admits_member firstPaid program firstMember singletons
      · exact imaginary_admits_member secondPaid program secondMember singletons
    · exact imaginary_admits_member thirdPaid program thirdMember singletons
  · exact imaginary_admits_member fourthPaid program fourthMember singletons

/-- Ordered original source occurrences inherit real kernel admission from their own singleton models. -/
private theorem real_kernel_admits_list {base : Canonical}
    {differential : RationalCurve.Differential (circle base)} (baseNonzero : base ≠ 0)
    {programs : List RefinementProgram} {windows : List (Rational × Rational)}
    (admitted : List.Forall₂ (fun program window =>
      RestoredAdmission differential program window.1 window.2) programs windows) :
    (∀ program, program ∈ programs → ∀ stage, ∃ cell, (program.model stage).cells = [cell]) →
      List.Forall₂ (fun program window =>
        (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
          (⟨window.2 * (kernel.eval (Gaussian.Cast.Path.ofCoordinate (parameter * window.2))).re, 0⟩ : Canonical)))
        programs windows := by
  induction admitted with
  | nil => intro _; exact .nil
  | @cons program window programs windows paid remaining inherited =>
    intro singletons
    exact .cons (paid.real_kernel_admits baseNonzero (singletons program (.head _)))
      (inherited (fun entry member => singletons entry (.tail _ member)))

/-- Every original quarter source occurrence admits the real kernel on its same ordered restoring window.

The exact three original program occurrences, original differential and
anchored quarter path are retained. Each admission reads its original
singleton model rather than constructing a replacement integration source.
-/
theorem quarter_real_kernel_admits (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : RationalCurve.Differential (circle base)) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
        (⟨window.2 * (kernel.eval (Gaussian.Cast.Path.ofCoordinate (parameter * window.2))).re, 0⟩ : Canonical)))
      (quarter base baseNonzero source).2.programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] :=
  real_kernel_admits_list baseNonzero (quarter_admission base baseNonzero source differential)
    (quarter_model_singletons base baseNonzero source)

/-- All twelve original loop sources admit the real kernel on their actual ordered three-window quarters.

The original supplied seed and four retained differentials determine the
same original anchored loop. Exact endpoint transports and concatenations
preserve its source occurrences; the result supplies integration admission
for their actual scaled models, including all axes and quarter endpoints.
-/
theorem unitLoop_real_kernel_admits
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Gaussian.Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Gaussian.Constants.imaginaryUnit))) :
    let windows : List (Rational × Rational) := [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]
    List.Forall₂ (fun program (window : Rational × Rational) =>
      (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
        (⟨window.2 * (kernel.eval (Gaussian.Cast.Path.ofCoordinate (parameter * window.2))).re, 0⟩ : Canonical)))
      (unitLoop seed).2.programs (((windows ++ windows) ++ windows) ++ windows) := by
  dsimp only [unitLoop]
  rewrite [PrimitivePath.castEndpoints_programs, PrimitivePath.append_programs,
    PrimitivePath.append_programs, PrimitivePath.append_programs,
    PrimitivePath.castEndpoints_programs, PrimitivePath.castEndpoints_programs,
    PrimitivePath.castEndpoints_programs, PrimitivePath.castEndpoints_programs]
  exact List.Append.forall₂_append
    (List.Append.forall₂_append
      (List.Append.forall₂_append
        (quarter_real_kernel_admits 1 (by decide) _ firstDifferential)
        (quarter_real_kernel_admits Gaussian.Constants.imaginaryUnit (by decide) _ secondDifferential))
      (quarter_real_kernel_admits (-1) (by decide) _ thirdDifferential))
    (quarter_real_kernel_admits (-Gaussian.Constants.imaginaryUnit) (by decide) _ fourthDifferential)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
