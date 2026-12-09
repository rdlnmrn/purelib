module
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Region.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.Polynomial.Winding.Box.Region

import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Geometry.Rational.Box.Separation

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

section
public section

/-! # Winding comparisons and exact readback of isolated root states -/

namespace Purelib.RootIsolation.State.WindingOne.Comparison

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

/-- Winding-one states in a common winding-one box overlap, even at its boundary.

The two states may use different ambient line clearances. Their original boundary
clearances and closed containment in the owner suffice for finite winding additivity.
-/
theorem not_separated_inside_winding_one {p : CoefficientPolynomial} {ambient leftAmbient rightAmbient : Box}
    (input : FTA.Squarefree.Input p) (owner : WindingOneState p ambient)
    (left : WindingOneState p leftAmbient) (right : WindingOneState p rightAmbient)
    (leftInside : left.box.Refines owner.box) (rightInside : right.box.Refines owner.box) :
    ¬ left.box.Separated right.box := by
  let region {a : Box} (s : WindingOneState p a) (inside : s.box.Refines ambient) :
      Clearance.Box.Region.ClearRegion p ambient := ⟨s.box, inside, s.proper, s.clearance⟩
  have positive {a : Box} (s : WindingOneState p a) (inside : s.box.Refines ambient) :
      0 < Winding.Box.Basic.quadrupledBoxWinding p (region s inside).box := by
    change 0 < Winding.Box.Basic.quadrupledBoxWinding p s.box
    rw [s.rawWindingFour]
    decide
  exact Winding.Box.Region.not_separated_in_winding_one_region input (region owner owner.refinesAmbient)
    (region left (leftInside.trans owner.refinesAmbient)) (region right (rightInside.trans owner.refinesAmbient))
    owner.rawWindingFour (positive left _) (positive right _) leftInside rightInside

end Purelib.RootIsolation.State.WindingOne.Comparison

end

public section

namespace Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.Geometry.Rational
open Purelib.Polynomial

namespace WindingOneState

/-- All executable coordinates and clearance bounds of the same nominal winding-one state.

The polynomial and ambient box remain type indices. Every other state field
is a proof, so these nine rational readings determine the complete record.
-/
@[expose] def readings {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (current : WindingOneState p ambient) :=
  (current.box.xLower, current.box.xUpper, current.box.yLower, current.box.yUpper,
    current.clearance.bound, current.ambientLeftClearance.bound, current.ambientRightClearance.bound,
    current.ambientBottomClearance.bound, current.ambientTopClearance.bound)

/-- Equal complete executable readings identify the original two winding-one state records. -/
theorem eq_of_readings {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {left right : WindingOneState p ambient} (same : left.readings = right.readings) :
    left = right := by
  have xLower := congrArg (fun values => values.1) same
  have xUpper := congrArg (fun values => values.2.1) same
  have yLower := congrArg (fun values => values.2.2.1) same
  have yUpper := congrArg (fun values => values.2.2.2.1) same
  have boundary := congrArg (fun values => values.2.2.2.2.1) same
  have leftBound := congrArg (fun values => values.2.2.2.2.2.1) same
  have rightBound := congrArg (fun values => values.2.2.2.2.2.2.1) same
  have bottom := congrArg (fun values => values.2.2.2.2.2.2.2.1) same
  have top := congrArg (fun values => values.2.2.2.2.2.2.2.2) same
  rcases left with ⟨⟨_, _, _, _, _, _⟩, _, _, ⟨_, _, _⟩, _, ⟨_, _, _⟩, ⟨_, _, _⟩,
    ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rcases right with ⟨⟨_, _, _, _, _, _⟩, _, _, ⟨_, _, _⟩, _, ⟨_, _, _⟩, ⟨_, _, _⟩,
    ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  cases xLower
  cases xUpper
  cases yLower
  cases yUpper
  cases boundary
  cases leftBound
  cases rightBound
  cases bottom
  cases top
  rfl

/-- Compare every executable state field while preserving its original polynomial and ambient indices. -/
instance {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} :
    DecidableEq (WindingOneState p ambient) := fun left right =>
  if xLower : left.box.xLower = right.box.xLower then
    if xUpper : left.box.xUpper = right.box.xUpper then
      if yLower : left.box.yLower = right.box.yLower then
        if yUpper : left.box.yUpper = right.box.yUpper then
          if boundary : left.clearance.bound = right.clearance.bound then
            if leftBound : left.ambientLeftClearance.bound = right.ambientLeftClearance.bound then
              if rightBound : left.ambientRightClearance.bound = right.ambientRightClearance.bound then
                if bottom : left.ambientBottomClearance.bound = right.ambientBottomClearance.bound then
                  if top : left.ambientTopClearance.bound = right.ambientTopClearance.bound then
                    .isTrue (eq_of_readings
                      (congrArg₂ Prod.mk xLower
                        (congrArg₂ Prod.mk xUpper
                          (congrArg₂ Prod.mk yLower
                            (congrArg₂ Prod.mk yUpper
                              (congrArg₂ Prod.mk boundary
                                (congrArg₂ Prod.mk leftBound
                                  (congrArg₂ Prod.mk rightBound
                                    (congrArg₂ Prod.mk bottom
                                      top)))))))))
                  else .isFalse (fun equal =>
                    top (congrArg (fun current => current.ambientTopClearance.bound) equal))
                else .isFalse (fun equal =>
                  bottom (congrArg (fun current => current.ambientBottomClearance.bound) equal))
              else .isFalse (fun equal =>
                rightBound (congrArg (fun current => current.ambientRightClearance.bound) equal))
            else .isFalse (fun equal =>
              leftBound (congrArg (fun current => current.ambientLeftClearance.bound) equal))
          else .isFalse (fun equal =>
            boundary (congrArg (fun current => current.clearance.bound) equal))
        else .isFalse (fun equal =>
          yUpper (congrArg (fun current => current.box.yUpper) equal))
      else .isFalse (fun equal =>
        yLower (congrArg (fun current => current.box.yLower) equal))
    else .isFalse (fun equal =>
      xUpper (congrArg (fun current => current.box.xUpper) equal))
  else .isFalse (fun equal =>
    xLower (congrArg (fun current => current.box.xLower) equal))

end WindingOneState

end Purelib.RootIsolation.State.WindingOne.Basic

end
