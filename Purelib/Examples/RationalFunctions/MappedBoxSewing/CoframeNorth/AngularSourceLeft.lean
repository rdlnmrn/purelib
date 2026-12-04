module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgramme

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source.Left

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Jacobian.Boundary
open Jacobian.Boundary.SurfaceReference

/-- The same original constant-ray coefficient tables give both true transverse first jets on the initial boundary. -/
private theorem initial_first (time : Rational) (axis : Fin 2) :
    ((first.get 1).get axis).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  have actual := Grid.Matrix.coefficients_initial_partial matrix (sourceVelocities.get 1) time axis
  change ((coordinates axis).derivative 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 at actual
  rewrite [first_equations 1 axis]
  rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
  · rewrite [Point.environment_zero]
    dsimp only [image]
    rewrite [RationalFunction.derivative_eval_ofPolynomial]
    exact actual
  · rewrite [Point.environment_one]
    dsimp only [image]
    rewrite [RationalFunction.derivative_eval_ofPolynomial]
    exact actual

/-- Actual quotient/jet readback derives zero of the same angular coefficient on its entire initial boundary. -/
private theorem initial_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (forms.get 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  have inside : Box.unit.Contains (⟨0, time⟩ : Canonical) :=
    ⟨(show (0 : Rational) ≤ 0 by decide), (show (0 : Rational) ≤ 1 by decide), lower, upper⟩
  have actual := FrameChange.formOfFirst_eval image first first_equations norm
    (⟨0, time⟩ : Point Rational) (image_defined _) (norm_defined _) (norm_nonzero _ inside) 1
  rewrite [← form_original 1, initial_first time 0, initial_first time 1] at actual
  exact actual.trans ((congrArg (fun value : Rational => value /
    norm.eval (Point.environment (⟨0, time⟩ : Point Rational)))
      (show (image.eval (⟨0, time⟩ : Point Rational)).x * 0 -
        (image.eval (⟨0, time⟩ : Point Rational)).y * 0 = 0 by ring1)).trans (Fraction.Field.zero_div_direct _))

/-- The descending left occurrence retains its real negative speed and actual zero angular coefficient. -/
private theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.leftCoefficient Box.unit (forms.get 1) time = (0 : Canonical) := by
  have afterZero := Arithmetic.sub_nonneg_direct upper
  have beforeOne : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have actual := initial_coefficient (1 - time) afterZero beforeOne
  dsimp only [Box.leftCoefficient, Box.unit]
  rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time by ring1]
  change (⟨((0 : Rational) - 1) * (forms.get 1).eval
    (Point.environment (⟨0, 1 - time⟩ : Point Rational)), 0⟩ : Canonical) = 0
  rewrite [actual]
  apply Gaussian.Basic.ext <;> change (0 : Rational) = 0 <;> rfl

/-- Adopt the same original physical stationary side2 programme, retaining its actual source parent. -/
public abbrev program := (PhysicalSources.source false 2).program

/-- Adopt the same complete original stationary observation with its original output, geometry and controller. -/
public abbrev observation : program.Observation := PhysicalSources.Relative.physicalObservations.get 2

/-- The original stationary jet proof admits that same saved programme to actual zero. -/
public theorem stationary_admitted : program.Admits (fun _ => (0 : Canonical)) :=
  (PhysicalSources.Side.admitted 2).congr
    (fun time _ _ => NativeFrame.Sides.Radial.Programme.stationary_original_zero time)

/-- Genuine signed coefficient equality admits the SAME saved stationary programme to the actual coframe left side. -/
public theorem admitted : program.Admits (Box.leftCoefficient Box.unit (forms.get 1)) :=
  stationary_admitted.congr (fun time lower upper => (coefficient time lower upper).symm)

/-- The complete original stationary observation is retained literally, rather than completed a second time. -/
private theorem observation_original : HEq observation (PhysicalSources.Relative.physicalObservations.get 2) := by rfl

end Coframe.North.Angular.Source.Left

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
