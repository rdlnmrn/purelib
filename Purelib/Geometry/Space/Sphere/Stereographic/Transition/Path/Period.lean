module

import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Source
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Tactic.Ring

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Operational source periods of the actual overlap frame trace

The same ordered source occurrences supply real circle models by scaling
with minus the imaginary unit and physical frame models by scaling with
twice the imaginary unit. Exact original model samples derive their signed
operational comparison. The separately cached original frame scan supplies
the matching integer only after this source/geometry comparison is proved.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Program
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The actual two scalar actions differ by the derived real factor minus two. -/
private theorem physical_scalar (value : Canonical) :
    (⟨0, 2⟩ : Canonical) * value = -((⟨0, -1⟩ : Canonical) * value + ⟨0, -1⟩ * value) := by
  apply Basic.ext
  · change 0 * value.re - 2 * value.im = -((0 * value.re - -1 * value.im) + (0 * value.re - -1 * value.im))
    ring1
  · change 0 * value.im + 2 * value.re = -((0 * value.im + -1 * value.re) + (0 * value.im + -1 * value.re))
    ring1

/-- The same original ordered program occurrences have the derived physical-frame versus real-circle sample identity. -/
private theorem source_samples (programs : List RefinementProgram) (stage : Nat) :
    programs.foldr (fun program total => ((program.scale ⟨0, 2⟩).model stage).integralSample + total) 0 =
      -(programs.foldr (fun program total => ((program.scale ⟨0, -1⟩).model stage).integralSample + total) 0 +
        (programs.foldr (fun program total => ((program.scale ⟨0, -1⟩).model stage).integralSample + total) 0 +
          0)) := by
  induction programs with
  | nil => change (0 : Canonical) = -(0 + (0 + 0)); ring1
  | cons program remaining induction =>
    dsimp only [List.foldr_cons]
    rewrite [RefinementProgram.scale_integralSample, RefinementProgram.scale_integralSample,
      physical_scalar, induction]
    ring1

/-- The actual physical frame-source output is minus twice the actual real circle-source output.

The supplied output names retain their original program-sum interpretations.
Both supplied geometric views read the same ordered original source models;
their exact scalar sample law derives the operational signed factor. No
period value, winding or unit-exponential premise enters this construction.
-/
def source_period (programs : List RefinementProgram) (physical circle : CoherentNamed)
    (physicalView circleView : GeometricApproximation)
    (physicalEquivalent : Equivalence.NamedEquivalent physical.name (geometricNamed physicalView).name)
    (circleEquivalent : Equivalence.NamedEquivalent circle.name (geometricNamed circleView).name)
    (physicalSamples : ∀ stage, physicalView.sample stage = programs.foldr (fun program total =>
      ((program.scale ⟨0, 2⟩).model stage).integralSample + total) 0)
    (circleSamples : ∀ stage, circleView.sample stage = programs.foldr (fun program total =>
      ((program.scale ⟨0, -1⟩).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent physical.name (intMultiple (-2) circle).name := by
  let twice := circleView.add (circleView.add (GeometricApproximation.exact 0))
  have once := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd circle
    (CoherentNamed.Coherence.exact 0) circleView (GeometricApproximation.exact 0) circleEquivalent
    (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0).symm
  have both := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd circle
    (natMultiple 1 circle) circleView (circleView.add (GeometricApproximation.exact 0)) circleEquivalent once
  have negative := Geometric.Coherent.Comparison.coherentNeg_equivalent_geometricNeg
    (natMultiple 2 circle) twice both
  have samples : ∀ stage, physicalView.sample stage = twice.neg.sample stage := by
    intro stage
    change physicalView.sample stage = -(circleView.sample stage + (circleView.sample stage + 0))
    rewrite [physicalSamples stage, circleSamples stage]
    exact source_samples programs stage
  have compared := Comparison.geometricNamed_equivalent_of_samples_close physicalView twice.neg 0 (by decide) (by
    intro stage
    rewrite [samples stage, Basic.sub_self, Norm.Basic.normSq_zero,
      quarterRadius_eq_mul_pow,
      Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
    exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  exact physicalEquivalent.trans (compared.trans negative.symm)

/-- The physical frame-source period has the same signed multiplier as the separately cached original frame scan.

The original comparison bank and its cached integer remain supplied. The
minus-two source factor is derived first from actual admitted source model
scaling. The original independent scanner then identifies that same factor;
no desired integral is used to choose a winding or correction.
-/
def scanned_period {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
    {edges : Edges preparations} (comparisons : Comparisons edges) (winding : Int)
    (winding_eq : winding = comparisons.wholeCrossings)
    (programs : List RefinementProgram) (physical circle : CoherentNamed)
    (physicalView circleView : GeometricApproximation)
    (physicalEquivalent : Equivalence.NamedEquivalent physical.name (geometricNamed physicalView).name)
    (circleEquivalent : Equivalence.NamedEquivalent circle.name (geometricNamed circleView).name)
    (physicalSamples : ∀ stage, physicalView.sample stage = programs.foldr (fun program total =>
      ((program.scale ⟨0, 2⟩).model stage).integralSample + total) 0)
    (circleSamples : ∀ stage, circleView.sample stage = programs.foldr (fun program total =>
      ((program.scale ⟨0, -1⟩).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent physical.name (intMultiple winding circle).name := by
  have count : winding = -2 := winding_eq.trans comparisons.wholeCrossings_eq
  cases count
  exact source_period programs physical circle physicalView circleView physicalEquivalent circleEquivalent
    physicalSamples circleSamples

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
