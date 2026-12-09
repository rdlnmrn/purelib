module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Observation.Collar
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment

/-!
# The original paid observation's route from its moving tail to the collar rim

The first segment interpolates the actual retained tail to its saved
rational observation. The second segment uses the same selected collar
edge and exact join. Endpoint clocks return the original input values.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidObservation

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)

variable {sampler : GeometricApproximation} {paidIndex : Nat}
  {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}}
  {orbitBox bankBox : Box} {anchorRe : Rational}

/-- Interpolate the same paid geometric tail to the exact saved rational observation. -/
@[expose] public def toPointInput (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    (time : Rational) : GeometricApproximation :=
  if time = 0 then tail.val
  else if time = 1 then GeometricApproximation.exact observation.1.val
  else
    let fixed := GeometricApproximation.exact observation.1.val
    let clock := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate time)
    tail.val.add (clock.mul (fixed.sub tail.val))

/-- Clock zero returns the original paid tail value. -/
public theorem toPointInput_start (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe) :
    toPointInput observation 0 = tail.val := by
  unfold toPointInput
  exact ite_eq_left (show (0 : Rational) = 0 from rfl)

/-- Clock one returns the exact original saved observation. -/
public theorem toPointInput_finish (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe) :
    toPointInput observation 1 = GeometricApproximation.exact observation.1.val := by
  unfold toPointInput
  rewrite [ite_eq_right (by decide : (1 : Rational) ≠ 0)]
  exact ite_eq_left (show (1 : Rational) = 1 from rfl)

/-- Every sample of the moving connector is the affine reading of the two original endpoints. -/
public theorem toPointInput_sample (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    (time : Rational) (stage : Nat) :
    (toPointInput observation time).sample stage =
      Affine.line (tail.val.sample stage) (observation.1.val - tail.val.sample stage) time := by
  by_cases first : time = 0
  · subst time
    exact (congrArg (fun value : GeometricApproximation => value.sample stage)
      (toPointInput_start observation)).trans
      (Affine.line_zero (tail.val.sample stage) (observation.1.val - tail.val.sample stage)).symm
  by_cases last : time = 1
  · subst time
    exact (congrArg (fun value : GeometricApproximation => value.sample stage)
      (toPointInput_finish observation)).trans
      ((GeometricApproximation.exact_sample observation.1.val stage).trans
        (Affine.line_one (tail.val.sample stage) observation.1.val).symm)
  · rw [toPointInput, ite_eq_right first, ite_eq_right last, GeometricApproximation.add_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.sub_sample,
      GeometricApproximation.exact_sample (Gaussian.Cast.Path.ofCoordinate time) stage,
      GeometricApproximation.exact_sample observation.1.val stage, Affine.line]

/-- The entire moving connector stays in the same paid orbit box. -/
public theorem toPointInput_orbit (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    orbitBox.Contains ((toPointInput observation time).sample stage) := by
  have first := (observation.2.2.property stage).1.contains
  have last : orbitBox.Contains observation.1.val :=
    Eq.mpr (congrArg orbitBox.Contains observation.1.property.1) (observation.2.2.property 0).1.contains
  rw [toPointInput_sample]
  exact Box.contains_line first last unit

/-- The entire moving connector stays in the same retained bank box. -/
public theorem toPointInput_bank (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    bankBox.Contains ((toPointInput observation time).sample stage) := by
  have first := (observation.2.2.property stage).2.1
  have last : bankBox.Contains observation.1.val :=
    Eq.mpr (congrArg bankBox.Contains observation.1.property.1) (observation.2.2.property 0).2.1
  rw [toPointInput_sample]
  exact Box.contains_line first last unit

variable {sheets : Nat} {input : CoprimeCurve sheets} {sheet : Fin sheets}
  {components : Components input.toCurve}
  {anchored : {value : Anchored input sheet // value.val.loop = components.loop}} {contactStart : Nat}

/-- Run the moving connector followed by the original selected collar segment.

The first half uses the retained tail-to-observation path. The second half
uses the original collar edge choice and its ordered clock.
-/
@[expose] public def toRimInput (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchored.val.val.point.re)
    (time : Rational) : GeometricApproximation :=
  if time ≤ 1 / 2 then toPointInput observation (2 * time)
  else
    let selected := collarSelection observation contact.1.val contact.1.property.2.1
    contact.2.1.exteriorRadialInput selected (2 * time - 1)

/-- The full rim route starts at the original paid tail value. -/
public theorem toRimInput_start (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchored.val.val.point.re) :
    toRimInput contact observation 0 = tail.val := by
  unfold toRimInput
  exact (ite_eq_left (by decide : (0 : Rational) ≤ 1 / 2)).trans
    ((congrArg (toPointInput observation) (by decide : (2 : Rational) * 0 = 0)).trans
      (toPointInput_start observation))

/-- The two original half routes share one identical exact sampled input. -/
public theorem toRimInput_join (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchored.val.val.point.re) :
    let selected := collarSelection observation contact.1.val contact.1.property.2.1
    toRimInput contact observation (1 / 2) = contact.2.1.exteriorRadialInput selected 0 := by
  let selected := collarSelection observation contact.1.val contact.1.property.2.1
  have first : toRimInput contact observation (1 / 2) = GeometricApproximation.exact observation.1.val := by
    unfold toRimInput
    exact (ite_eq_left (Rat.Fraction.Order.Basic.le_refl (1 / 2 : Rational))).trans
      ((congrArg (toPointInput observation) (by decide : (2 : Rational) * (1 / 2) = 1)).trans
        (toPointInput_finish observation))
  exact first.trans (contact.2.1.exteriorRadialInput_start selected).symm

/-- The full route finishes on the same original selected rim edge and side clock. -/
public theorem toRimInput_finish (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchored.val.val.point.re) :
    let selected := collarSelection observation contact.1.val contact.1.property.2.1
    toRimInput contact observation 1 = contact.2.1.outerEdgeInput selected.1 selected.2.val.2 := by
  let selected := collarSelection observation contact.1.val contact.1.property.2.1
  simpa only [toRimInput, ite_eq_right (by decide : ¬ (1 : Rational) ≤ 1 / 2),
    (by decide : (2 : Rational) * 1 - 1 = 1)] using contact.2.1.exteriorRadialInput_finish selected

end OrbitFrameAnchor.PaidObservation
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
