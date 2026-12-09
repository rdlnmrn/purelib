module

public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm

/-!
# The retained first sample of a paid orbit tail

The original comparison index determines the first sample and executable
tail agreement. The original orbit, bank and norm bounds determine the
exterior side of that same sample.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Geometry.Rational

/-- The original paid tail stays in the orbit and bank with the anchor separated.

The same paid comparison supplies the start and box containment. Its
sample floor holds at each actual tail index, including the first sample.
-/
private theorem OrbitFrameAnchor.tail_separation (sampler : GeometricApproximation) (paidIndex : Nat)
    (middle orbitBox bankBox : Box) (anchorRe floor : Rational)
    (secondStrict : middle.StrictInterior orbitBox)
    (paidInside : ∀ stage, paidIndex ≤ stage → middle.Contains (sampler.sample stage))
    (bankInside : ∀ point, orbitBox.StrictContains point → bankBox.Contains point)
    (paidFloor : ∀ stage, paidIndex ≤ stage → floor ≤ normSq (sampler.sample stage))
    (anchorSmall : 2 * anchorRe ^ 2 < floor) :
    ∀ stage, orbitBox.StrictContains ((sampler.tail paidIndex).sample stage) ∧
      bankBox.Contains ((sampler.tail paidIndex).sample stage) ∧
      2 * anchorRe ^ 2 < normSq ((sampler.tail paidIndex).sample stage) := by
  intro stage
  let later := max paidIndex stage
  have laterRead : Nat.max paidIndex stage = later := (Nat.Order.max_eq_natMax paidIndex stage).symm
  have paidLater : paidIndex ≤ later :=
    Eq.mp (congrArg (fun bound : Nat => paidIndex ≤ bound) laterRead) (Nat.Order.le_max_left paidIndex stage)
  have inMiddle : middle.Contains (sampler.sample later) := paidInside later paidLater
  have inOrbit : orbitBox.StrictContains (sampler.sample later) :=
    ⟨secondStrict.left.trans_le inMiddle.1, inMiddle.2.1.trans_lt secondStrict.right,
      secondStrict.bottom.trans_le inMiddle.2.2.1, inMiddle.2.2.2.trans_lt secondStrict.top⟩
  have separated : 2 * anchorRe ^ 2 < normSq (sampler.sample later) :=
    anchorSmall.trans_le (paidFloor later paidLater)
  exact ⟨inOrbit, bankInside (sampler.sample later) inOrbit, separated⟩

/-- The retained tail starts at the original paid comparison index. -/
private theorem OrbitFrameAnchor.paidFirst (sampler tail : GeometricApproximation) (paidIndex : Nat)
    (original : tail = sampler.tail paidIndex) : tail.sample 0 = sampler.sample paidIndex := by
  have indexRead : max paidIndex 0 = paidIndex :=
    (Nat.Order.max_eq_natMax paidIndex 0).trans (Nat.Order.max_zero paidIndex)
  exact (congrArg (fun value : GeometricApproximation => value.sample 0) original).trans
    ((sampler.tail_sample paidIndex 0).trans (congrArg sampler.sample indexRead))

/-- A sample beyond the squared cap bound lies outside that same centered cap. -/
private theorem OrbitFrameAnchor.outsideCap (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (separated : 2 * radius ^ 2 < normSq point) :
    ¬ (Box.symmetric radius positive.le).StrictContains point := by
  intro inside
  have upper : normSq point ≤ 2 * radius ^ 2 :=
    (Box.normSq_le_normSqBound inside.contains).trans_eq
      (Box.Square.Symmetric.Norm.symmetric_normSqBound radius positive.le)
  exact separated.not_ge upper

/-- Read the original comparison program for a retained clamped sampler tail. -/
private def retainedTailAgreement (sampler : GeometricApproximation) (index : Nat)
    (tail : {value : GeometricApproximation // value = sampler.tail index}) :
    Equivalent sampler.toApproximation tail.val.toApproximation :=
  Eq.mpr (congrArg (fun value : GeometricApproximation =>
    Equivalent sampler.toApproximation value.toApproximation) tail.property)
    (sampler.tail_equivalent index)

/-- The first sample, exterior side and agreement of the original paid tail.

The point reads the same sampler at the paid comparison's left index.
The agreement and the separation certify all samples of that same tail.
-/
@[expose] public def OrbitFrameAnchor.PaidObservation (sampler : GeometricApproximation) (paidIndex : Nat)
    (tail : {value : GeometricApproximation // value = sampler.tail paidIndex})
    (orbitBox bankBox : Box) (anchorRe : Rational) : Type :=
  (point : {value : Canonical // value = tail.val.sample 0 ∧ value = sampler.sample paidIndex}) ×
  (_exterior : Box.Square.ExteriorSelection anchorRe point.val) ×
  {_agreement : Equivalent sampler.toApproximation tail.val.toApproximation //
    ∀ stage, orbitBox.StrictContains (tail.val.sample stage) ∧
      bankBox.Contains (tail.val.sample stage) ∧ 2 * anchorRe ^ 2 < normSq (tail.val.sample stage)}

/-- Read the first paid sample and locate it outside the retained positive cap.

The supplied comparison, box inclusion and norm floor apply to all later
samples. The actual retained tail supplies the first sample and agreement.
-/
public def prepareOrbitFramePaidObservation (sampler : GeometricApproximation) (paidIndex : Nat)
    (tail : {value : GeometricApproximation // value = sampler.tail paidIndex})
    (sourceBox orbitBox bankBox : Box)
    (middle : {value : Box // sourceBox.StrictInterior value ∧ value.StrictInterior orbitBox})
    (anchorRe floor : Rational) (positive : 0 < anchorRe)
    (paidInside : ∀ stage, paidIndex ≤ stage → middle.val.Contains (sampler.sample stage))
    (bankInside : ∀ point, orbitBox.StrictContains point → bankBox.Contains point)
    (paidFloor : ∀ stage, paidIndex ≤ stage → floor ≤ normSq (sampler.sample stage))
    (anchorSmall : 2 * anchorRe ^ 2 < floor) :
    OrbitFrameAnchor.PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe := by
  let agreement := retainedTailAgreement sampler paidIndex tail
  have tailInside stage : orbitBox.StrictContains (tail.val.sample stage) ∧
      bankBox.Contains (tail.val.sample stage) ∧ 2 * anchorRe ^ 2 < normSq (tail.val.sample stage) := by
    have sampleRead := congrArg (fun approximation : GeometricApproximation => approximation.sample stage) tail.property
    exact Eq.mpr (congrArg (fun sample : Canonical =>
      orbitBox.StrictContains sample ∧ bankBox.Contains sample ∧ 2 * anchorRe ^ 2 < normSq sample) sampleRead)
      (OrbitFrameAnchor.tail_separation sampler paidIndex middle.val orbitBox bankBox
        anchorRe floor middle.property.2 paidInside bankInside paidFloor anchorSmall stage)
  let point := tail.val.sample 0
  have pointStage := OrbitFrameAnchor.paidFirst sampler tail.val paidIndex tail.property
  have outside := OrbitFrameAnchor.outsideCap anchorRe positive point (tailInside 0).2.2
  let exterior := Box.Square.locateExterior anchorRe positive point outside
  exact ⟨⟨point, rfl, pointStage⟩, exterior, agreement, tailInside⟩

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
