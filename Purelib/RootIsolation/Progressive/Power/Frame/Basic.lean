module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Power.Gaussian.Reference
import Purelib.RootIsolation.Owner.Family.Basic
public import Purelib.RootIsolation.Owner.Family.FTA
public import Purelib.RootIsolation.Owner.Family.Transport
public import Purelib.RootIsolation.Power.Isolation
public import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Transport
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.Polynomial.Power.Gaussian

open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation

/-!
# Retained exact chamber frames for power polynomials

The exact coefficient table and independently isolated root-owner family
retain their common polynomial and finite degree through the original transports.
-/

namespace Purelib.RootIsolation.Progressive.Power.Frame.Basic

/-- Attach the exact coefficient table to a retained complete power-polynomial root result.

The retained reference table and independently computed root owners refer
to the same parameter and positive degree. Polynomial/count transports
retain those exact owners, their maximality and their coefficient allowances. -/
@[expose] public def fromResult
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (result : FTA.Squarefree.AdapterResult (Power.Gaussian.rootPolynomial parameter degree)) :
    Chamber.Frame.ChamberFrame where
  reference := Power.Gaussian.reference parameter degree
  chamber := by
    let rawOwners :=
      Owner.Family.Basic.OwnerFamily.ofResult result
    have countSame : (Power.Gaussian.rootPolynomial parameter degree).natDegree =
        (Power.Gaussian.reference parameter degree).degree := by
      rw [Power.Gaussian.rootPolynomial_degree,
        Power.Gaussian.reference_degree]
    let owners : Owner.Family.Basic.OwnerFamily
        (Power.Gaussian.reference parameter degree).polynomial
        (Power.Gaussian.reference parameter degree).degree :=
      Owner.Family.Transport.castOwnerFamilyFull
        (Power.Gaussian.reference_polynomial parameter degree).symm countSame rawOwners
    let squarefreeCertificate :=
      Power.Gaussian.referenceSquarefree parameterNonzero degree
    have tableDegreeAtLeastTwo :
        2 ≤ (Power.Gaussian.reference parameter degree).degree := by
      rw [Power.Gaussian.reference_degree]
      exact degreeAtLeastTwo
    exact
      { degreeAtLeastTwo := tableDegreeAtLeastTwo
        squarefree := squarefreeCertificate
        owners := owners
        referenceMaximality := by
          intro familyCount family pairwise
          let rawFamily : Fin familyCount →
              Track.Basic.WindingOneTrack
                (Power.Gaussian.rootPolynomial parameter degree)
                (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
                  (Power.Gaussian.rootPolynomial parameter degree)) := fun index =>
            Track.Transport.castWindingOneTrack
              (Power.Gaussian.reference_polynomial parameter degree)
              (congrArg Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
                (Power.Gaussian.reference_polynomial parameter degree))
              (family index)
          have rawPairwise : ∀ left right, left ≠ right →
              (rawFamily left).initial.box.Separated
                (rawFamily right).initial.box := by
            intro left right different
            simpa only [rawFamily,
              Track.Transport.castWindingOneTrack_initial_box] using
              pairwise left right different
          have bound := result.boxes.maximality rawFamily rawPairwise
          exact bound.trans_eq countSame }

/-- Construct the original coefficient-selected power-polynomial chamber frame.

The complete isolation is computed once and retained by `fromResult`.
Its ordered owners, finite maximality and coefficient allowances concern
that same original polynomial and degree.
-/
@[expose] public def chamberFrame
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chamber.Frame.ChamberFrame :=
  fromResult parameterNonzero degree degreeAtLeastTwo
    (Power.Isolation.isolationResult parameterNonzero degree degreeAtLeastTwo)

/-- A retained original complete result gives the same whole canonical chamber frame. -/
public theorem fromResult_eq_chamberFrame
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (result : FTA.Squarefree.AdapterResult (Power.Gaussian.rootPolynomial parameter degree))
    (same : result = Power.Isolation.isolationResult parameterNonzero degree degreeAtLeastTwo) :
    fromResult parameterNonzero degree degreeAtLeastTwo result =
      chamberFrame parameterNonzero degree degreeAtLeastTwo :=
  congrArg (fromResult parameterNonzero degree degreeAtLeastTwo) same

/-- The original chamber frame retains the independently computed power-family squarefree certificate.

Reading this field does not mathematically depend on the frame's separate
complete isolation result or root-owner family.
-/
public theorem chamberFrame_squarefree {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    (chamberFrame parameterNonzero degree degreeAtLeastTwo).chamber.squarefree =
      Power.Gaussian.referenceSquarefree parameterNonzero degree := rfl

/-- The constructed power-polynomial chamber frame retains the supplied root degree exactly.

The reference table has one exact state per original non-leading
coefficient. Its retained count is the same supplied positive root degree. -/
@[simp] public theorem chamberFrame_degree
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    (chamberFrame parameterNonzero degree degreeAtLeastTwo).degree =
      degree.value := by
  exact Power.Gaussian.reference_degree parameter degree

/-- The constructed chamber frame's polynomial is exactly the original power polynomial at the supplied parameter.

The reference table retains the exact original non-leading coefficient
list. Reading its monic polynomial gives the same parameter and degree
power polynomial used by the independently computed owners. -/
@[simp] public theorem chamberFrame_polynomial
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    (chamberFrame parameterNonzero degree degreeAtLeastTwo).polynomial =
      Power.Gaussian.rootPolynomial parameter degree := by
  exact Power.Gaussian.reference_polynomial parameter degree

/-- Reindexing the original power chamber retains the exact initial box of its original isolation track.

The coefficient-table degree and power-polynomial degree transport only
their original finite bounds. The owner box is still the same original
track box of the independently computed complete isolation.
-/
public theorem chamberFrame_owner_box
    {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ degree.value) (index : Fin degree.value) :
    ((chamberFrame nonzero degree atLeastTwo).owner
      (Fin.cast (chamberFrame_degree nonzero degree atLeastTwo).symm index)).box =
      ((Power.Isolation.isolationResult nonzero degree atLeastTwo).trackAt
        (Fin.cast (Polynomial.Power.Gaussian.rootPolynomial_degree parameter degree).symm index)).initial.box := by
  exact (Owner.Family.Transport.castOwnerFamilyFull_owner_box_target
    (Power.Gaussian.reference_polynomial parameter degree).symm
    ((Power.Gaussian.rootPolynomial_degree parameter degree).trans
      (Power.Gaussian.reference_degree parameter degree).symm)
    (Owner.Family.Basic.OwnerFamily.ofResult
      (Power.Isolation.isolationResult nonzero degree atLeastTwo))
    (Fin.cast (Power.Gaussian.reference_degree parameter degree).symm index)).trans
    (by rfl)

end Purelib.RootIsolation.Progressive.Power.Frame.Basic
