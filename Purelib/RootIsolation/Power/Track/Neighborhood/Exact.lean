module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.Polynomial.Clearance.Box.Interior
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Approximation.Gaussian.Sequence.Equivalence

/-!
# Power-root coordinates through a specified exact nonzero root

The exact root selects its original occurrence in one complete isolation.
An original refinement places that occurrence in the prescribed source
box. Continued coordinates over the radicand retain the same root track,
and the exact root lies strictly inside their paid inverse source.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

/-- The nonzero radicand observation belonging to the displayed exact power root. -/
@[expose] def exactRootObservation (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (degree : Nat.Positive.RootDegree) : ObservationNeighborhood coordinatePolynomial 0 :=
  ObservationNeighborhood.ofPoint coordinatePolynomial 0 (point ^ degree.value) (by
    rw [coordinatePolynomial_eval]
    exact Gaussian.Power.pow_ne_zero_direct point nonzero degree.value)

/-- A retained power-root occurrence and its paid coordinates through one exact point in a prescribed source box.

The coordinate polynomial makes the input parameter the actual radicand.
Both the retained initial occurrence and its smaller inverse source belong
to the same original track; the exact root remains strictly inside the
inverse source and the original occurrence refines the prescribed box.
-/
@[expose] def ExactRoot (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (degree : Nat.Positive.RootDegree) (target : Box) : Type :=
  (source : Realization coordinatePolynomial degree (exactRootObservation point nonzero degree)) ×
    PSigma fun (coordinates : Coordinates source.2.2) =>
      source.2.1.initial.box.Refines target ∧ coordinates.inverse.state.box.StrictContains point

namespace ExactRoot

variable {point : Gaussian.Basic.Canonical} {nonzero : point ≠ 0}
  {degree : Nat.Positive.RootDegree} {target : Box}

/-- The original ambient, selected power-root track and its positive radicand neighborhood. -/
@[expose] def source (root : ExactRoot point nonzero degree target) :
    Realization coordinatePolynomial degree (exactRootObservation point nonzero degree) := root.1

/-- The paid radicand coordinates retaining the selected original track and its inverse source. -/
@[expose] def coordinates (root : ExactRoot point nonzero degree target) : Coordinates root.source.2.2 := root.2.1

/-- The selected original source occurrence lies in the prescribed box. -/
theorem source_refines (root : ExactRoot point nonzero degree target) :
    root.source.2.1.initial.box.Refines target := root.2.2.1

/-- The exact selected root lies strictly inside its same retained inverse source. -/
theorem point_inside (root : ExactRoot point nonzero degree target) :
    root.coordinates.inverse.state.box.StrictContains point := root.2.2.2

/-- Construct radicand coordinates through the specified exact nonzero root inside the prescribed source box.

One complete isolation and elimination select the exact point's original
owner. One original refinement pays the target-box gap before the inverse
coordinates are prepared. Both root comparisons reuse that same retained
elimination, and boundary clearance certifies strict anchor containment.
-/
def ofPoint (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (target : Box) (strict : target.StrictContains point) : ExactRoot point nonzero degree target := by
  let site := exactRootObservation point nonzero degree
  let radicand := coordinatePolynomial.eval site.center
  have radicandSame : radicand = point ^ degree.value := coordinatePolynomial_eval _
  have radicandNonzero : radicand ≠ 0 := by
    rw [radicandSame]
    exact Gaussian.Power.pow_ne_zero_direct point nonzero degree.value
  let input := Power.Isolation.isolationInput radicandNonzero degree atLeastTwo
  let prepared := Residual.Global.Assignment.Preparation.ofInput input
  let exactPoint := GeometricApproximation.exact point
  have equation : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation exactPoint.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact radicand).name := by
    rw [radicandSame]
    exact (Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation exactPoint.toApproximation) (CoherentNamed.Coherence.exact point)
      (Geometric.exact_equivalent point).symm degree.value).trans
        (Name.Coherent.Power.namedPower_exact_equivalent point degree.value)
  let selected := Power.Localization.selectRoot radicandNonzero degree atLeastTwo prepared exactPoint equation
  let original := prepared.ownerTrack selected.1.2.owner
  have exactSamples : Equivalent exactPoint.toApproximation (Sequence.Constant.constantApproximation point) :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun _ => rfl)
  have originalRoot : Equivalent (CoherentRoot.approximation original)
      (Sequence.Constant.constantApproximation point) := selected.2.symm.trans exactSamples
  let refinement := RootIsolation.Track.Comparison.refineInside input prepared.elimination
    (.canonical prepared.elimination) original originalRoot target strict
  let track := original.startingAt refinement.val
  let neighborhood := Neighborhood.ofTrack site track atLeastTwo
  let coordinates := Coordinates.ofNeighborhood neighborhood
  let inverseTrack := track.startingAt coordinates.inverse.state
  have inverseRefines : inverseTrack.initial.box.Refines original.initial.box :=
    coordinates.inverse.refinesInitial.trans refinement.property.1
  have comparison := RootIsolation.Track.Comparison.approximationEquivalent_of_initial_refines input
    prepared.elimination (.canonical prepared.elimination) original inverseTrack inverseRefines 0 0
  have inverseRoot : Equivalent (CoherentRoot.approximation inverseTrack)
      (Sequence.Constant.constantApproximation point) :=
    ((CoherentRoot.approximation inverseTrack).tail_equivalent 0).symm.trans
      (comparison.symm.trans (((CoherentRoot.approximation original).tail_equivalent 0).trans originalRoot))
  have inside : coordinates.inverse.state.box.Contains point := inverseRoot.exact_inside_box _ (by
    intro index
    rw [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le inverseTrack (Nat.zero_le index)).contains
      (CoherentRoot.state inverseTrack index).box.contains_anchor)
  have equationAtPoint : (Polynomial.Power.Gaussian.rootPolynomial radicand degree).eval point = 0 := by
    rw [Polynomial.Power.Gaussian.rootPolynomial_eval, radicandSame, Gaussian.Basic.sub_self]
  exact ⟨⟨_, track, neighborhood⟩, coordinates, refinement.property.2.1,
    coordinates.inverse.state.clearance.root_strictContains inside equationAtPoint⟩

end ExactRoot

end Purelib.RootIsolation.Power.Track.Neighborhood
