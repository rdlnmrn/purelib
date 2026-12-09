module

public import Purelib.Riemann.RootContinuation.PowerEndpoints
public import Purelib.Riemann.RootContinuation.PowerSubdivision

/-!
# Clocks for a retained unit-move endpoint packet

The existing bridge, degree label, denominator and anchor index one shared
pre-clock payment and the resulting callback.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The existing paid clock selection on one exact retained move packet's bridge. -/
@[expose] public def EdgeMoveClocks
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Unit.Move.Path.Preparation.Prepared.Roots edge last.roots)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (packet : EdgeMoveEndpoints first last edge roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat) :=
  let sourceIndex := Fin.cast (Unit.Move.Frame.unitMoveCountEq source.unit target.unit degree degreeTwo).symm
    (Fin.cast (reference_degree target.value degree).symm label)
  AnchoredComparisonPreparation source.unit target.unit degree degreeTwo small sourceIndex packet.actualBridge
    denominator apart anchor requested initial

/-- Complete callable signature for the original packet's clock preparation. -/
@[expose] public def PrepareEdgeMoveClocks : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (sourceValue : UnitVertex) (_sourceSame : sourceValue = source)
    (targetValue : UnitVertex) (_targetSame : targetValue = target)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Unit.Move.Path.Preparation.Prepared.Roots edge last.roots)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (packet : EdgeMoveEndpoints first last edge roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ initial : Nat,
    EdgeMoveClocks first last edge roots label leftStart rightStart packet denominator apart anchor requested initial

/-- Prepare one paid clock search using the supplied packet and actual endpoint values.

Both supplied endpoint vertices are exact retained value readings of the
edge indices. The already stored bridge, denominator and anchor are passed
unchanged to the existing shared comparison preparation.
-/
public def prepareEdgeMoveClocks : PrepareEdgeMoveClocks := by
  intro source target degree degreeTwo small sourceValue sourceSame targetValue targetSame
    first last edge roots label leftStart rightStart packet denominator apart anchor requested positive initial
  subst source
  subst target
  exact prepareAnchoredComparisons sourceValue.unit targetValue.unit degree degreeTwo small _ packet.actualBridge
    denominator apart anchor requested positive initial

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
