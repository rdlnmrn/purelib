module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Observation
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Cut
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Geodesic
import Purelib.RationalFunctions.Curve.Differential.Reversal
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Original physical endpoint directions of a sewn strip -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat} {strips : Fin bankCount → GraphStrip}
  {cuts : Fin bankCount → List Rational} {points : Fin vertexCount → Point Rational}
  {layout : Sewing strips cuts points} {identifications : layout.Identifications}
  {parameter : Rational}

/-- The original outgoing ray uses the physical start tangent of the retained directed quotient jet. -/
@[expose] public def EdgeJetBank.outgoingVelocity (jets : EdgeJetBank layout) (corner : Corner layout.triangulation) :
    Pair Rational parameter :=
  let original := (jets.atCorner corner).first.tangent 0
  ⟨original.re, original.im⟩

/-- The original backwards incoming ray negates the same original previous edge's physical terminal tangent. -/
@[expose] public def EdgeJetBank.backwardsVelocity (jets : EdgeJetBank layout) (corner : Corner layout.triangulation) :
    Pair Rational parameter :=
  let original := (jets.atCorner corner.previous).first.tangent 1
  ⟨-original.re, -original.im⟩

/-- Actual checked seam reversal joins the physical endpoint rays of consecutive original link occurrences.

The oriented successor crosses the outgoing edge of the first occurrence.
The exact reversed curve law identifies that velocity with the backwards
incoming ray of the second occurrence, on the original jets and clocks.
-/
public theorem Preparation.endpoint_velocities_join (prepared : layout.Preparation identifications)
    (accepted : prepared.Accepted) (jets : EdgeJetBank layout) (first last : Corner layout.triangulation)
    (successor : layout.incidence.property.successor first = some last) :
    jets.outgoingVelocity (parameter := parameter) first = jets.backwardsVelocity (parameter := parameter) last := by
  let incoming := jets.atCorner last.previous
  let outgoing := jets.atCorner first
  have pairing : layout.incidence.property.mate last.previous = some first :=
    layout.incidence.property.predecessor_successor first last successor
  have read := RationalCurve.Differential.tangent_of_interval_reversal incoming.first outgoing.first
    (prepared.edgeJets_reversed accepted pairing incoming outgoing) 0 (by decide +kernel) (by decide +kernel)
  rw [show (1 : Rational) - 0 = 1 from by decide +kernel] at read
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational parameter)) read

/-- The original sewn seam joins the corresponding normalized endpoint directions when both rays exist. -/
public theorem Preparation.endpoint_directions_join (prepared : layout.Preparation identifications)
    (accepted : prepared.Accepted) (jets : EdgeJetBank layout) (first last : Corner layout.triangulation)
    (successor : layout.incidence.property.successor first = some last)
    (outgoing : jets.outgoingVelocity (parameter := parameter) first ≠ 0)
    (backwards : jets.backwardsVelocity (parameter := parameter) last ≠ 0) :
    Direction.ofPair (jets.outgoingVelocity first) outgoing =
      Direction.ofPair (jets.backwardsVelocity last) backwards :=
  Direction.ext (congrArg Direction.normalizedPair
    (prepared.endpoint_velocities_join accepted jets first last successor))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
