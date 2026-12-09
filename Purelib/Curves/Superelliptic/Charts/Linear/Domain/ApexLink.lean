module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath
public import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Topology.Surface.Triangulation.Link

/-!
# The original apex occurrences joining two independently selected rays

The actual successor crosses the original radial side mate and advances
to the first corner of the next fan face. A finite traversal keeps every
original signed cell, including the wraparound contact.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Triangulation (Corner Incidence)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

namespace ApexLink

/-- The original apex corner in the given one of the four reciprocal faces. -/
@[expose] def corner (saved : LinearCharts curve degree) (side : Fin 4) : Corner saved.indexed.triangulation :=
  saved.chartCorner (Sphere.infinityIndex side, 0)

/-- Each selected fan corner retains the same original atlas apex vertex. -/
theorem corner_vertex (saved : LinearCharts curve degree) (side : Fin 4) :
    (corner saved side).vertex = Sphere.apex := by
  let index := Fin.cast Sphere.triangles_length.symm (Sphere.infinityIndex side)
  have actual := (saved.indexed.triangulation_faces index).trans
    ((saved.face_eq (Sphere.infinityIndex side)).trans (Sphere.infinity_face side))
  exact congrArg OrientedTriangle.first actual

/-- The actual original successor at the apex uses the next cyclic fan face. -/
theorem successor_corner (saved : LinearCharts curve degree) (side : Fin 4) :
    saved.prepareTopology.2.property.incidence.successor (corner saved side) =
      some (corner saved (Successor.cyclicSuccessor (by decide) side)) :=
  congrArg (Option.map Corner.next) (saved.prepareTopology_pair_mate (.inr (.inl side)) false)

/-- Cross the original radial incidence, retaining its exact original signed cell. -/
def step (saved : LinearCharts curve degree) (side : Fin 4) :
    Incidence.Path saved.prepareTopology.2.property.incidence (corner saved side)
      (corner saved (Successor.cyclicSuccessor (by decide) side)) :=
  .cons (Incidence.Crossing.ofSuccessor _ (successor_corner saved side)) (.nil _)

/-- The four actual fan positions are reached within three forward apex steps. -/
private theorem cyclic_positions (first last : Fin 4) :
    let next := Successor.cyclicSuccessor (by decide : 0 < 4)
    first = last ∨ next first = last ∨ next (next first) = last ∨ next (next (next first)) = last := by
  revert first last
  decide

/-- Join any two selected original fan occurrences while keeping their same apex vertex.

The retained clockwise traversal uses the original atlas incidence and
each of its exact signed radial cells in order.
-/
def between (saved : LinearCharts curve degree) (first last : Fin 4) :
    Incidence.Path saved.prepareTopology.2.property.incidence (corner saved first) (corner saved last) := by
  let next := Successor.cyclicSuccessor (by decide : 0 < 4)
  let second := next first
  let third := next second
  let fourth := next third
  by_cases firstRead : first = last
  · exact (Incidence.Path.nil (corner saved first)).cast rfl (congrArg (corner saved) firstRead)
  · by_cases secondRead : second = last
    · exact (step saved first).cast rfl (congrArg (corner saved) secondRead)
    · by_cases thirdRead : third = last
      · exact ((step saved first).append (step saved second)).cast rfl (congrArg (corner saved) thirdRead)
      · have fourthRead : fourth = last :=
          (cyclic_positions first last).elim (fun same => (firstRead same).elim)
            (fun rest => rest.elim (fun same => (secondRead same).elim)
              (fun rest => rest.elim (fun same => (thirdRead same).elim) id))
        exact ((step saved first).append ((step saved second).append (step saved third))).cast rfl
          (congrArg (corner saved) fourthRead)

end ApexLink

namespace ApexPath.Prepared

variable {saved : LinearCharts curve degree} {first last : Canonical}

/-- The incoming and outgoing rays use these same actual signed apex incidences. -/
def apexRoute (saved : LinearCharts curve degree) (prepared : Prepared saved first last) :
    Incidence.Path saved.prepareTopology.2.property.incidence (ApexLink.corner saved prepared.1.1)
      (ApexLink.corner saved prepared.2.1) :=
  ApexLink.between saved prepared.1.1 prepared.2.1

end ApexPath.Prepared

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
