module

import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Fin
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths

/-!
# The original radial edge route inside one linear atlas face

Each route goes through the face's first corner, including the actual
apex of a reciprocal face. The two selected edge occurrences keep the
face's original ordered corners and direction.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.RadialRoute

open Purelib.Data.Fin (cases_induction)
open Purelib.Data.List.Membership (mem_singleton)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.JumpPaths

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Read the actual local clock of the radial route from the first corner.

A stationary route stays at radial zero. The two nonempty routes read
the original first side and the reversed closing side, respectively.
-/
@[expose] def clocks (position : Fin 3) (time : UnitParameter) : UnitParameter × UnitParameter :=
  if position.val = 0 then (⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩)
  else if position.val = 1 then sideClocks 0 time
  else sideClocks 2 (reverseTime time)

/-- The radial word from the first corner to an original corner of the same face.

The stationary route is empty. The second vertex uses the forward first
edge, and the third uses the reverse of the original closing edge.
-/
@[expose] def fromFirst (saved : LinearCharts curve degree) (face : Fin 6) (position : Fin 3) :
    List (OrientedEdge 5) :=
  if position.val = 0 then []
  else if position.val = 1 then [(saved.chartCorner (face, 0)).edge]
  else [(saved.chartCorner (face, 2)).edge.reverse]

/-- Each radial word joins the actual original first and selected corners. -/
theorem fromFirst_endpoints (saved : LinearCharts curve degree) (face : Fin 6) (position : Fin 3) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (fromFirst saved face position)
      (saved.chartCorner (face, 0)).vertex (saved.chartCorner (face, position)).vertex := by
  refine cases_induction ?_ (fun following => ?_) position
  · exact .nil _
  · refine cases_induction ?_ (fun remaining => ?_) following
    · exact .cons (.nil _)
    · refine cases_induction ?_ (fun empty => ?_) remaining
      · exact .cons (.nil _)
      · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Every signed radial edge lies in the original retained atlas source edges. -/
theorem fromFirst_supported (saved : LinearCharts curve degree) (face : Fin 6) (position : Fin 3) :
    CutPath.Supported Sphere.sourceEdges (fromFirst saved face position) := by
  have member (side : Fin 3) : (saved.chartCorner (face, side)).edge ∈ FaceCone.boundaryWord saved face :=
    mem_ofFn.mpr ⟨side, rfl⟩
  have one (side : Fin 3) : CutPath.Supported Sphere.sourceEdges [(saved.chartCorner (face, side)).edge] := by
    intro edge inside
    have actual : (saved.chartCorner (face, side)).edge = edge := (mem_singleton.mp inside).symm
    exact actual ▸ FaceCone.boundaryWord_supported saved face _ (member side)
  refine cases_induction ?_ (fun following => ?_) position
  · intro edge inside
    exact (List.not_mem_nil inside).elim
  · refine cases_induction ?_ (fun remaining => ?_) following
    · exact one 0
    · refine cases_induction ?_ (fun empty => ?_) remaining
      · exact CutPath.supported_reverse (one 2)
      · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Join two original corners by their signed radial occurrences through the same first corner. -/
@[expose] def word (saved : LinearCharts curve degree) (face : Fin 6) (first last : Fin 3) :
    List (OrientedEdge 5) :=
  CutPath.reverse (fromFirst saved face first) ++ fromFirst saved face last

/-- The radial route retains both original selected endpoint vertices. -/
theorem word_endpoints (saved : LinearCharts curve degree) (face : Fin 6) (first last : Fin 3) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (word saved face first last)
      (saved.chartCorner (face, first)).vertex (saved.chartCorner (face, last)).vertex :=
  (CutPath.reverse_endpoints (fromFirst_endpoints saved face first)).append
    (fromFirst_endpoints saved face last)

/-- The signed radial route uses only supported source edges of the saved atlas. -/
theorem word_supported (saved : LinearCharts curve degree) (face : Fin 6) (first last : Fin 3) :
    CutPath.Supported Sphere.sourceEdges (word saved face first last) :=
  CutPath.supported_append (CutPath.supported_reverse (fromFirst_supported saved face first))
    (fromFirst_supported saved face last)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.RadialRoute
