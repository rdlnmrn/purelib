module

public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric.Connection
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Directed seam derivatives of polynomial implicit section faces

The original manifold mate identifies the three controls on the
directed quadratic side. The ambient derivatives therefore determine
the same speed and opposite ambient turning numerators on those two sides.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace

open Purelib.Approximation.Rational.Bernstein
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth : Nat} {proposal : MeshProposal prepared.flat.source}

/-- The two actual matched sides have opposite ambient velocities and equal ambient acceleration.

Both sides differentiate their own retained polynomial restrictions. The
mesh's existing mate determines the direction reversal and all three
control correspondences, including the interpolated midpoint.
-/
public theorem mate_derivatives (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    (clock : Rational) :
    left.controls.velocityOnEdge original.position clock =
        (right.controls.velocityOnEdge paired.position (1 - clock)).scale (-1) ∧
      left.controls.accelerationOnEdge original.position =
        right.controls.accelerationOnEdge paired.position := by
  obtain ⟨start, middle, finish⟩ := mate_controls mesh original paired matched left right
  exact left.controls.reversedEdgeDerivatives right.controls original.position paired.position
    start middle finish clock

/-- Both original induced metrics read the same squared speed in their own directed edge clocks. -/
public theorem mate_metricQuadrance (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    (clock : Rational) :
    let triangle := Triangle.parameters
    (left.controls.metric.formAt (triangle.edge original.position clock)).quadrance
        (triangle.edgeDirection original.position) =
      (right.controls.metric.formAt (triangle.edge paired.position (1 - clock))).quadrance
        (triangle.edgeDirection paired.position) := by
  dsimp only
  rw [left.controls.edge_quadrance, right.controls.edge_quadrance,
    (mate_derivatives mesh original paired matched left right clock).1, Vector3.quadrance_scale]
  rw [show (-1 : Rational) ^ 2 = 1 by decide +kernel, one_mul]

/-- The ambient velocity–acceleration cross product reverses on the same original matched side. -/
public theorem mate_ambientTurning (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    (clock : Rational) :
    (left.controls.velocityOnEdge original.position clock).cross
        (left.controls.accelerationOnEdge original.position) =
      ((right.controls.velocityOnEdge paired.position (1 - clock)).cross
        (right.controls.accelerationOnEdge paired.position)).scale (-1) := by
  obtain ⟨velocity, acceleration⟩ := mate_derivatives mesh original paired matched left right clock
  rw [velocity, acceleration, Vector3.cross_scale_left]

/-- The two original signed geodesic readings leave exactly the weighted normal discrepancy.

The mesh mate determines a single ambient boundary jet and squared
speed. Each admitted patch contributes its own normal and determinant
density, so only that difference remains in the actual sum of the two
oppositely directed boundary coefficients.
-/
public theorem mate_geodesicCoefficient_add (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    {leftPartials : Field.Expressions left.controls.metric} {rightPartials : Field.Expressions right.controls.metric}
    (leftConnection : Connection.Expressions left.controls.metric leftPartials)
    (rightConnection : Connection.Expressions right.controls.metric rightPartials)
    (grid : Quadrature) (clock : Rational)
    (leftAdmitted : left.controls.metric.Admitted (Triangle.parameters.edge original.position clock))
    (rightAdmitted : right.controls.metric.Admitted (Triangle.parameters.edge paired.position (1 - clock))) :
    let triangle := Triangle.parameters
    let velocity := left.controls.velocityOnEdge original.position clock
    let turning := velocity.cross (left.controls.accelerationOnEdge original.position)
    let first := left.controls.edgePeriodNormal grid original.position clock
    let last := right.controls.edgePeriodNormal grid paired.position (1 - clock)
    triangle.edgeGeodesicCoefficient leftConnection grid original.position clock +
      triangle.edgeGeodesicCoefficient rightConnection grid paired.position (1 - clock) =
      (first.sub last).dot turning / velocity.quadrance := by
  dsimp only
  have speed := mate_metricQuadrance mesh original paired matched left right clock
  dsimp only at speed
  rw [left.controls.edge_quadrance, right.controls.edge_quadrance] at speed
  rw [left.controls.edgeGeodesicCoefficient_eq leftConnection grid _ _ leftAdmitted,
    right.controls.edgeGeodesicCoefficient_eq rightConnection grid _ _ rightAdmitted,
    ← speed, mate_ambientTurning mesh original paired matched left right clock]
  repeat rw [div_eq_mul_inv_direct]
  dsimp only [Vector3.dot, Vector3.scale, Vector3.sub]
  ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace
