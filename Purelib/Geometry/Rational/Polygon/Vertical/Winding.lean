module

public import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Surface
-- Read the actual face orientation from the polygon triangle owner's signed-area expression.
import Purelib.Geometry.Rational.Polygon.Vertical.Triangulation

/-! # Exact exterior winding from original rational polygon loops -/

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation

variable {loops : List (List (Point Rational))}

/-- Read one of the prepared polygon mesh's actual common physical vertices. -/
@[expose] public def Triangles.Surface.vertexPoint {sweep : Prepared loops} {triangles : Triangles sweep}
    (_surface : triangles.Surface) (vertex : Fin triangles.mesh.vertices.length) :
    Point Rational :=
  let value := triangles.mesh.coordinate vertex
  ⟨value.re, value.im⟩

/-- The polygon mesh's positive area is the original affine sector determinant of each of its actual corners. -/
public theorem Triangles.Surface.sector_positive {sweep : Prepared loops} {triangles : Triangles sweep}
    (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    0 < affineSectorDet surface.vertexPoint corner := by
  let mesh := triangles.mesh.triangulation
  let first : Corner mesh := ⟨corner.face, 0⟩
  let face := triangles.faces[corner.face.val]'corner.face.isLt
  have reads := triangles.mesh.face_coordinates corner.face
  have p0 : surface.vertexPoint first.vertex = ⟨face.first.re, face.first.im⟩ :=
    congrArg (fun value => (⟨value.re, value.im⟩ : Point Rational)) reads.1
  have p1 : surface.vertexPoint first.next.vertex = ⟨face.second.re, face.second.im⟩ :=
    congrArg (fun value => (⟨value.re, value.im⟩ : Point Rational)) reads.2.1
  have p2 : surface.vertexPoint first.previous.vertex = ⟨face.third.re, face.third.im⟩ :=
    congrArg (fun value => (⟨value.re, value.im⟩ : Point Rational)) reads.2.2
  have base : 0 < affineSectorDet surface.vertexPoint first := by
    unfold affineSectorDet edgeVelocity
    rw [p0, p1, p2]
    exact surface.positive corner.face
  rcases Corner.cyclic_positions (0 : Fin 3) corner.position with same | next | previous
  · exact (Corner.ext rfl same : corner = first).symm ▸ base
  · have positive := (affineSectorDet_next surface.vertexPoint first).symm ▸ base
    exact (Corner.ext rfl next : corner = first.next).symm ▸ positive
  · have positive := (affineSectorDet_next surface.vertexPoint first.next).symm ▸
      ((affineSectorDet_next surface.vertexPoint first).symm ▸ base)
    rw [Corner.next_next] at positive
    exact (Corner.ext rfl previous : corner = first.previous).symm ▸ positive

/-- Cache exact affine rays using the same original generated face orientation and accepted common vertices. -/
public def Triangles.Surface.rays {sweep : Prepared loops} {triangles : Triangles sweep} (surface : triangles.Surface) :
    AffineRays surface.vertexPoint 1 triangles.mesh.triangulation :=
  AffineRays.ofOrientation surface.vertexPoint 1 triangles.mesh.triangulation surface.sector_positive

/-- Read the same prepared polygon vertex from a complete checked region. -/
@[expose] public def Region.vertexPoint (region : Region loops) (vertex : Fin region.triangles.mesh.vertices.length) :
    Point Rational :=
  region.surface.vertexPoint vertex

/-- The complete region uses the same positive orientation at each original affine sector. -/
public theorem Region.sector_positive (region : Region loops) (corner : Corner region.triangles.mesh.triangulation) :
    0 < affineSectorDet region.vertexPoint corner :=
  region.surface.sector_positive corner

/-- The region uses the exact affine rays of its retained prepared surface. -/
public def Region.rays (region : Region loops) : AffineRays region.vertexPoint 1 region.triangles.mesh.triangulation :=
  region.surface.rays

set_option genInjectivity false in
/-- The original polygon winding attempt retains its actual vertex fan checks.

Every rejected index reads the corresponding exact cut and original
endpoint-reversal decisions in this same cache.
-/
public structure Region.WindingCheck (region : Region loops) where
  /-- The complete original link observations of the same accepted polygon mesh. -/
  fans : AffineRays.LinkReadings region.rays region.surface.manifold
  /-- A successful table or a specific original vertex with unsuccessful geometry. -/
  result : Purelib.Data.Fin.Check (fun vertex => (fans.values.get vertex).Accepted)
  /-- The result is the actual check of those same retained observations. -/
  result_eq : result = fans.check

/-- Observe and check exact fan geometry at every original generated polygon vertex. -/
public def Region.checkWinding (region : Region loops) : region.WindingCheck :=
  let observations := AffineRays.LinkReadings.ofManifold region.rays region.surface.manifold
  ⟨observations, observations.check, rfl⟩

namespace Region.WindingCheck

variable {region : Region loops}

/-- Retain the finite original affine turning scans at all actual exterior polygon occurrences. -/
public def exteriorScans (result : region.WindingCheck) (accepted : result.fans.Accepted) :
    AffineRays.ExteriorScans result.fans accepted (by decide +kernel : (0 : Rational) < 1) :=
  AffineRays.ExteriorScans.ofLinks result.fans accepted (by decide +kernel)

/-- The original polygon's retained exterior corner scans add to its independently counted Euler turn. -/
public theorem winding (result : region.WindingCheck) (accepted : result.fans.Accepted)
    (scans : AffineRays.ExteriorScans result.fans accepted (by decide +kernel : (0 : Rational) < 1)) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun cell => (scans.values.get cell).traversal.turn)
      (region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)) =
      Lifted.integerTurns positive region.triangles.mesh.triangulation.eulerCharacteristic :=
  scans.winding region.surface.boundary

/-- Read the same exterior corner lifts by composing the original retained ray directions. -/
public def exteriorTurn (result : region.WindingCheck)
    (cell : Fin region.triangles.mesh.triangulation.boundary.length) : Lifted 1 :=
  result.fans.exteriorTurn (by decide +kernel) cell

/-- The retained exterior lift is the exact scan on the same accepted affine fan. -/
public theorem exteriorTurn_eq_scan (result : region.WindingCheck) (accepted : result.fans.Accepted)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    result.exteriorTurn slot = (result.fans.exteriorScan accepted (by decide +kernel) slot).traversal.turn :=
  result.fans.exteriorTurn_eq_scan accepted (by decide +kernel) slot

/-- The sum of the finite ray readings gives the original polygon's independently counted Euler turn. -/
public theorem exteriorWinding (result : region.WindingCheck) (accepted : result.fans.Accepted) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive result.exteriorTurn
      (region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)) =
      Lifted.integerTurns positive region.triangles.mesh.triangulation.eulerCharacteristic :=
  result.fans.exteriorWinding accepted (by decide +kernel) region.surface.boundary

end Region.WindingCheck

end Purelib.Geometry.Rational.Polygon.Vertical
