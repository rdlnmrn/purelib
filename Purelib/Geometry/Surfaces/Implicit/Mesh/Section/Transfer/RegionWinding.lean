module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionParameters
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Surface
import Purelib.Data.List.Permutation

/-! # Exact exterior winding of an actual compact projected face region -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RegionParameters

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (AffineRays affineSectorDet)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child} {label : Fin next.flat.faceCount}
  {patch : FacePartition.Patch stage.incidence bank.assignment label}
  {gluing : Gluing patch.2.triangulation}
  {orders : VectorData (LinkOrder patch.2.triangulation) patch.1.vertexCount}

set_option genInjectivity false in
/-- The signed exterior read is determined by the actual projected vertices and compact manifold.

The retained affine rays check the chart orientation and the actual
vertex fans. The completed boundary bank is the one built from this
same compact occurrence manifold.
-/
public structure Winding (parameters : RegionParameters patch ready) (surface : Manifold gluing orders) where
  /-- Every compact corner reads the actual retained projected point. -/
  coherent : ∀ corner, parameters.Agrees corner
  /-- The checked rays in the original target face chart, at the fixed unit turning parameter. -/
  rays : AffineRays parameters.position 1 patch.2.triangulation
  /-- The retained closed and open fan inspections of the actual compact manifold. -/
  fans : rays.LinkReadings surface
  /-- The exact original link observations pass. -/
  accepted : fans.Accepted
  /-- The complete ordered original boundary components. -/
  boundary : BoundaryComponents surface

set_option genInjectivity false in
/-- A projected patch's winding check retains the actual failed orientation or link observation. -/
public inductive WindingOutcome (parameters : RegionParameters patch ready) (surface : Manifold gluing orders) where
  /-- The original compact corner fails strict positive orientation in the exact target chart. -/
  | orientation (corner : Corner patch.2.triangulation) (failed : ¬ 0 < affineSectorDet parameters.position corner)
  /-- The indicated original compact vertex retains the exact failed fan check. -/
  | fan (rays : AffineRays parameters.position 1 patch.2.triangulation)
      (readings : rays.LinkReadings surface) (vertex : Fin patch.1.vertexCount)
      (failed : ¬ (readings.values.get vertex).Accepted)
  /-- The actual compact geometry and every original vertex fan are checked. -/
  | prepared (saved : Winding parameters surface)

/-- Reuse the affine reader on the actual coherent parameters of the given compact manifold. -/
public def prepareWinding (parameters : RegionParameters patch ready) (surface : Manifold gluing orders)
    (coherent : ∀ corner, parameters.Agrees corner) : WindingOutcome parameters surface :=
  match AffineRays.prepare parameters.position 1 patch.2.triangulation with
  | .nonpositive corner failed => .orientation corner failed
  | .prepared rays =>
    let readings := AffineRays.LinkReadings.ofManifold rays surface
    match readings.check with
    | .invalid vertex failed => .fan rays readings vertex failed
    | .valid accepted =>
      let order := List.ofFn fun edge : Fin patch.2.triangulation.boundary.length => edge
      let boundary := BoundaryComponents.ofOrder surface order (Purelib.Data.List.Permutation.refl _)
      .prepared ⟨coherent, rays, readings, accepted, boundary⟩

namespace Winding

variable {parameters : RegionParameters patch ready} {surface : Manifold gluing orders}

/-- Sum the original signed turns on the retained compact boundary occurrences. -/
public def turn (saved : Winding parameters surface) (positive : (0 : Rational) < 1) : Lifted 1 :=
  Lifted.sum positive (saved.fans.exteriorTurn positive)
    (saved.boundary.decomposition.components.flatMap fun component => component.nodes)

/-- The actual compact exterior winding equals the independent induced Euler count. -/
public theorem turn_eq_euler (saved : Winding parameters surface) (positive : (0 : Rational) < 1) :
    saved.turn positive = Lifted.integerTurns positive patch.2.triangulation.eulerCharacteristic :=
  saved.fans.exteriorWinding saved.accepted positive saved.boundary

end Winding
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RegionParameters
