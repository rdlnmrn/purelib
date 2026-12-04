module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Region
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Data.Fin.Check
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Triangles.Crossing.Chain

/-! # Original projected corner parameters on compact face regions -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Triangles.Crossing.Chain (point)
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

/-- The original right-face parameter of this compact patch corner's actual transferred occurrence. -/
public def regionCornerParameter (patch : FacePartition.Patch stage.incidence bank.assignment label)
    (ready : ∀ child, bank.Located child) (corner : Corner patch.2.triangulation) : Canonical :=
  let child := patch.1.proposal.face corner.face
  let rows := (bank.get child).2.rowsIn (patch.1.accepted.inside corner.face) (ready child)
  TargetFaceRows.parameter (rows corner.position).val.val

/-- The original compact chart reads the exact same weights as the indicated common-stage corner. -/
public theorem regionCornerParameter_read (patch : FacePartition.Patch stage.incidence bank.assignment label)
    (ready : ∀ child, bank.Located child) (corner : Corner patch.2.triangulation) :
    regionCornerParameter patch ready corner = TargetFaceRows.parameter
      (bank.cornerRow ready ⟨patch.1.proposal.face corner.face, corner.position⟩).val.val := by
  let child := patch.1.proposal.face corner.face
  let inspection := (bank.get child).2
  have weights (coordinate : Fin 3) :
      ((inspection.rowsIn (patch.1.accepted.inside corner.face) (ready child)) corner.position).val.val
          coordinate = (bank.cornerRow ready ⟨child, corner.position⟩).val.val coordinate :=
    (inspection.rowsIn_weight (patch.1.accepted.inside corner.face) (ready child) corner.position coordinate).trans
      (bank.cornerRow_weight ready ⟨child, corner.position⟩ coordinate).symm
  unfold regionCornerParameter
  exact Canonical.ext (weights 1) (weights 2)


/-- The original incident corner and its exact cached projected parameter for every compact vertex. -/
public abbrev RegionParameters (patch : FacePartition.Patch stage.incidence bank.assignment label)
    (ready : ∀ child, bank.Located child) :=
  DependentVector fun vertex : Fin patch.1.vertexCount =>
    (corner : {corner : Corner patch.2.triangulation // corner.vertex = vertex}) ×
      {value : Canonical // value = regionCornerParameter patch ready corner.val}

namespace RegionParameters

variable {patch : FacePartition.Patch stage.incidence bank.assignment label}

/-- Materialize the original oriented planar parameter once at each compact vertex. -/
public def build (patch : FacePartition.Patch stage.incidence bank.assignment label)
    (ready : ∀ child, bank.Located child) {gluing : Gluing patch.2.triangulation}
    {orders : VectorData (LinkOrder patch.2.triangulation) patch.1.vertexCount}
    (surface : Manifold gluing orders) : RegionParameters patch ready :=
  DependentVector.ofFn fun vertex =>
    let corner := surface.firstCorner vertex
    ⟨corner, ⟨regionCornerParameter patch ready corner.val, rfl⟩⟩

/-- The compact vertex position in the original target face's rational chart. -/
public def position (parameters : RegionParameters patch ready) (vertex : Fin patch.1.vertexCount) : Point Rational :=
  point (parameters.get vertex).2.val

/-- The cached parameter of the actual compact vertex agrees with its indicated projected corner. -/
@[expose] public def Agrees (parameters : RegionParameters patch ready) (corner : Corner patch.2.triangulation) :
    Prop :=
  (parameters.get corner.vertex).2.val = regionCornerParameter patch ready corner

/-- Compare exact rational parameters of the actual cached point and its original corner occurrence. -/
public instance (parameters : RegionParameters patch ready) (corner : Corner patch.2.triangulation) :
    Decidable (parameters.Agrees corner) := by
  unfold Agrees
  infer_instance

set_option genInjectivity false in
/-- A vertex check either certifies all projected corners, or identifies the exact violating occurrence. -/
public inductive Outcome (parameters : RegionParameters patch ready) where
  /-- Every actual compact corner reads its cached, consistently projected vertex. -/
  | coherent (all : ∀ corner, parameters.Agrees corner)
  /-- The actual projected corner disagrees with the retained incident corner for its vertex. -/
  | conflict (corner : Corner patch.2.triangulation) (failed : ¬ parameters.Agrees corner)

/-- Check every original compact corner against its own materialized projected vertex. -/
public def verify (parameters : RegionParameters patch ready) : Outcome parameters :=
  let cornerAt := Corner.ofCode patch.2.triangulation
  match Check.check (fun index => parameters.Agrees (cornerAt index)) with
  | .valid all => .coherent (fun corner => corner.ofCode_code ▸ all corner.code)
  | .invalid index failed => .conflict (cornerAt index) failed

/-- A checked parameter bank reads the exact original projected corner at the vertex of that corner. -/
public theorem position_eq (parameters : RegionParameters patch ready)
    (coherent : ∀ corner, parameters.Agrees corner) (corner : Corner patch.2.triangulation) :
    parameters.position corner.vertex = point (regionCornerParameter patch ready corner) :=
  congrArg point (coherent corner)

end RegionParameters
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
