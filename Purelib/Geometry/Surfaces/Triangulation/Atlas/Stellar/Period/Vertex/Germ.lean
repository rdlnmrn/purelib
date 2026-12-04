module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Complement
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Vertex

/-! # Native corner metric datums and sectors from the original ready chart faces -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  (mesh : Mesh original charts vertices faces)

/-- The exact native coordinate at an original mesh corner. -/
public abbrev cornerPoint (corner : Corner mesh.owner) :=
  (mesh.triangles corner.face).vertex corner.position

/-- The original face's selected metric field at each of its native occurrences. -/
public abbrev cornerMetric (corner : Corner mesh.owner) :=
  charts.observed (mesh.source corner.face)

/-- Every native corner lies in the original full chart domain. -/
public theorem cornerInside (corner : Corner mesh.owner) :
    (charts.triangles (mesh.source corner.face)).Contains (mesh.cornerPoint corner) :=
  mesh.contained corner.face _ ((mesh.triangles corner.face).vertex_contains corner.position)

namespace FacePeriodPreparation

variable {mesh}
  (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)

include prepared ready in
/-- The ready boundary bank certifies the selected metric at the actual native corner. -/
public theorem cornerAdmitted (corner : Corner mesh.owner) :
    (mesh.cornerMetric corner).Admitted (mesh.cornerPoint corner) :=
  let pack := prepared.sources corner.face (ready corner.face)
  (mesh.triangles corner.face).vertexCornerAdmitted pack.1 pack.2 corner.position

set_option genInjectivity false in
/-- The original native corner datum and sector indexed directly by the mesh corner coordinate.

The datum uses the selected varying field and its saved partial expressions.
The sector is the same interior sector read from the ready polygon source
bank, including both original boundary rays.
-/
public structure NativeGerm (corner : Corner mesh.owner) where
  /-- The native metric admission at the exact native corner coordinate. -/
  admitted : (mesh.cornerMetric corner).Admitted (mesh.cornerPoint corner)
  /-- The metric datum at that coordinate. -/
  datum : Field.Differential (mesh.cornerMetric corner) (mesh.cornerPoint corner) admitted
  /-- The original interior sector, indexed by this exact Gram cache. -/
  sector : Metric.Sector datum.form
  /-- Its stored Gram is the original chart metric at the native corner. -/
  formOriginal : datum.form = vertexForm corner
  /-- Changing the Gram index back recovers the complete original sector. -/
  sectorOriginal : Eq.ndrec (motive := Metric.Sector) sector formOriginal = prepared.vertexSector ready corner
  /-- The sector starts at the actual native corner coordinate. -/
  base : sector.base = mesh.cornerPoint corner

/-- Changing a certified corner's Gram index preserves its native base. -/
private theorem sectorBase_cast {first last : Plane.Metric.Gram Rational} (same : first = last)
    (sector : Metric.Sector first) :
    (Eq.ndrec (motive := Metric.Sector) sector same).base = sector.base := by
  cases same
  rfl

/-- Read the native corner datum and sector from the same ready metric and boundary banks. -/
@[noinline] public def nativeGerm (corner : Corner mesh.owner) : NativeGerm prepared ready corner := by
  let pack := prepared.sources corner.face (ready corner.face)
  let point := mesh.cornerPoint corner
  let atCorner := prepared.cornerAdmitted ready corner
  let datum := Field.Differential.ofPoint pack.2.partials point atCorner
  let same : datum.form = vertexForm corner := datum.form_eq
  let sector := prepared.vertexSector ready corner
  let saved := Eq.ndrec (motive := Metric.Sector) sector same.symm
  have inverse_cast {first last : Plane.Metric.Gram Rational} (equal : first = last)
      (value : Metric.Sector last) :
      Eq.ndrec (motive := Metric.Sector) (Eq.ndrec (motive := Metric.Sector) value equal.symm) equal = value := by
    cases equal
    rfl
  refine ⟨atCorner, datum, saved, same, inverse_cast same sector, ?_⟩
  exact (sectorBase_cast same.symm sector).trans (prepared.vertexSector_base ready corner)

/-- The complete native germ bank keeps the original finite corner codes. -/
public abbrev NativeGerms :=
  DependentVector fun code : Fin (faces * 3) => NativeGerm prepared ready (Corner.ofCode mesh.owner code)

/-- Materialize each original native germ once. -/
@[noinline] public def nativeGerms : NativeGerms prepared ready :=
  DependentVector.ofFn fun code => prepared.nativeGerm ready (Corner.ofCode mesh.owner code)

namespace NativeGerms

variable {prepared ready}

/-- The same germ cache, read at an original occurrence where its bounded code is known. -/
public def corner (germs : NativeGerms prepared ready) (corner : Corner mesh.owner) :
    NativeGerm prepared ready corner :=
  Eq.ndrec (motive := NativeGerm prepared ready) (germs.get corner.code) (Corner.ofCode_code corner)

end NativeGerms

end FacePeriodPreparation

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
