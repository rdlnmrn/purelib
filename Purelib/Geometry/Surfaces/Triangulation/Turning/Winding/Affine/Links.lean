module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Corner
public import Purelib.Data.Vector.Dependent

/-! # Retained physical fan checks on an original affine surface -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {parameter : Rational} {points : Fin vertexCount → Point Rational}

/-- Closed links use the positive axis, and open links use their original outgoing exterior ray. -/
@[expose] public def linkCut (saved : AffineRays points parameter owner)
    {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) : Direction parameter :=
  if order.closed then Direction.one else saved.outgoing link.last

set_option genInjectivity false in
/-- The retained geometric observations of one original checked vertex link.

Coverage keeps the complete exact cut result. The reversal decision tests
the same original two exterior endpoint rays and applies only to an open
link.
-/
public structure LinkReading (saved : AffineRays points parameter owner)
    {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) where
  /-- The actual half-open cut occurrence, gap or two original covering occurrences. -/
  cut : CutCheck (cutContains saved.outgoing saved.backwards order (saved.linkCut link))
  /-- The exact decision for the original boundary tangent reversal condition. -/
  nonreversal : Decidable (order.closed = false → saved.backwards link.first ≠ saved.outgoing link.last)

namespace LinkReading

variable {saved : AffineRays points parameter owner}
  {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
  {link : VertexLink checked vertex order}

/-- Exactly one original sector covers this cut and the original open boundary does not reverse. -/
@[expose] public def Accepted (reading : LinkReading saved link) : Prop :=
  (match reading.cut with | .unique .. => True | _ => False) ∧
    (order.closed = false → saved.backwards link.first ≠ saved.outgoing link.last)

/-- The same retained observations decide the full original link condition. -/
public instance (reading : LinkReading saved link) : Decidable reading.Accepted := by
  let := reading.nonreversal
  unfold Accepted
  cases reading.cut <;> infer_instance

/-- Compute the cut and reversal observations only from the actual original rays. -/
@[expose] public def ofLink (saved : AffineRays points parameter owner) (link : VertexLink checked vertex order) :
    LinkReading saved link :=
  ⟨saved.cut order (saved.linkCut link), inferInstance⟩

/-- Recover the original unique bounded occurrence and both exact recognition laws from the retained cut result. -/
@[expose] public def selected (reading : LinkReading saved link) (accepted : reading.Accepted) :
    {index : Fin order.corners.length //
      cutContains saved.outgoing saved.backwards order (saved.linkCut link) index ∧
        ∀ other, cutContains saved.outgoing saved.backwards order (saved.linkCut link) other → other = index} :=
  match observed : reading.cut with
  | .unique index inside only => ⟨index, inside, only⟩
  | .missing _ => False.elim (by have valid := accepted.1; rw [observed] at valid; exact valid)
  | .overlap .. => False.elim (by have valid := accepted.1; rw [observed] at valid; exact valid)

/-- The same accepted open link has non-antipodal original traversal tangents. -/
public theorem nonreversal_of_open (reading : LinkReading saved link) (accepted : reading.Accepted)
    (opened : order.closed = false) : saved.backwards link.first ≠ saved.outgoing link.last :=
  accepted.2 opened

end LinkReading

set_option genInjectivity false in
/-- The original complete vertex fan observations over a checked affine manifold. -/
public structure LinkReadings (saved : AffineRays points parameter owner) (surface : Manifold gluing orders) where
  /-- Read each actual original vertex exactly once in its bounded index order. -/
  values : DependentVector (fun vertex => LinkReading saved (surface.links vertex))
  /-- Every retained result uses that same original vertex link and affine rays. -/
  original : ∀ vertex, values.get vertex = LinkReading.ofLink saved (surface.links vertex)

namespace LinkReadings

variable {saved : AffineRays points parameter owner} {surface : Manifold gluing orders}

/-- Materialize the link observations before any acceptance check or scan uses them. -/
@[expose] public def ofManifold (saved : AffineRays points parameter owner) (surface : Manifold gluing orders) :
    LinkReadings saved surface :=
  let read := fun vertex => LinkReading.ofLink saved (surface.links vertex)
  ⟨DependentVector.ofFn read, DependentVector.ofFn_get read⟩

/-- A refutation names the original vertex and keeps its cut and reversal observations. -/
@[expose] public def check (readings : LinkReadings saved surface) :
    Check (fun vertex => (readings.values.get vertex).Accepted) :=
  Check.check (fun vertex => (readings.values.get vertex).Accepted)

/-- These original checked and retained vertex observations all accept. -/
public abbrev Accepted (readings : LinkReadings saved surface) :=
  ∀ vertex, (readings.values.get vertex).Accepted

/-- The actual closed sector fold reads one full turn at every original closed vertex. -/
public theorem closed_turns (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : 0 < parameter) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards) (orders vertex).corners =
      Lifted.fullTurn positive := by
  let chosen := (readings.values.get vertex).selected (accepted vertex)
  have ray : saved.linkCut (surface.links vertex) = Direction.one := by
    change (if (orders vertex).closed then Direction.one else saved.outgoing (surface.links vertex).last) =
      Direction.one
    rw [closed]
    rfl
  have inside : cutContains saved.outgoing saved.backwards (orders vertex) Direction.one chosen.val :=
    Eq.ndrec (motive := fun value => cutContains saved.outgoing saved.backwards (orders vertex) value chosen.val)
      chosen.property.1 ray
  have only (other : Fin (orders vertex).corners.length)
      (present : cutContains saved.outgoing saved.backwards (orders vertex) Direction.one other) :
      other = chosen.val :=
    chosen.property.2 other
      (Eq.ndrec (motive := fun value => cutContains saved.outgoing saved.backwards (orders vertex) value other)
        present ray.symm)
  exact saved.closed_turns positive (surface.links vertex) closed chosen.val inside only

/-- The original link at the end of an incoming boundary occurrence. -/
public theorem exteriorLink (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    VertexLink surface.incidence (surface.boundaryStart (surface.nextBoundary cell)).val
      (orders (surface.boundaryStart (surface.nextBoundary cell)).val) :=
  surface.links (surface.boundaryStart (surface.nextBoundary cell)).val

/-- The cached data at that actual open link supplies the finite original affine connector scan. -/
public def exteriorScan (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : 0 < parameter) (cell : Fin owner.boundary.length) :
    Comparison (cornerEdge points (exteriorLink surface cell)) parameter :=
  let vertex := surface.boundaryStart (surface.nextBoundary cell)
  let reading := readings.values.get vertex.val
  saved.cornerScan positive (exteriorLink surface cell)
    (reading.nonreversal_of_open (accepted vertex.val) vertex.property)

/-- The original exterior scan reads the correct signed complement of the complete retained open fan. -/
public theorem exteriorScan_turn (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : 0 < parameter) (cell : Fin owner.boundary.length) :
    (readings.exteriorScan accepted positive cell).traversal.turn =
      Lifted.compose (Lifted.halfTurn positive)
        (Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards)
          (orders (surface.boundaryStart (surface.nextBoundary cell)).val).corners).inverse := by
  let vertex := surface.boundaryStart (surface.nextBoundary cell)
  let link := exteriorLink surface cell
  let reading := readings.values.get vertex.val
  let chosen := reading.selected (accepted vertex.val)
  have ray : saved.linkCut link = saved.outgoing link.last := by
    change (if (orders vertex.val).closed then Direction.one else saved.outgoing link.last) = saved.outgoing link.last
    rw [vertex.property]
    rfl
  have only (other : Fin (orders vertex.val).corners.length)
      (present : cutContains saved.outgoing saved.backwards (orders vertex.val) (saved.outgoing link.last) other) :
      other = chosen.val :=
    chosen.property.2 other
      (Eq.ndrec (motive := fun value => cutContains saved.outgoing saved.backwards (orders vertex.val) value other)
        present ray.symm)
  exact saved.cornerScan_turn positive link vertex.property
    (reading.nonreversal_of_open (accepted vertex.val) vertex.property) chosen.val only

end LinkReadings

end Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays
