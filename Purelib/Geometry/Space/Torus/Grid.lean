module

public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # The original two triangles in each periodic quarter square of the ring torus -/

namespace Purelib.Geometry.Space.Torus.Grid

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- Encode the original two quarter indices with cyclic endpoint identifications. -/
@[expose] public def vertex (longitude profile : Nat) : Fin 16 :=
  ⟨longitude % 4 + 4 * (profile % 4), by
    have longitudeBound : longitude % 4 < 4 := Nat.mod_lt _ (by decide)
    have profileBound : profile % 4 < 4 := Nat.mod_lt _ (by decide)
    omega0⟩

/-- Read the original longitude square of the selected ordered face. -/
@[expose] public def longitude (index : Fin 32) : Fin 4 :=
  ⟨index.val / 2 % 4, Nat.mod_lt _ (by decide)⟩

/-- Read the original profile square of the selected ordered face. -/
@[expose] public def profile (index : Fin 32) : Fin 4 :=
  ⟨index.val / 8, by
    have bound := index.isLt
    omega0⟩

/-- Select the original triangle above the square's diagonal. -/
@[expose] public def upperTriangle (index : Fin 32) : Bool := index.val % 2 = 1

/-- Read the ordered face index selected by original quarter indices and diagonal side. -/
@[expose] public def ofCell (x y : Fin 4) (above : Bool) : Fin 32 :=
  ⟨2 * (x.val + 4 * y.val) + (if above then 1 else 0), by
    have xBound := x.isLt
    have yBound := y.isLt
    have sideBound : (if above then 1 else 0 : Nat) ≤ 1 := by cases above <;> decide +kernel
    omega0⟩

/-- The three indices read back the exact originally selected cell and diagonal side. -/
public theorem ofCell_readback (x y : Fin 4) (above : Bool) :
    longitude (ofCell x y above) = x ∧ profile (ofCell x y above) = y ∧
      upperTriangle (ofCell x y above) = above :=
  (by decide +kernel : ∀ (x y : Fin 4) (above : Bool),
    longitude (ofCell x y above) = x ∧ profile (ofCell x y above) = y ∧
      upperTriangle (ofCell x y above) = above) x y above

/-- The periodic vertex labels of the original ordered triangle.

Both triangles follow the increasing longitude and profile orientation.
The last square in each coordinate continues across the original cut.
-/
@[expose] public def face (index : Fin 32) : Stokes.OrientedTriangle 16 :=
  let x := (longitude index).val
  let y := (profile index).val
  if upperTriangle index then
    ⟨vertex x y, vertex (x + 1) (y + 1), vertex x (y + 1)⟩
  else
    ⟨vertex x y, vertex (x + 1) y, vertex (x + 1) (y + 1)⟩

/-- Cancel only opposite oriented edges of the 32 original triangles. -/
@[expose] public def owner : Stokes.Triangulation 16 32 :=
  EdgeCancellation.triangulateFaces face

/-- Read the opposite corner at the same original grid edge.

Horizontal and vertical sides enter the neighboring square, with cyclic
indices at the cuts. A diagonal stays in its original square.
-/
@[expose] public def opposite (corner : Corner owner) : Corner owner :=
  let x := longitude corner.face
  let y := profile corner.face
  if upperTriangle corner.face then
    if corner.position.val = 0 then ⟨ofCell x y false, 2⟩
    else if corner.position.val = 1 then ⟨ofCell x (y + 1) false, 0⟩
    else ⟨ofCell (x + 3) y false, 1⟩
  else
    if corner.position.val = 0 then ⟨ofCell x (y + 3) true, 1⟩
    else if corner.position.val = 1 then ⟨ofCell (x + 1) y true, 2⟩
    else ⟨ofCell x y true, 0⟩

/-- The displayed opposite corner reverses both actual original endpoint labels. -/
public theorem opposite_endpoints (corner : Corner owner) :
    (opposite corner).edge.start = corner.edge.finish ∧
      (opposite corner).edge.finish = corner.edge.start := by
  rcases corner with ⟨face, position⟩
  exact (by decide +kernel : ∀ (f : Fin 32) (p : Fin 3),
    (opposite ⟨f, p⟩).edge.start = (⟨f, p⟩ : Corner owner).edge.finish ∧
    (opposite ⟨f, p⟩).edge.finish = (⟨f, p⟩ : Corner owner).edge.start) face position

/-- The original directed endpoint labels of each bounded corner occurrence. -/
private def directedLabels (index : Fin (32 * 3)) : Fin 16 × Fin 16 :=
  let edge := (Corner.ofCode owner index).edge
  ⟨edge.start, edge.finish⟩

/-- Every original outgoing side has a distinct directed endpoint pair. -/
private theorem uniqueDirected : (List.ofFn directedLabels).Nodup := by decide +kernel

/-- The original directed endpoints determine a unique outgoing corner occurrence in this grid. -/
public theorem edge_injective (first last : Corner owner) (same : first.edge = last.edge) : first = last := by
  let all := List.ofFn directedLabels
  have length : all.length = 32 * 3 := Purelib.Data.List.OfFn.Basic.length_ofFn
  have firstBound : first.code.val < all.length := length.symm ▸ first.code.isLt
  have lastBound : last.code.val < all.length := length.symm ▸ last.code.isLt
  have equal : all[first.code.val]'firstBound = all[last.code.val]'lastBound := by
    have firstRead := Purelib.Data.List.OfFn.Basic.getElem_ofFn directedLabels first.code firstBound
    have lastRead := Purelib.Data.List.OfFn.Basic.getElem_ofFn directedLabels last.code lastBound
    have labelSame : directedLabels first.code = directedLabels last.code := by
      unfold directedLabels
      rw [Corner.ofCode_code, Corner.ofCode_code, same]
    exact firstRead.trans (labelSame.trans lastRead.symm)
  have codes : first.code = last.code := Fin.ext
    (Purelib.Data.List.Nodup.getElem_index_injective uniqueDirected firstBound lastBound equal)
  have read := congrArg (Corner.ofCode owner) codes
  rw [Corner.ofCode_code, Corner.ofCode_code] at read
  exact read

/-- The original vertex labels of each ordered triangle are distinct. -/
private theorem distinct : Corner.DistinctFaces owner :=
  (by decide +kernel : ∀ index, Gluing.DistinctFace owner index)

/-- The actual original face-edge and edge-slot incidence, matched once by their occurrence ranks. -/
public def incidence : {gluing : Gluing owner // Incidence gluing} :=
  Gluing.ofTriangulation owner distinct

/-- The original vertex links are traversed in the checked geometric successor order. -/
public def preparation :
    Manifold.Preparation incidence.val (vectorOfFn incidence.property.linkOrder) :=
  Manifold.prepareFromIncidence incidence.property

/-- The original edge inventory has 48 paired cells and no boundary. -/
public theorem edge_counts :
    owner.internalEdges.length = 48 ∧ owner.boundary.length = 0 := by
  constructor <;> decide +kernel

/-- The independently counted Euler characteristic of the original periodic triangulation is zero. -/
public theorem euler : owner.eulerCharacteristic = 0 := by
  decide +kernel

end Purelib.Geometry.Space.Torus.Grid
