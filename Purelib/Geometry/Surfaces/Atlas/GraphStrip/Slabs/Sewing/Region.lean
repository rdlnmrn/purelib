module
import Purelib.Data.List.Map

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Coverage and directed exterior of the original sewn graph-strip banks -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational}

/-- A slab cell retains its original input bank and the original bounded cell of that bank. -/
abbrev CellOccurrence (layout : Sewing strips cuts points) :=
  Sigma fun bank => (layout.banks bank).Cell

/-- Read an original cell chart from the same source bank retained by the sewing. -/
def cellStrip (layout : Sewing strips cuts points) (cell : layout.CellOccurrence) : GraphStrip :=
  (layout.banks cell.1).stripAt cell.2

/-- Enumerate the actual original cells in bank order, using each bank's exact original cell positions. -/
@[expose] def cellWord (layout : Sewing strips cuts points) : List layout.CellOccurrence :=
  (List.ofFn fun bank : Fin bankCount => bank).flatMap (fun bank =>
    (layout.banks bank).word.map (fun cell => ⟨bank, cell⟩))

/-- A cell from the original input bank is present in the common coverage carrier. -/
theorem mem_cellWord (layout : Sewing strips cuts points) (cell : layout.CellOccurrence) :
    cell ∈ layout.cellWord := by
  rcases cell with ⟨bank, original⟩
  exact Flatten.mem_flatMap.mpr ⟨bank, OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩,
    Map.mem_map.mpr ⟨original, OfFn.Basic.mem_ofFn.mpr ⟨original, rfl⟩, rfl⟩⟩

/-- The independently given region is exactly the union of the original bank grids. -/
abbrev CoversRegion (strips : Fin bankCount → GraphStrip) (region : Point Rational → Prop) :=
  ∀ point, region point ↔ ∃ bank : Fin bankCount, (strips bank).Contains point

/-- Strict membership in the physical interior of one original graph strip. -/
@[expose] def Interior (strip : GraphStrip) (point : Point Rational) : Prop :=
  strip.horizontal.lower < point.x ∧ point.x < strip.horizontal.upper ∧
    strip.lowerAt point.x < point.y ∧ point.y < strip.upperAt point.x

set_option genInjectivity false in
/-- An accepted sewing of graph strips with an exact common region and disjoint interiors.

Coverage concerns the independently supplied physical region. The strip banks
and endpoint correspondence remain the actual inputs of the accepted sewing.
-/
structure Region {layout : Sewing strips cuts points} {identifications : layout.Identifications}
    (prepared : layout.Preparation identifications) (inside : Point Rational → Prop) where
  /-- The declared reversals and checked oriented incidence are valid. -/
  accepted : prepared.Accepted
  /-- Every original strip has positive horizontal width. -/
  proper : ∀ bank, (strips bank).horizontal.lower < (strips bank).horizontal.upper
  /-- The original closed strip images cover the independent region exactly. -/
  covers : CoversRegion strips inside
  /-- No physical point belongs to two distinct original strip interiors. -/
  disjoint : ∀ first last, first ≠ last → ∀ point, Interior (strips first) point →
    Interior (strips last) point → False

/-- Cover the independently given region by the original generated slab charts.

The common scan uses the retained bank and cell order. At an overlap it
returns the first original occurrence and that exact chart's inverse
preimage, with no change to either bank or the region predicate.
-/
def coverage (layout : Sewing strips cuts points) (proper : ∀ bank,
    (strips bank).horizontal.lower < (strips bank).horizontal.upper)
    (region : Point Rational → Prop) (exact : CoversRegion strips region) :
    CellCoverage (fun (_ : Fin 1) point => point) (fun _ => region) (fun _ => 0)
      (fun cell => (layout.cellStrip cell).box) (fun cell => (layout.cellStrip cell).forward)
      layout.cellWord :=
  GraphStrip.cellCoverage layout.cellStrip layout.cellWord
    (fun cell _ => (layout.banks cell.1).regularAt (layout.regular cell.1) cell.2)
    region (fun point inside => by
      obtain ⟨bank, member⟩ := (exact point).mp inside
      let selected := (layout.banks bank).locate (proper bank) point member
      exact ⟨⟨bank, selected.val⟩, layout.mem_cellWord _, selected.property⟩)

/-- Every generated chart image is contained in that same independently given region. -/
theorem images (layout : Sewing strips cuts points) (region : Point Rational → Prop)
    (exact : CoversRegion strips region) :
    CellImages (fun (_ : Fin 1) point => point) (fun _ => region) (fun _ => 0)
      (fun cell => (layout.cellStrip cell).box) (fun cell => (layout.cellStrip cell).forward)
      layout.cellWord :=
  GraphStrip.cellImages layout.cellStrip layout.cellWord
    (fun cell _ => (layout.banks cell.1).regularAt (layout.regular cell.1) cell.2)
    region (fun cell _ point inside => (exact point).mpr
      ⟨cell.1, (layout.banks cell.1).contains_parent cell.2 inside⟩)

/-- Read the physical curve of one actual original boundary slot, in its positive traversal direction. -/
@[expose] def boundaryCurve (layout : Sewing strips cuts points)
    (slot : Fin layout.triangulation.boundary.length) (time : Rational) : Point Rational :=
  layout.edgePoint (layout.incidence.property.boundaryCorner slot) time

namespace Preparation

variable {layout : Sewing strips cuts points} {identifications : layout.Identifications}

/-- Materialize the original checked exterior cycles using the accepted sewn manifold's own successor. -/
@[expose] def boundary (result : layout.Preparation identifications) (accepted : result.Accepted) :
    BoundaryComponents (result.manifold accepted) :=
  BoundaryComponents.ofManifold (result.manifold accepted)

/-- The actual successor joins the two original physical boundary clocks at one endpoint. -/
theorem boundary_join (result : layout.Preparation identifications) (accepted : result.Accepted)
    (slot : Fin layout.triangulation.boundary.length) :
    layout.boundaryCurve slot 1 =
      layout.boundaryCurve ((result.manifold accepted).nextBoundary slot) 0 := by
  let surface := result.manifold accepted
  let next := surface.nextBoundary slot
  have ends := surface.nextBoundary_endpoints slot
  have first := layout.incidence.property.boundaryCorner_edge slot
  have last := layout.incidence.property.boundaryCorner_edge next
  have firstFinish := congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.finish) first
  have lastStart := congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.start) last
  unfold boundaryCurve
  rw [layout.edgePoint_finish, layout.edgePoint_start]
  exact congrArg points (firstFinish.trans (ends.symm.trans lastStart.symm))

end Preparation

set_option genInjectivity false in
/-- An independently prescribed, already segmented exterior uses the same ordered clocks as the actual sewing.

The original boundary slots form a checked bijection with that separate
word. The bijection commutes with the oriented successor at every segment,
including the closing transitions, and matches its whole physical curve.
-/
structure ExteriorCorrespondence {layout : Sewing strips cuts points} {identifications : layout.Identifications}
    (result : layout.Preparation identifications) (accepted : result.Accepted)
    {segments : Nat} (successor : Fin segments → Fin segments)
    (curve : Fin segments → Rational → Point Rational) where
  /-- Match each independently prescribed segment to its actual original boundary slot. -/
  slots : Bijection segments layout.triangulation.boundary.length
  /-- Actual orientation follows the prescribed successor, including for several exterior components. -/
  ordered : ∀ segment, slots.forward (successor segment) =
    (result.manifold accepted).nextBoundary (slots.forward segment)
  /-- Both curves agree on the original normalized clock at every parameter. -/
  read : ∀ segment time, 0 ≤ time → time ≤ 1 →
    layout.boundaryCurve (slots.forward segment) time = curve segment time

constructive_injectivity ExteriorCorrespondence

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
