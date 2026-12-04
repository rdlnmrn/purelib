module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Tactic.Ring
-- The finite coordinate and topology checks reduce the original slab generators.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
import Purelib.Integration.Partition.Interval.Chain -- shake: keep
-- The accepted check reduces the bounded occurrence-matching table.
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation -- shake: keep
import Purelib.Data.List.Permutation -- shake: keep

/-! # The sewn square ring in the three-by-three unit grid -/

namespace Purelib.Examples.Geometry.SquareRing

open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Gaussian.Basic (Canonical)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The row-major unit grid with its middle cell omitted. -/
@[expose] public def cellIndex (bank : Fin 8) : Nat := if bank.val < 4 then bank.val else bank.val + 1

/-- The column of the original unit grid cell. -/
@[expose] public def column (bank : Fin 8) : Fin 3 := ⟨cellIndex bank % 3, Nat.mod_lt _ (by decide +kernel)⟩

/-- The row of the original unit grid cell. -/
@[expose] public def row (bank : Fin 8) : Fin 3 := ⟨(cellIndex bank / 3) % 3, Nat.mod_lt _ (by decide +kernel)⟩

/-- The exact rational value of a nonnegative lattice coordinate. -/
@[expose] public def coordinate (value : Nat) : Rational := value

/-- Consecutive grid coordinates have strictly positive distance. -/
public theorem gridStep : ∀ index : Fin 3, coordinate index.val < coordinate (index.val + 1) := by
  decide +kernel

/-- The original closed unit cell at its actual retained row and column. -/
@[expose] public def boxes (bank : Fin 8) : Box :=
  ⟨coordinate (column bank).val, coordinate ((column bank).val + 1),
    coordinate (row bank).val, coordinate ((row bank).val + 1),
    (gridStep (column bank)).le, (gridStep (row bank)).le⟩

/-- The eight original grid cells as graph strip charts in the plane. -/
@[expose] public def strips (bank : Fin 8) : GraphStrip := .ofBox (boxes bank)

/-- Each original strip has positive horizontal width. -/
public theorem proper (bank : Fin 8) : (strips bank).horizontal.lower < (strips bank).horizontal.upper :=
  gridStep (column bank)

/-- The eight source charts have constant ordinate graphs with positive separation. -/
public theorem regular (bank : Fin 8) : (strips bank).Regular :=
  GraphStrip.ofBox_regular (boxes bank) (gridStep (row bank))

/-- The closed outer square with its open central square removed. -/
@[expose] public def Contains (point : Point Rational) : Prop :=
  0 ≤ point.x ∧ point.x ≤ 3 ∧ 0 ≤ point.y ∧ point.y ≤ 3 ∧
    (point.x ≤ 1 ∨ 2 ≤ point.x ∨ point.y ≤ 1 ∨ 2 ≤ point.y)

/-- Exact physical membership uses the retained rational box and hole comparisons. -/
public instance containsDecidable (point : Point Rational) : Decidable (Contains point) := by
  unfold Contains
  infer_instance

/-- Every physical point of the square ring is in the closed right half-plane. -/
public theorem horizontal_nonnegative {point : Point Rational} (inside : Contains point) : 0 ≤ point.x := inside.1

/-- Every retained unit cell lies in the outer square and on one side of the open hole. -/
private theorem cellBounds : ∀ bank : Fin 8,
    0 ≤ (boxes bank).xLower ∧ (boxes bank).xUpper ≤ 3 ∧ 0 ≤ (boxes bank).yLower ∧ (boxes bank).yUpper ≤ 3 ∧
      ((boxes bank).xUpper ≤ 1 ∨ 2 ≤ (boxes bank).xLower ∨
        (boxes bank).yUpper ≤ 1 ∨ 2 ≤ (boxes bank).yLower) := by
  decide +kernel

/-- Select an original coordinate band, owning the hole endpoints in the adjacent outer band. -/
private def band (value : Rational) : Fin 3 := if value ≤ 1 then 0 else if 2 ≤ value then 2 else 1

/-- The selected coordinate belongs to its original closed band. -/
private theorem band_contains (value : Rational) (lower : 0 ≤ value) (upper : value ≤ 3) :
    coordinate (band value).val ≤ value ∧ value ≤ coordinate ((band value).val + 1) := by
  unfold band
  by_cases first : value ≤ 1
  · rw [ite_eq_left first]
    exact ⟨lower, first⟩
  · rw [ite_eq_right first]
    by_cases last : 2 ≤ value
    · rw [ite_eq_left last]
      exact ⟨last, upper⟩
    · rw [ite_eq_right last]
      exact ⟨(Arithmetic.lt_of_not_ge_direct first).le, (Arithmetic.lt_of_not_ge_direct last).le⟩

/-- A coordinate on either outer side of the hole selects an outer band. -/
private theorem band_outer (value : Rational) (outside : value ≤ 1 ∨ 2 ≤ value) : band value ≠ 1 := by
  unfold band
  by_cases first : value ≤ 1
  · rw [ite_eq_left first]
    decide +kernel
  · rw [ite_eq_right first, ite_eq_left (outside.resolve_left first)]
    decide +kernel

/-- Compress the row-major grid position to the bank index of a noncentral cell. -/
private def bankIndex (x y : Fin 3) : Nat :=
  let index := x.val + 3 * y.val
  if index < 4 then index else index - 1

/-- The compressed position fits in the bounded bank carrier. -/
private theorem bankIndex_lt : ∀ x y : Fin 3, bankIndex x y < 8 := by
  decide +kernel

/-- Select the actual original bank of a noncentral grid position. -/
private def chooseCell (x y : Fin 3) : Fin 8 := ⟨bankIndex x y, bankIndex_lt x y⟩

/-- The selected original bank restores both coordinates of the noncentral grid position. -/
private theorem chooseCell_readback : ∀ x y : Fin 3, x ≠ 1 ∨ y ≠ 1 →
    column (chooseCell x y) = x ∧ row (chooseCell x y) = y := by
  decide +kernel

/-- The retained closed cells cover exactly the prescribed square ring, including both boundary cycles. -/
public theorem covers : Sewing.CoversRegion strips Contains := by
  intro point
  constructor
  · intro inside
    have x := band_contains point.x inside.1 inside.2.1
    have y := band_contains point.y inside.2.2.1 inside.2.2.2.1
    have outer : band point.x ≠ 1 ∨ band point.y ≠ 1 := by
      rcases inside.2.2.2.2 with left | right | bottom | top
      · exact .inl (band_outer _ (.inl left))
      · exact .inl (band_outer _ (.inr right))
      · exact .inr (band_outer _ (.inl bottom))
      · exact .inr (band_outer _ (.inr top))
    let bank := chooseCell (band point.x) (band point.y)
    obtain ⟨horizontal, vertical⟩ := chooseCell_readback (band point.x) (band point.y) outer
    apply Exists.intro bank
    apply (GraphStrip.ofBox_contains (boxes bank) point).mpr
    change coordinate (column bank).val ≤ point.x ∧ point.x ≤ coordinate ((column bank).val + 1) ∧
      coordinate (row bank).val ≤ point.y ∧ point.y ≤ coordinate ((row bank).val + 1)
    rw [horizontal, vertical]
    exact ⟨x.1, x.2, y.1, y.2⟩
  · intro supported
    obtain ⟨bank, inside⟩ := supported
    have cell := (GraphStrip.ofBox_contains (boxes bank) point).mp inside
    have bounds := cellBounds bank
    refine ⟨bounds.1.trans cell.1, cell.2.1.trans bounds.2.1, bounds.2.2.1.trans cell.2.2.1,
      cell.2.2.2.trans bounds.2.2.2.1, ?_⟩
    rcases bounds.2.2.2.2 with left | right | bottom | top
    · exact .inl (cell.2.1.trans left)
    · exact .inr (.inl (right.trans cell.1))
    · exact .inr (.inr (.inl (cell.2.2.2.trans bottom)))
    · exact .inr (.inr (.inr (top.trans cell.2.2.1)))

/-- Distinct retained cells have one pair of weakly separated coordinate intervals. -/
private theorem separatedCells : ∀ first last : Fin 8, first ≠ last →
    (boxes first).xUpper ≤ (boxes last).xLower ∨ (boxes last).xUpper ≤ (boxes first).xLower ∨
      (boxes first).yUpper ≤ (boxes last).yLower ∨ (boxes last).yUpper ≤ (boxes first).yLower := by
  decide +kernel

/-- The interiors of distinct original grid pieces are disjoint. -/
public theorem disjointInteriors {first last : Fin 8} (different : first ≠ last) {point : Canonical}
    (insideFirst : (boxes first).StrictContains point) (insideLast : (boxes last).StrictContains point) : False := by
  rcases separatedCells first last different with left | right | bottom | top
  · exact (lt_irrefl _) (insideFirst.2.1.trans_le (left.trans insideLast.1.le))
  · exact (lt_irrefl _) (insideLast.2.1.trans_le (right.trans insideFirst.1.le))
  · exact (lt_irrefl _) (insideFirst.2.2.2.trans_le (bottom.trans insideLast.2.2.1.le))
  · exact (lt_irrefl _) (insideLast.2.2.2.trans_le (top.trans insideFirst.2.2.1.le))

/-- Each unit grid cell generates exactly one original strip slab. -/
@[expose] public def banks (bank : Fin 8) : Slabs (strips bank) [] := Slabs.ofCuts (strips bank) [] (proper bank)

/-- The uncut strip has exactly one original slab. -/
public theorem bankSize (bank : Fin 8) : (banks bank).intervals.length = 1 := by
  rw [banks, Slabs.ofCuts_nil_intervals]
  rfl

/-- The sixteen common lattice vertices in their row-major order. -/
@[expose] public def points (label : Fin 16) : Point Rational :=
  ⟨coordinate (label.val % 4), coordinate (label.val / 4)⟩

/-- A unit-cell corner written as an original lattice index. -/
@[expose] public def labelValue (bank : Fin 8) (corner : Fin 4) : Nat :=
  (column bank).val + corner.val % 2 + 4 * ((row bank).val + corner.val / 2)

/-- All four corners of every retained unit cell lie in the common lattice. -/
public theorem labelBound : ∀ (bank : Fin 8) (corner : Fin 4), labelValue bank corner < 16 := by
  decide +kernel

/-- The common lattice index of the original numbered corner. -/
@[expose] public def labelCode (bank : Fin 8) (corner : Fin 4) : Fin 16 :=
  ⟨labelValue bank corner, labelBound bank corner⟩

/-- Select the same corner in the actual generated slab vertex carrier. -/
@[expose] public def localVertex (bank : Fin 8) (corner : Fin 4) : (banks bank).Vertex :=
  corner.cast (by rw [bankSize])

/-- Each slab vertex reads its original common grid coordinate. -/
public theorem coordinateReadback : ∀ (bank : Fin 8) (corner : Fin 4),
    points (labelCode bank corner) = (banks bank).vertex (localVertex bank corner) := by
  decide +kernel

/-- Distinct local corners select distinct common grid coordinates. -/
public theorem labelCodeInjective : ∀ (bank : Fin 8) (first last : Fin 4),
    labelCode bank first = labelCode bank last → first = last := by
  decide +kernel

/-- Read an old slab vertex as its four-corner lattice code. -/
@[expose] public def cornerCode (bank : Fin 8) (endpoint : (banks bank).Vertex) : Fin 4 :=
  endpoint.cast (by rw [bankSize])

/-- Readback restores the same original slab vertex. -/
public theorem localVertex_readback (bank : Fin 8) (endpoint : (banks bank).Vertex) :
    localVertex bank (cornerCode bank endpoint) = endpoint := Fin.ext rfl

/-- The exact bank and common labels of the eight cells surrounding the open centre. -/
@[expose] public def layout : Sewing strips (fun _ => []) points :=
  Sewing.ofBanks banks regular (fun bank vertex => labelCode bank (cornerCode bank vertex))
    (fun bank vertex => (coordinateReadback bank _).trans
      (congrArg (banks bank).vertex (localVertex_readback bank vertex)))
    (fun bank _ _ equal => Fin.ext (congrArg (fun index : Fin 4 => index.val) (labelCodeInjective bank _ _ equal)))

/-- Each sewn bank is the unchanged uncut cell of its original unit grid square. -/
public theorem bank_eq (bank : Fin 8) : layout.banks bank = Slabs.ofCuts (strips bank) [] (proper bank) := (rfl)

/-- The accepted grid decomposition has executable coverage of the prescribed physical ring. -/
public def coverage := layout.coverage proper Contains covers

/-- The lower and upper ordinate of a cell differ by one. -/
private theorem cellHeight : ∀ bank : Fin 8, (boxes bank).yUpper - (boxes bank).yLower = 1 := by
  decide +kernel

/-- The chart translates vertically by the original cell's lower ordinate. -/
private theorem chart_value (bank : Fin 8) (point : Point Rational)
    (inside : (strips bank).horizontal.Contains point.x) :
    (strips bank).forward.eval point = ⟨point.x, (boxes bank).yLower + point.y⟩ := by
  rw [GraphStrip.forward_eval (regular bank) point inside, strips, GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt,
    cellHeight]
  exact Point.ext rfl (congrArg ((boxes bank).yLower + ·) (Fraction.Field.mul_one_direct _))

/-- The actual charted edge is the affine segment between the original common endpoints. -/
public theorem edgePoint_affine (corner : Corner layout.triangulation) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    layout.edgePoint corner time =
      Point.Affine.affineCombination (1 - time) (points corner.vertex) time (points corner.next.vertex) := by
  let bank := (layout.source corner.face).1
  have start := (chart_value bank (layout.sourcePoint corner) (layout.sourcePoint_inside corner)).symm.trans
    (layout.sourcePoint_eval corner)
  have finish := (chart_value bank (layout.sourcePoint corner.next) (layout.sourcePoint_inside corner.next)).symm.trans
    (layout.sourcePoint_eval corner.next)
  change (strips bank).forward.eval (layout.edgeParameter corner time) = _
  rw [chart_value bank _ (layout.edgeParameter_inside corner time lower upper), ← start, ← finish]
  apply Point.ext
  · rfl
  · change (boxes bank).yLower + (layout.edgeParameter corner time).y = _
    rw [Sewing.edgeParameter, Point.Affine.affineCombination_y, Point.Affine.affineCombination_y]
    dsimp only
    ring1

/-- The computed edge pairs identify the actual affine curves with reversed normalized time. -/
public def identifications : layout.Identifications where
  mate := layout.incidence.property.mate
  reversed first last pair time lower upper := by
    have edges := layout.incidence.property.mate_edge first last pair
    have starts := congrArg (fun edge : Stokes.OrientedEdge 16 => edge.start) edges
    have finishes := congrArg (fun edge : Stokes.OrientedEdge 16 => edge.finish) edges
    change last.vertex = first.next.vertex at starts
    change last.next.vertex = first.vertex at finishes
    have reverseLower : 0 ≤ (1 - time) := Arithmetic.sub_nonneg_direct upper
    have reverseUpper : 1 - time ≤ 1 :=
      (Arithmetic.sub_le_sub_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1)
    rw [edgePoint_affine first time lower upper, edgePoint_affine last _ reverseLower reverseUpper, starts, finishes]
    apply Point.ext
    · rw [Point.Affine.affineCombination_x, Point.Affine.affineCombination_x]
      ring1
    · rw [Point.Affine.affineCombination_y, Point.Affine.affineCombination_y]
      ring1

/-- The square ring's checked sewing from its original paired affine curves. -/
public def preparation : layout.Preparation identifications := layout.prepare identifications

/-- The link order follows the actual original edge incidence at each grid vertex. -/
@[expose] public def orders : VectorData (LinkOrder layout.triangulation) 16 :=
  vectorOfFn layout.incidence.property.linkOrder

/-- Read the success bit of the exact bounded link check. -/
private def linkAccepted (vertex : Fin 16) : Bool :=
  match VertexLink.prepare layout.incidence.property vertex (orders vertex) with
  | .link _ => true
  | _ => false

/-- Every original vertex check in the square ring accepts. -/
private theorem linksAccepted : ∀ vertex : Fin 16, linkAccepted vertex = true := by
  decide +kernel

/-- Recover the original vertex link from its successful bounded check. -/
private theorem checkedLink (vertex : Fin 16) : VertexLink layout.incidence.property vertex (orders vertex) := by
  have check := linksAccepted vertex
  unfold linkAccepted at check
  split at check
  · assumption
  · cases check

/-- The original square ring has a checked vertex link at every lattice vertex. -/
public theorem manifold : Manifold (layout.incidence : Gluing layout.triangulation) orders :=
  ⟨layout.incidence.property, checkedLink⟩

/-- The declared pairing is the original checked edge pairing. -/
private theorem pairing (corner : Corner layout.triangulation) :
    layout.incidence.property.mate corner = identifications.mate corner := (rfl)

/-- The original sewing checks every pairing and every ordered vertex link. -/
public theorem accepted : preparation.Accepted := by
  change (layout.prepare identifications).Accepted
  with_reducible
    exact @Sewing.prepare_accepted 8 16 strips (fun _ => []) points layout identifications pairing orders manifold

/-- The physical interior of an original strip is the open interior of its same grid box. -/
private theorem interiorBox (bank : Fin 8) (point : Point Rational) :
    Sewing.Interior (strips bank) point ↔ (boxes bank).StrictContains ⟨point.x, point.y⟩ := by
  unfold Sewing.Interior Box.StrictContains
  rw [strips, GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt]
  exact Iff.rfl

/-- The accepted sewn unit cells realize the exact square ring with pairwise disjoint physical interiors. -/
public theorem region : Sewing.Region preparation Contains := by
  with_reducible
    exact ⟨accepted, proper, covers, fun first last different point insideFirst insideLast =>
      disjointInteriors different ((interiorBox first point).mp insideFirst) ((interiorBox last point).mp insideLast)⟩

/-- The actual exterior cycles of the accepted square-ring triangulation. -/
@[expose] public def boundary : BoundaryComponents manifold := BoundaryComponents.ofManifold manifold

/-- The oriented start-vertex labels of each actual boundary cycle. -/
@[expose] public def boundaryLabels : List (List (Fin 16)) :=
  boundary.decomposition.components.map fun component =>
    component.nodes.map fun slot => (layout.triangulation.boundary[slot.val]'slot.isLt).start

/-- The original boundary traverses the outer square positively and the hole negatively. -/
public theorem boundaryLabels_eq : boundaryLabels =
    [[0, 1, 2, 3, 7, 11, 15, 14, 13, 12, 8, 4], [6, 5, 9, 10]] := by
  decide +kernel

/-- The mesh's independent piece, edge and vertex count is that of an annulus. -/
public theorem eulerCharacteristic : layout.triangulation.eulerCharacteristic = 0 := by
  decide +kernel

end Purelib.Examples.Geometry.SquareRing
