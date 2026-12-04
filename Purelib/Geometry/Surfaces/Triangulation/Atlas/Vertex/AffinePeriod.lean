module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex
public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine.Reading
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.Nodup
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.QuotientFreeOmega

/-! # Shared-clock affine readings of the actual common vertex link -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicBijection cyclicBijection_forward cyclicSuccessor)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence

universe u

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Occurrence owner → Point Rational}
  {vertices : Fin vertexCount → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner : Occurrence owner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertexCount → Field} {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner : Occurrence owner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner : Occurrence owner, Metric.Sector (sourceData corner).form}
  (column : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native))

variable {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Reverse the original bounded indices of a nonempty link without rebuilding any sector. -/
private def predecessorRows (link : VertexLink checked vertex order) :
    Bijection (order.corners.length - 1 + 1) order.corners.length where
  forward index := ⟨order.corners.length - (index.val + 1), by
    have positive := link.length_pos
    omega0⟩
  backward index := ⟨order.corners.length - (index.val + 1), by
    have positive := link.length_pos
    omega0⟩
  backward_forward index := by
    apply Fin.ext
    have bounded := index.isLt
    dsimp only
    omega0
  forward_backward index := by
    apply Fin.ext
    have bounded := index.isLt
    dsimp only
    omega0

/-- Read the actual common sector at its original occurrence in the linked vertex. -/
abbrev linkSector (link : VertexLink checked vertex order) (index : Fin order.corners.length) :=
  column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)

/-- The common sectors read in the actual left-to-right sector chronology of the original link. -/
private abbrev predecessorSectors (link : VertexLink checked vertex order)
    (index : Fin (order.corners.length - 1 + 1)) :=
  column.linkSector link ((predecessorRows link).forward index)

/-- The chronological next row reverses the actual successor relation on the original checked link. -/
private theorem predecessorRows_step (link : VertexLink checked vertex order) (closed : order.closed = true)
    (index : Fin (order.corners.length - 1 + 1)) :
    let following := cyclicSuccessor (Nat.zero_lt_succ _) index
    let first := (predecessorRows link).forward index
    let last := (predecessorRows link).forward following
    checked.predecessor (order.corners[first.val]'first.isLt) =
      some (order.corners[last.val]'last.isLt) := by
  dsimp only
  let size := order.corners.length
  have positive := link.length_pos
  have sizeOriginal : size - 1 + 1 = size := Nat.sub_add_cancel positive
  let first := (predecessorRows link).forward index
  let following := cyclicSuccessor (Nat.zero_lt_succ (size - 1)) index
  let last := (predecessorRows link).forward following
  change checked.predecessor (order.corners[first.val]'first.isLt) =
    some (order.corners[last.val]'last.isLt)
  have firstVal : first.val = size - (index.val + 1) := rfl
  have lastVal : last.val = size - (following.val + 1) := rfl
  apply checked.predecessor_successor
  by_cases earlier : index.val + 1 < size - 1 + 1
  · have followingVal : following.val = index.val + 1 := by
      dsimp only [following, cyclicSuccessor]
      rewrite [dite_eq_left earlier]
      rfl
    have adjacent : last.val + 1 = first.val := by omega0
    have bounded : last.val + 1 < size := adjacent.symm ▸ first.isLt
    have step := link.successor_at last bounded
    have corner : order.corners[last.val + 1]'bounded = order.corners[first.val]'first.isLt :=
      getElem_congr rfl adjacent bounded
    exact step.trans (congrArg some corner)
  · have followingVal : following.val = 0 := by
      dsimp only [following, cyclicSuccessor]
      rewrite [dite_eq_right earlier]
      rfl
    have terminal : last = link.lastIndex := Fin.ext (by
      change last.val = size - 1
      omega0)
    have initial : first.val = 0 := by
      have bounded := index.isLt
      omega0
    have atEnd : order.corners[last.val]'last.isLt = link.last :=
      congrArg (fun row : Fin order.corners.length => order.corners[row.val]'row.isLt) terminal
    have atBegin : order.corners[first.val]'first.isLt = link.first :=
      getElem_congr rfl initial first.isLt
    rewrite [atEnd, atBegin]
    exact link.successor_last_of_closed closed

/-- The same original link sectors elect a period floor independently of the supplied clock. -/
def affineLinkPeriodDepth (link : VertexLink checked vertex order)
    (canonical : Source 1) (domain : Interval.Bounds) (radius : Rational) : Nat :=
  Metric.Sector.affineFanPeriodDepth (predecessorSectors column link) canonical domain radius

/-- Pay the actual original common vertex-link fold on the supplied shared grids.

The checked gluing predecessor selects the chronological affine pieces.
The output is stated in the original link order and reuses all retained
sectors, with the same single rational period and clock for both folds.
-/
@[noinline] def affineLinkClockCutoff (link : VertexLink checked vertex order) (closed : order.closed = true)
    (next : Fin order.corners.length → Fin order.corners.length)
    (nextOriginal : ∀ index : Fin order.corners.length, checked.predecessor (order.corners[index.val]'index.isLt) =
      some (order.corners[(next index).val]'(next index).isLt))
    (factors : Fin order.corners.length → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (column.linkSector link (next index)).corner.left =
      scale (factors index) (column.linkSector link index).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin order.corners.length)
    (selectedInside : (column.linkSector link selected).Contains cut)
    (unique : ∀ index, (column.linkSector link index).Contains cut → index = selected)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains (commonData vertex).form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius) (grid : Quadrature)
    (finerGrid : column.affineLinkPeriodDepth link canonical domain radius ≤ grid.depth) :
    {depth : Nat // ∀ (clock : Quadrature), depth ≤ clock.depth →
      Fraction.abs ((List.ofFn fun index => (column.linkSector link index).affineReading grid clock).sum - 1) ≤
        radius} := by
  let count := order.corners.length - 1
  let rows := predecessorRows link
  let advance := cyclicSuccessor (Nat.zero_lt_succ count)
  have ordering : List.Perm (List.ofFn advance) (List.ofFn fun index : Fin (count + 1) => index) := by
    let cycle := cyclicBijection (Nat.zero_lt_succ count)
    have original := cycle.ofFn_perm id
    have same : List.ofFn cycle.forward = List.ofFn advance :=
      OfFn.Basic.ofFn_congr (cyclicBijection_forward (Nat.zero_lt_succ count))
    change List.Perm (List.ofFn cycle.forward) (List.ofFn fun index : Fin (count + 1) => index) at original
    rewrite [same] at original
    exact original
  have adjacent (left right : Fin (count + 1)) (successive : left.val + 1 = right.val) : advance left = right := by
    have bounded : left.val + 1 < count + 1 := successive.symm ▸ right.isLt
    dsimp only [advance, cyclicSuccessor]
    rewrite [dite_eq_left bounded]
    exact Fin.ext successive
  have closing : advance (Fin.last count) = 0 := by
    dsimp only [advance, cyclicSuccessor]
    have terminal : ¬ (Fin.last count).val + 1 < count + 1 := Nat.lt_irrefl _
    rewrite [dite_eq_right terminal]
    rfl
  have original (index : Fin (count + 1)) : rows.forward (advance index) = next (rows.forward index) := by
    let current := rows.forward index
    let following := rows.forward (advance index)
    have actual := predecessorRows_step link closed index
    have supplied := nextOriginal current
    have sameCorner : order.corners[following.val]'following.isLt =
        order.corners[(next current).val]'(next current).isLt :=
      Option.some.inj (actual.symm.trans supplied)
    exact Fin.ext (Nodup.getElem_index_injective link.unique following.isLt (next current).isLt sameCorner)
  let sectors := predecessorSectors column link
  let chosen := rows.backward selected
  have closedJoined (index : Fin (count + 1)) :
      (sectors (advance index)).corner.left = scale (factors (rows.forward index)) (sectors index).corner.right := by
    change (column.linkSector link (rows.forward (advance index))).corner.left =
      scale (factors (rows.forward index)) (column.linkSector link (rows.forward index)).corner.right
    rewrite [original index]
    exact joined (rows.forward index)
  have chosenInside : (sectors chosen).Contains cut := by
    change (column.linkSector link (rows.forward (rows.backward selected))).Contains cut
    rewrite [rows.forward_backward]
    exact selectedInside
  have chosenUnique (index : Fin (count + 1)) (inside : (sectors index).Contains cut) : index = chosen :=
    rows.forward_injective ((unique (rows.forward index) inside).trans (rows.forward_backward selected).symm)
  let cutoff := Metric.Sector.affineFanClockCutoff sectors (commonData vertex).positive advance ordering adjacent
    closing (fun index => factors (rows.forward index)) (fun index => factorPositive (rows.forward index))
    closedJoined cut cutNonzero chosen chosenInside chosenUnique canonical domain domainPositive unit covered
    radius radiusPositive grid finerGrid
  refine ⟨cutoff.val, ?_⟩
  intro clock finer
  let originalReading := fun index => (column.linkSector link index).affineReading grid clock
  have permutation := rows.ofFn_perm originalReading
  have equal := Rat.Linear.sum_permutation id permutation
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at equal
  change (List.ofFn fun index => originalReading (rows.forward index)).sum =
    (List.ofFn originalReading).sum at equal
  change Fraction.abs ((List.ofFn originalReading).sum - 1) ≤ radius
  rewrite [← equal]
  exact cutoff.property clock finer

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column
