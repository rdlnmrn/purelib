module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Complement
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.AffineAlignment
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.AffineTransport
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original vertex defect on a closed chart mesh link -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex (Column)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {points : Corner mesh.owner → Point Rational}
  {physical : Fin vertices → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertices}
  {commonPosition : Fin vertices → Point Rational → Ambient}
  {maps : Corner mesh.owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Corner mesh.owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertices → Field} {nativeMetrics : Corner mesh.owner → Field}
  {sourceAdmitted : ∀ corner : Corner mesh.owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner : Corner mesh.owner, Metric.Sector (sourceData corner).form}
  (column : Column (points := points) (vertices := physical) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native))

/-- Changing only the Gram index preserves the affine scalar reading. -/
private theorem affineReading_cast {first last : Gram Rational} (same : first = last) (sector : Metric.Sector first)
    (grid clock : Quadrature) :
    (Eq.ndrec (motive := Metric.Sector) sector same).affineReading grid clock = sector.affineReading grid clock := by
  cases same
  rfl

/-- The three consecutive signed discrepancies pay one whole allowance from three equal parts. -/
private theorem closedDefect_paid (measured native transported allowance : Rational)
    (complement : Fraction.abs (measured - native) ≤ allowance / 3)
    (transport : Fraction.abs (native - transported) ≤ allowance / 3)
    (fan : Fraction.abs (transported - 1) ≤ allowance / 3) :
    Fraction.abs (1 - measured) ≤ allowance := by
  let part := allowance / 3
  let first := measured - native
  let second := native - transported
  let last := transported - 1
  rw [Bounds.Abs.abs_sub_comm_direct, show measured - 1 = (first + second) + last by
    dsimp only [first, second, last]
    ring1]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans ?_
  refine (Arithmetic.add_le_add_direct
    ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct complement transport)) fan).trans_eq ?_
  change part + part + part = allowance
  rw [show part + part + part = part * 3 by ring1]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

/-- Select an auxiliary period depth for all three original closed-link discrepancies.

The local allowance is divided equally among the native complements,
the transport of those same sectors, and the common affine fan.
-/
@[noinline] public def closedVertexPeriodDepth (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices)
    (canonical : Source 1) (domain : Interval.Bounds) (allowance : Rational) : Nat :=
  let part := allowance / 3
  max (prepared.vertexComplementPeriodDepth ready vertex canonical domain part)
    (max (Column.affineTransportPeriodDepth (native := native) (mesh.orders vertex) domain part)
      (column.affineLinkPeriodDepth (mesh.surface.links vertex) canonical domain part))

/-- Select the native depth at which the original closed-vertex defect pays its allowance.

The link order is the mesh's checked order. The original chart sectors and
the column's native sectors agree with their full Gram-indexed values.
The same observations, shared grids, transported sectors and checked
common rays occur in all three finite sums.
-/
@[noinline] public def closedVertexClockCutoff (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices)
    (closed : (mesh.orders vertex).closed = true)
    (sameForm : ∀ index, (sourceData (linkCorner mesh vertex index)).form = vertexForm (linkCorner mesh vertex index))
    (sameSector : ∀ index, Eq.ndrec (motive := Metric.Sector) (native (linkCorner mesh vertex index))
      (sameForm index) = prepared.vertexSector ready (linkCorner mesh vertex index))
    (rays : ∀ index, column.AffineLinkRayChecks (mesh.surface.links vertex) index)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1)
    (sourceInside : ∀ index, domain.Contains (vertexForm (linkCorner mesh vertex index)).determinant)
    (commonInside : domain.Contains (commonData vertex).form.determinant)
    (allowance : Rational) (positive : 0 < allowance) (grid : Quadrature)
    (fine : closedVertexPeriodDepth column prepared ready vertex canonical domain allowance ≤ grid.depth) :
    {depth : Nat // ∀ (clock : Quadrature) (reading : Reading prepared ready grid clock), depth ≤ clock.depth →
      Fraction.abs (reading.samples.vertexDefect vertex) ≤ allowance} := by
  let order := mesh.orders vertex
  let link := mesh.surface.links vertex
  let word := order.corners
  let part := allowance / 3
  let complementDepth := prepared.vertexComplementPeriodDepth ready vertex canonical domain part
  let transportDepth := Column.affineTransportPeriodDepth (native := native) order domain part
  let fanDepth := column.affineLinkPeriodDepth link canonical domain part
  have middle := (Order.le_max_right complementDepth (max transportDepth fanDepth)).trans fine
  have partPositive : 0 < part := Field.div_pos_direct positive (by decide +kernel)
  let complement := prepared.vertexComplementClockCutoff ready vertex canonical domain domainPositive unit
    sourceInside part partPositive grid ((Order.le_max_left complementDepth _).trans fine)
  let fan := column.affineLinkClockCutoffOfChecks link closed rays canonical domain domainPositive unit
    commonInside part partPositive grid ((Order.le_max_right transportDepth fanDepth).trans middle)
  refine ⟨max complement.val fan.val, ?_⟩
  intro clock reading enough
  let measured := (word.map reading.samples.sector).sum
  let nativeRead (corner : Corner mesh.owner) := (prepared.vertexSector ready corner).affineReading grid clock
  let transportedRead (index : Fin word.length) := (column.linkSector link index).affineReading grid clock
  let sourceCode (code : Fin (faces * 3)) := (native (Corner.ofCode mesh.owner code)).affineReading grid clock
  let targetCode (code : Fin (faces * 3)) := (column.sectors.get code).affineReading grid clock
  have sourceCovered : ∀ code ∈ word.map Corner.code,
      domain.Contains (sourceData (Corner.ofCode mesh.owner code)).form.determinant := by
    intro code member
    obtain ⟨corner, included, encoded⟩ := Map.mem_map.mp member
    obtain ⟨index, bound, originalRow⟩ := Membership.getElem_of_mem included
    let row := linkCorner mesh vertex ⟨index, bound⟩
    have same : Corner.ofCode mesh.owner code = row :=
      (congrArg (Corner.ofCode mesh.owner) encoded.symm).trans ((Corner.ofCode_code corner).trans originalRow.symm)
    rw [same, sameForm ⟨index, bound⟩]
    exact sourceInside ⟨index, bound⟩
  have targetCovered : ∀ code ∈ word.map Corner.code,
      domain.Contains (commonData (Corner.ofCode mesh.owner code).vertex).form.determinant := by
    intro code member
    obtain ⟨corner, included, encoded⟩ := Map.mem_map.mp member
    have same : (Corner.ofCode mesh.owner code).vertex = vertex :=
      congrArg Corner.vertex ((congrArg (Corner.ofCode mesh.owner) encoded.symm).trans
        (Corner.ofCode_code corner)) |>.trans (link.member_vertex corner included)
    rw [same]
    exact commonInside
  have transport := column.affineReadings_error_of_transportDepth order grid (fun _ => clock) domain
    domainPositive unit sourceCovered targetCovered part partPositive
    ((Order.le_max_left transportDepth fanDepth).trans middle)
  change Fraction.abs (((word.map Corner.code).map sourceCode).sum -
    ((word.map Corner.code).map targetCode).sum) ≤ part at transport
  let row := linkCorner mesh vertex
  have wordOriginal : List.ofFn row = word := OfFn.Basic.ofFn_getElem word
  have sourceOriginal : (word.map Corner.code).map sourceCode = word.map nativeRead := by
    rw [Map.map_map, ← wordOriginal, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
    apply OfFn.Basic.ofFn_congr
    intro index
    change sourceCode (row index).code = nativeRead (row index)
    unfold sourceCode nativeRead
    rw [Corner.ofCode_code, ← sameSector index]
    exact (affineReading_cast (sameForm index) (native (row index)) grid clock).symm
  have targetOriginal : (word.map Corner.code).map targetCode = List.ofFn transportedRead := by
    let read (corner : Corner mesh.owner) := targetCode corner.code
    refine (Map.map_map targetCode Corner.code word).trans ((congrArg (List.map read) wordOriginal.symm).trans ?_)
    rw [OfFn.Basic.map_ofFn]
    apply OfFn.Basic.ofFn_congr
    intro index
    let corner := row index
    let value := column.sectors.get corner.code
    let aligned := (congrArg Corner.vertex (Corner.ofCode_code corner)).trans (link.atVertex index)
    change value.affineReading grid clock =
      (Eq.ndrec (motive := fun v => Metric.Sector (commonData v).form) value aligned).affineReading grid clock
    have transported {first last : Fin vertices} (same : first = last)
        (sector : Metric.Sector (commonData first).form) :
        (Eq.ndrec (motive := fun v => Metric.Sector (commonData v).form) sector same).affineReading grid clock =
          sector.affineReading grid clock := by
      cases same
      rfl
    exact (transported aligned value).symm
  rw [sourceOriginal, targetOriginal] at transport
  rw [reading.samples.vertexDefect_of_closed vertex closed]
  exact closedDefect_paid measured (word.map nativeRead).sum (List.ofFn transportedRead).sum allowance
    (complement.property clock reading ((Order.le_max_left _ _).trans enough)) transport
    (fan.property clock ((Order.le_max_right _ _).trans enough))

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation
