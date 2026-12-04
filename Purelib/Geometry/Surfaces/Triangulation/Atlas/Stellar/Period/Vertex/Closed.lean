module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Chart
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Interval.Arithmetic

/-! # Certifying the original measured defect of a closed mesh vertex -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

namespace FacePeriodPreparation

/-- Shared period and native cutoffs proving the bound on the original closed-vertex observation. -/
public abbrev ClosedVertexCutoffs (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices) (allowance : Rational) :=
  (period : Nat) × ∀ (grid : Quadrature), period ≤ grid.depth →
    {native : Nat // ∀ (clock : Quadrature) (reading : Reading prepared ready grid clock), native ≤ clock.depth →
      Fraction.abs (reading.samples.vertexDefect vertex) ≤ allowance}

end FacePeriodPreparation

namespace VertexChartProgram

open FacePeriodPreparation (linkCorner vertexForm)

/-- Enclose a finite list of positive exact rationals by taking their endpoint hull.

The empty list starts at one. The minimum denominator bound comes from
the computed endpoints of the same finite list.
-/
private def positiveHull : ∀ values : List Rational, (∀ value ∈ values, 0 < value) →
    {bounds : Interval.Bounds // 0 < bounds.lower ∧ ∀ value ∈ values, bounds.Contains value}
  | [], _ => ⟨Interval.Arithmetic.constant 1, by decide +kernel, fun _ absent => nomatch absent⟩
  | value :: remaining, positive =>
      let first := Interval.Arithmetic.constant value
      let rest := positiveHull remaining (fun item member => positive item (.tail _ member))
      ⟨Interval.Arithmetic.hull first rest.val,
        Basic.lt_min (positive value (.head _)) rest.property.1,
        fun item member => by
          cases member with
          | head =>
              exact Interval.Arithmetic.hull_contains_left first rest.val
                ⟨Basic.le_refl value, Basic.le_refl value⟩
          | tail _ included =>
              exact Interval.Arithmetic.hull_contains_right first rest.val (rest.property.2 item included)⟩

variable (program : VertexChartProgram mesh)
  {germs : prepared.NativeGerms ready} {shared : program.CommonData}

/-- A failed closed-vertex check gives the original corner and its exact geometric obstruction. -/
public abbrev ClosedVertexFailure (column : program.CornerColumn germs shared) (vertex : Fin vertices) :=
  let link := mesh.surface.links vertex
  (index : Fin (mesh.orders vertex).corners.length) ×
    Metric.Sector.FanRayFailure (column.linkSector link) (cyclicPredecessor link.length_pos) ⟨0, link.length_pos⟩ index

/-- The selected closed vertex retains its certified schedule or its exact obstructing row. -/
public abbrev ClosedVertexCheck (column : program.CornerColumn germs shared)
    (vertex : Fin vertices) (allowance : Rational) :=
  Sum (program.ClosedVertexFailure column vertex) (Thunk (prepared.ClosedVertexCutoffs ready vertex allowance))

/-- Check the exact common rays and retain the deferred cutoffs from the same original column.

Every determinant is an exact positive Gram determinant from the ready
native and common metric banks. Their finite hull provides all shared
period bounds, including the unit normalization. The numerical schedule
is computed only when the accepted cutoffs are needed.
-/
@[noinline] public def checkClosedVertex (column : program.CornerColumn germs shared) (vertex : Fin vertices)
    (closed : (mesh.orders vertex).closed = true) (canonical : Thunk (Source 1))
    (allowance : Rational) (positive : 0 < allowance) : program.ClosedVertexCheck column vertex allowance := by
  let link := mesh.surface.links vertex
  match column.checkAffineLinkRays link with
  | .invalid index failure => exact .inl ⟨index, failure⟩
  | .valid rays =>
      refine .inr (Thunk.mk fun _ => ?_)
      let source := canonical.get
      let nativeAt (index : Fin (mesh.orders vertex).corners.length) :=
        germs.corner (linkCorner mesh vertex index)
      let determinant (index : Fin (mesh.orders vertex).corners.length) :=
        (nativeAt index).datum.form.determinant
      let common := (shared.get vertex).form.determinant
      let values : List Rational := 1 :: common :: List.ofFn determinant
      have positiveValues : ∀ value ∈ values, 0 < value := by
        intro value member
        change value ∈ 1 :: common :: List.ofFn determinant at member
        cases member with
        | head => exact (by decide +kernel : (0 : Rational) < 1)
        | tail _ rest =>
            cases rest with
            | head => exact (shared.get vertex).positive.2
            | tail _ nativeMember =>
                obtain ⟨index, selected⟩ := mem_ofFn.mp nativeMember
                exact selected ▸ (nativeAt index).datum.positive.2
      let domain := positiveHull values positiveValues
      have unit := domain.property.2 (1 : Rational) (.head _)
      have commonInside := domain.property.2 common (.tail _ (.head _))
      have nativeInside : ∀ index, domain.val.Contains (vertexForm (linkCorner mesh vertex index)).determinant := by
        intro index
        have inside := domain.property.2 (determinant index) (.tail _ (.tail _ (mem_ofFn.mpr ⟨index, rfl⟩)))
        exact Eq.mp (congrArg (fun form => domain.val.Contains form.determinant) (nativeAt index).formOriginal) inside
      let period := FacePeriodPreparation.closedVertexPeriodDepth column prepared ready vertex
        source domain.val allowance
      exact ⟨period, fun grid fine =>
        FacePeriodPreparation.closedVertexClockCutoff column prepared ready vertex closed
          (fun index => (germs.corner (linkCorner mesh vertex index)).formOriginal)
          (fun index => (germs.corner (linkCorner mesh vertex index)).sectorOriginal)
          rays source domain.val domain.property.1 unit nativeInside commonInside allowance positive grid fine⟩

/-- Build the exact native and common banks, transport the actual sectors, and certify one original closed link.

The saved column and its input caches are returned alongside the checked
result so another vertex can reuse the same materialized geometry.
-/
@[noinline] public def prepareClosedVertex (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (vertex : Fin vertices)
    (closed : (mesh.orders vertex).closed = true) (canonical : Source 1)
    (allowance : Rational) (positive : 0 < allowance) :
    (germs : prepared.NativeGerms ready) × (shared : program.CommonData) ×
      (column : program.CornerColumn germs shared) × program.ClosedVertexCheck column vertex allowance :=
  let germs := prepared.nativeGerms ready
  let shared := program.commonData
  let column := program.column germs shared
  ⟨germs, shared, column,
    program.checkClosedVertex column vertex closed (Thunk.mk fun _ => canonical) allowance positive⟩

end VertexChartProgram

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
