module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Closed
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Accuracy.Occurrences
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples.Budget
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Data.List.Filter
import Purelib.Data.Vector.Dependent.Parallel

/-! # The original interior vertex attempts of one chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.VertexChartProgram

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}

set_option genInjectivity false in
/-- All original interior vertex attempts indexed by the same retained column.

Each row keeps its original interior-list occurrence. Accepted rows
provide cutoffs for that occurrence's actual measured defect. Failed
rows retain the precise ray obstruction at that original link.
-/
public structure VertexAttempts (program : VertexChartProgram mesh)
    (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face) (request : Request) where
  /-- The native metric datums and sectors of the original ready face observations. -/
  germs : prepared.NativeGerms ready
  /-- The exact common vertex metric datums. -/
  shared : program.CommonData
  /-- The actual column transporting those same native sectors to those same common datums. -/
  column : program.CornerColumn germs shared
  /-- The original interior positions with the exact local error allowance for this request. -/
  rows : DependentVector fun index : Fin mesh.surface.interiorVertices.length =>
    program.ClosedVertexCheck column (mesh.surface.interiorVertices.get index)
      (PeriodSamples.localAllowance mesh.surface request)

/-- Each retained interior-list row has a closed original link. -/
private theorem interior_closed (index : Fin mesh.surface.interiorVertices.length) :
    (mesh.orders (mesh.surface.interiorVertices.get index)).closed = true := by
  have member : mesh.surface.interiorVertices.get index ∈ mesh.surface.interiorVertices :=
    List.getElem_mem index.isLt
  exact (Filter.mem_filter.mp member).2

/-- Check every original interior link with the same native bank, common datums, and transported column.

The period source is shared by all deferred schedules. The local residual
allowance is chosen once for the mesh. Rows keep the same original position used by the signed
vertex-defect inventory.
-/
@[noinline] public def prepareVertexAttempts (program : VertexChartProgram mesh)
    (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face) (request : Request) :
    VertexAttempts program prepared ready request :=
  let germs := prepared.nativeGerms ready
  let shared := program.commonData
  let column := program.column germs shared
  let canonical := Thunk.mk fun _ => Source.build 1 (by decide +kernel)
  let allowance := PeriodSamples.localAllowance mesh.surface request
  let positive := PeriodSamples.localAllowance_positive mesh.surface request
  let rows := DependentVector.ofFnParallelWith 8 fun index =>
    program.checkClosedVertex column (mesh.surface.interiorVertices.get index) (interior_closed index)
      canonical allowance positive
  ⟨germs, shared, column, rows⟩

namespace VertexAttempts

variable {program : VertexChartProgram mesh} {prepared : mesh.FacePeriodPreparation depth}
  {ready : ∀ face, prepared.ReadyAt face} {request : Request}

/-- The retained attempt at this original interior-list position accepted its actual affine fan. -/
@[expose] public def ReadyAt (attempts : VertexAttempts program prepared ready request)
    (index : Fin mesh.surface.interiorVertices.length) : Prop :=
  match attempts.rows.get index with | .inl _ => False | .inr _ => True

/-- Decide success by inspecting the already stored row. -/
public instance (attempts : VertexAttempts program prepared ready request)
    (index : Fin mesh.surface.interiorVertices.length) : Decidable (attempts.ReadyAt index) := by
  unfold ReadyAt
  cases attempts.rows.get index <;> infer_instance

/-- Check all original interior-list rows and report the first rejected bounded position, if any. -/
public def check (attempts : VertexAttempts program prepared ready request) : Check attempts.ReadyAt :=
  Check.check _

/-- Recover the successful schedule from the original row. -/
private def schedule (attempts : VertexAttempts program prepared ready request)
    (index : Fin mesh.surface.interiorVertices.length) (accepted : attempts.ReadyAt index) :
    prepared.ClosedVertexCutoffs ready (mesh.surface.interiorVertices.get index)
      (PeriodSamples.localAllowance mesh.surface request) := by
  cases saved : attempts.rows.get index with
  | inr cutoff => exact cutoff.get
  | inl _ =>
    unfold ReadyAt at accepted
    rw [saved] at accepted
    exact False.elim accepted

/-- Read all retained successful original vertex schedules for the shared observation grids. -/
@[noinline] public def cutoffs (attempts : VertexAttempts program prepared ready request)
    (accepted : ∀ index, attempts.ReadyAt index) : prepared.VertexCutoffs ready request :=
  DependentVector.ofFn fun index =>
    let saved := attempts.schedule index (accepted index)
    ⟨saved.1, fun grid fine =>
      let native := saved.2 grid fine
      ⟨native.val, fun clock enough reading => native.property clock reading enough⟩⟩

end VertexAttempts

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.VertexChartProgram
