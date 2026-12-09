module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Preparation
public import Purelib.Data.Fin.Check
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Filter
import Purelib.Data.Vector.Dependent.Parallel

/-! # Original metric and geometry checks and period observations on every mesh face -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (LoopsPeriodPreparation PeriodObservation prepareLoopsPeriod)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}

variable (mesh : Mesh original charts vertices faces)

/-- The exact original geometry and metric preparation retained at each current mesh face.

The metric at a child is its original chart's selected field, read at the
child's actual coordinates. The original mesh remains the owner of the
face indices, including those whose checks need further work.
-/
public abbrev FacePeriodResult (depth : Nat) (face : Fin faces) :=
  LoopsPeriodPreparation (mesh.triangles face).boundaryLoop (charts.observed (mesh.source face)) depth

set_option genInjectivity false in
/-- All finite geometry and metric preparations for the current mesh faces. -/
public structure FacePeriodPreparation (depth : Nat) where
  /-- The selected bounded producer for the original mesh's face rows. -/
  producer : (face : Fin faces) → mesh.FacePeriodResult depth face
  /-- The original exact per-face check outcomes, including all unresolved or invalid faces. -/
  entries : DependentVector (mesh.FacePeriodResult depth)
  /-- Each retained row is the actual output of the selected producer at that original face. -/
  original : ∀ face, entries.get face = producer face

/-- Materialize the selected producer once at each original mesh face in parallel. -/
@[noinline] public def prepareFacePeriodsUsing (depth : Nat)
    (producer : (face : Fin faces) → mesh.FacePeriodResult depth face) : mesh.FacePeriodPreparation depth :=
  ⟨producer, DependentVector.ofFnParallelWith 8 producer, DependentVector.ofFnParallelWith_get 8 producer⟩

/-- Check and retain every original face using the default polygon preparation. -/
@[noinline] public def prepareFacePeriods (depth : Nat) : mesh.FacePeriodPreparation depth :=
  mesh.prepareFacePeriodsUsing depth fun face =>
    prepareLoopsPeriod (mesh.triangles face).boundaryLoop (charts.observed (mesh.source face)) depth

/-- A default bank contains exactly the original bounded polygon preparation at each original face. -/
public theorem prepareFacePeriods_original (depth : Nat) (face : Fin faces) :
    (mesh.prepareFacePeriods depth).entries.get face =
      prepareLoopsPeriod (mesh.triangles face).boundaryLoop (charts.observed (mesh.source face)) depth :=
  (mesh.prepareFacePeriods depth).original face

namespace FacePeriodPreparation

variable {mesh} {depth : Nat}

/-- The same exact check produced a ready source bank at the selected face. -/
@[expose] public def ReadyAt (saved : mesh.FacePeriodPreparation depth) (face : Fin faces) : Prop :=
  match saved.entries.get face with | .ready .. => True | _ => False

/-- Read readiness from the original result constructor. -/
public instance (saved : mesh.FacePeriodPreparation depth) (face : Fin faces) : Decidable (saved.ReadyAt face) := by
  unfold ReadyAt
  cases saved.entries.get face <;> infer_instance

/-- The complete finite list of faces that still have a geometry or metric obligation. -/
public def unresolved (saved : mesh.FacePeriodPreparation depth) : List (Fin faces) :=
  (List.ofFn fun face : Fin faces => face).filter (fun face => decide (¬ saved.ReadyAt face))

/-- An original face is on the complete unresolved list precisely when its own row was not ready. -/
public theorem mem_unresolved (saved : mesh.FacePeriodPreparation depth) (face : Fin faces) :
    face ∈ saved.unresolved ↔ ¬ saved.ReadyAt face := by
  unfold unresolved
  constructor
  · intro unresolvedFace
    exact of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp unresolvedFace).2
  · intro unready
    exact Purelib.Data.List.Filter.mem_filter.mpr
      ⟨Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩, decide_eq_true unready⟩

/-- Check that the retained rows produced the actual source bank for every current face. -/
public def check (saved : mesh.FacePeriodPreparation depth) : Check saved.ReadyAt := Check.check saved.ReadyAt

open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources) in
/-- Read an actual retained successful geometry and source bank without repeating its checks. -/
public def sources (saved : mesh.FacePeriodPreparation depth) (face : Fin faces) (ready : saved.ReadyAt face) :
    (region : Region (mesh.triangles face).boundaryLoop) × PeriodSources region (charts.observed (mesh.source face))
      depth :=
  match h : saved.entries.get face with
  | .ready region sources => ⟨region, sources⟩
  | .geometry .. | .sources .. => False.elim (by simp only [ReadyAt, h] at ready)

/-- A complete bank of exact original finite observations with the supplied shared grids. -/
public abbrev Observations (saved : mesh.FacePeriodPreparation depth) (ready : ∀ face, saved.ReadyAt face)
    (grid clock : Quadrature) :=
  DependentVector fun face => PeriodObservation (saved.sources face (ready face)).2 grid.depth clock.depth

/-- Read every original accepted face once in parallel with the same actual period and native grids. -/
@[noinline] public def observe (saved : mesh.FacePeriodPreparation depth) (ready : ∀ face, saved.ReadyAt face)
    (grid clock : Quadrature) : saved.Observations ready grid clock :=
  DependentVector.ofFnParallelWith 8 fun face =>
    PeriodObservation.observeFrom (saved.sources face (ready face)).2 grid clock grid.depth clock.depth rfl rfl

/-- Read every original accepted face in parallel reusing certified precomputed face areas. -/
@[noinline] public def observeWithAreas (saved : mesh.FacePeriodPreparation depth) (ready : ∀ face, saved.ReadyAt face)
    (grid clock : Quadrature) (areas : Fin faces → Purelib.Data.Rat.Fraction.Rational)
    (areasEq : ∀ face,
      let pair := saved.sources face (ready face)
      areas face = pair.1.surface.readSquareCurvatureOfAdmissions pair.2.curvature pair.2.admission
        pair.2.constantGaussian grid clock) : saved.Observations ready grid clock :=
  DependentVector.ofFnParallelWith 8 fun face =>
    PeriodObservation.observeFromWithArea (saved.sources face (ready face)).2 grid clock grid.depth clock.depth
      rfl rfl (areas face) (areasEq face)

/-- Reusing certified face areas produces the exact same observation bank as `observe`. -/
public theorem observeWithAreas_eq (saved : mesh.FacePeriodPreparation depth) (ready : ∀ face, saved.ReadyAt face)
    (grid clock : Quadrature) (areas : Fin faces → Purelib.Data.Rat.Fraction.Rational)
    (areasEq : ∀ face,
      let pair := saved.sources face (ready face)
      areas face = pair.1.surface.readSquareCurvatureOfAdmissions pair.2.curvature pair.2.admission
        pair.2.constantGaussian grid clock) :
    saved.observeWithAreas ready grid clock areas areasEq = saved.observe ready grid clock := by
  unfold observeWithAreas observe
  rw [DependentVector.ofFnParallelWith_eq, DependentVector.ofFnParallelWith_eq]
  exact DependentVector.ofFn_congr _ _ fun face =>
    PeriodObservation.observeFromWithArea_eq _ grid clock grid.depth clock.depth rfl rfl (areas face) (areasEq face)

/-- A stored face observation is the original signed polygon reading of the same saved source bank and grids. -/
public theorem observe_original (saved : mesh.FacePeriodPreparation depth) (ready : ∀ face, saved.ReadyAt face)
    (grid clock : Quadrature) (face : Fin faces) :
    (saved.observe ready grid clock).get face =
      PeriodObservation.observeFrom (saved.sources face (ready face)).2 grid clock grid.depth clock.depth rfl rfl :=
  DependentVector.ofFnParallelWith_get 8 _ face

end FacePeriodPreparation

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
