module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Reading
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams
import Purelib.Data.Vector.Dependent.Parallel

/-! # Bounded signed period checking on the original compatible chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}

set_option genInjectivity false in
/-- The original mesh's face preparations and actual paired metric-overlap checks.

A supplied map belongs to one specific internal edge. Every retained row
is produced from that same map and the two original metric owners.
-/
public structure AtlasPeriodPreparation (mesh : Mesh original charts vertices faces) (depth : Nat)
    (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge) where
  /-- The original geometric and metric preparation attempts at every current face. -/
  face : mesh.FacePeriodPreparation depth
  /-- The deferred original bounded comparison of each actual pair of chart fields. -/
  originalSeams : DependentVector fun edge : Fin mesh.owner.internalEdges.length =>
    Thunk (type_of% (mesh.prepareSeamMetric edge (changes edge)))
  /-- Each deferred row is the same original bounded coefficient comparison at its edge. -/
  originalSeams_get : ∀ edge, (originalSeams.get edge).get = mesh.prepareSeamMetric edge (changes edge)
  /-- Any separately proved identities concern the literal original pullback at the same indexed edge. -/
  seamChecks : DependentVector fun edge : Fin mesh.owner.internalEdges.length =>
    Option (PLift (mesh.SeamMetricIdentity edge (changes edge)))

/-- Retain prepared faces and optional proved overlap identities for the original chart atlas.

An edge with no supplied certificate uses its original bounded comparison.
Both paths certify the same literal pullback of the original target field.
-/
@[noinline] public def prepareAtlasPeriodWithSeamChecks (mesh : Mesh original charts vertices faces) {depth : Nat}
    (face : mesh.FacePeriodPreparation depth)
    (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge)
    (checks : ∀ edge, Option (PLift (mesh.SeamMetricIdentity edge (changes edge)))) :
    AtlasPeriodPreparation mesh depth changes :=
  let original := fun edge => Thunk.mk fun _ => mesh.prepareSeamMetric edge (changes edge)
  ⟨face, DependentVector.ofFn original, by
    intro edge
    rw [DependentVector.ofFn_get]
    rfl, DependentVector.ofFnParallelWith 12 checks⟩

/-- Retain the actual prepared face rows and check the original metric overlaps with the default producer. -/
@[noinline] public def prepareAtlasPeriodFromFaces (mesh : Mesh original charts vertices faces) {depth : Nat}
    (face : mesh.FacePeriodPreparation depth)
    (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge) :
    AtlasPeriodPreparation mesh depth changes :=
  mesh.prepareAtlasPeriodWithSeamChecks face changes (fun _ => none)

/-- Prepare the original chart faces and metric comparisons once through the default producer. -/
@[noinline] public def prepareAtlasPeriod (mesh : Mesh original charts vertices faces) (depth : Nat)
    (changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge) :
    AtlasPeriodPreparation mesh depth changes :=
  mesh.prepareAtlasPeriodFromFaces (mesh.prepareFacePeriods depth) changes

namespace AtlasPeriodPreparation

variable {depth : Nat} {changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge}

/-- Read the original bounded overlap comparisons, including their original failure reports. -/
public def seams (saved : AtlasPeriodPreparation mesh depth changes) :
    type_of% (mesh.prepareSeamMetrics changes) :=
  DependentVector.ofFn fun edge => (saved.originalSeams.get edge).get

/-- The bounded overlap comparison at one edge comes from the same retained deferred row. -/
private theorem seams_get (saved : AtlasPeriodPreparation mesh depth changes)
    (edge : Fin mesh.owner.internalEdges.length) :
    saved.seams.get edge = (saved.originalSeams.get edge).get :=
  DependentVector.ofFn_get _ edge

/-- Readback retains precisely the original bounded comparisons in their original edge order. -/
public theorem seamsOriginal (saved : AtlasPeriodPreparation mesh depth changes) :
    saved.seams = mesh.prepareSeamMetrics changes := by
  apply DependentVector.ext
  intro edge
  rw [seams_get, saved.originalSeams_get, mesh.prepareSeamMetrics_original]

/-- Either retained check established the three coefficient identities at the same original paired edge. -/
@[expose] public def CompatibleAt (saved : AtlasPeriodPreparation mesh depth changes)
    (edge : Fin mesh.owner.internalEdges.length) : Prop :=
  match saved.seamChecks.get edge with
  | some _ => True
  | none => match (saved.originalSeams.get edge).get.2.val with
    | .certified _ => True
    | .inconclusive .. => False

/-- Decide compatibility from the supplied certificate or the original retained bounded comparison. -/
public instance (saved : AtlasPeriodPreparation mesh depth changes) (edge : Fin mesh.owner.internalEdges.length) :
    Decidable (saved.CompatibleAt edge) := by
  unfold CompatibleAt
  cases saved.seamChecks.get edge with
  | some _ => exact .isTrue True.intro
  | none => cases (saved.originalSeams.get edge).get.2.val <;> infer_instance

/-- Read the same original coefficient identities from whichever check certified this paired edge. -/
public theorem seamIdentities (saved : AtlasPeriodPreparation mesh depth changes)
    (edge : Fin mesh.owner.internalEdges.length) (ready : saved.CompatibleAt edge) :
    Field.CoefficientIdentities (charts.observed (mesh.seamChart edge false))
      (saved.seams.get edge).1.source := by
  rw [saved.seams_get]
  cases checked : saved.seamChecks.get edge with
  | some identities =>
    rw [saved.originalSeams_get, mesh.prepareSeamMetric_pullback]
    exact identities.down
  | none =>
    cases compared : (saved.originalSeams.get edge).get.2.val with
    | certified identities => exact identities
    | inconclusive _ _ =>
      unfold CompatibleAt at ready
      rw [checked, compared] at ready
      exact ready.elim

/-- The complete original list of paired edges with unresolved coefficient identities. -/
public def unresolvedSeams (saved : AtlasPeriodPreparation mesh depth changes) :
    List (Fin mesh.owner.internalEdges.length) :=
  (List.ofFn fun edge : Fin mesh.owner.internalEdges.length => edge).filter
    (fun edge => decide (¬ saved.CompatibleAt edge))

set_option genInjectivity false in
/-- A bounded atlas request either identifies an unresolved preparation or retains the actual readings.

The prepared face and seam rows remain indexed by the attempt. The finite
reading uses the supplied auxiliary and native grids once. Its payment
retains the actual allowance even when that allowance misses the request.
-/
public inductive Outcome (saved : AtlasPeriodPreparation mesh depth changes)
    (grid clock : Quadrature) (request : Request) where
  /-- The original face's geometry, metric or winding preparation is unresolved or obstructed. -/
  | face (index : Fin faces) (unready : ¬ saved.face.ReadyAt index)
  /-- The original compared chart coefficients did not certify the selected metric on this overlap. -/
  | seam (edge : Fin mesh.owner.internalEdges.length) (unready : ¬ saved.CompatibleAt edge)
  /-- All preparations passed. The exact original readings retain their finite payment or unresolved residuals. -/
  | observed (ready : ∀ index, saved.face.ReadyAt index) (compatible : ∀ edge, saved.CompatibleAt edge)
      (reading : saved.face.Reading ready grid clock) (payment : reading.samples.Payment request)

/-- Try a rational squared-error request using the original metric, mesh and supplied finite grids. -/
@[noinline] public def request (saved : AtlasPeriodPreparation mesh depth changes)
    (grid clock : Quadrature) (target : Request) : saved.Outcome grid clock target :=
  match saved.face.check with
  | .invalid index failure => .face index failure
  | .valid ready =>
    match Check.check saved.CompatibleAt with
    | .invalid edge failure => .seam edge failure
    | .valid compatible =>
      let reading := saved.face.read ready grid clock
      .observed ready compatible reading (reading.check target)

end AtlasPeriodPreparation

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
