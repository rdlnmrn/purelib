module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Cutoffs
public import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent.Parallel

/-! # The original signed seam checks and cutoffs on the prepared atlas -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.AtlasPeriodPreparation

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {changes : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge}

/-- The retained preparation attempts on every actual original oriented seam. -/
public abbrev SeamAttempts (saved : AtlasPeriodPreparation mesh depth changes)
    (ready : ∀ face, saved.face.ReadyAt face)
    (inverses : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge true) :=
  DependentVector fun edge : Fin mesh.owner.internalEdges.length =>
    FacePeriodPreparation.SeamOutcome saved.face ready edge (changes edge) (inverses edge)

/-- Prepare every original seam in parallel using the selected metric comparisons and precomputed face admissions. -/
@[noinline] public def prepareSeamAttempts (saved : AtlasPeriodPreparation mesh depth changes)
    (ready : ∀ face, saved.face.ReadyAt face) (compatible : ∀ edge, saved.CompatibleAt edge)
    (inverses : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge true) :
    SeamAttempts saved ready inverses :=
  let admissions := Thunk.pure (saved.face.boundaryAdmissions ready)
  DependentVector.ofFnParallelWith 8 fun edge =>
    FacePeriodPreparation.prepareSeamBounds admissions edge (changes edge) (inverses edge)
      (saved.seams.get edge).1 (saved.seamIdentities edge (compatible edge))

namespace SeamAttempts

variable {saved : AtlasPeriodPreparation mesh depth changes} {ready : ∀ face, saved.face.ReadyAt face}
  {inverses : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge true}

/-- The actual prepared seam at this original index passed its orientation check. -/
@[expose] public def ReadyAt (attempts : SeamAttempts saved ready inverses)
    (edge : Fin mesh.owner.internalEdges.length) : Prop :=
  match attempts.get edge with | .ready _ => True | .orientation .. => False

/-- Read the status of the actual original seam orientation result. -/
public instance (attempts : SeamAttempts saved ready inverses) (edge : Fin mesh.owner.internalEdges.length) :
    Decidable (attempts.ReadyAt edge) := by
  unfold ReadyAt
  cases attempts.get edge <;> infer_instance

/-- Check every original orientation, returning the first failed original seam if there is one. -/
public def check (attempts : SeamAttempts saved ready inverses) : Check attempts.ReadyAt := Check.check _

/-- Recover the actual original successful seam bounds without running the metric or clock checks again. -/
public def bounds (attempts : SeamAttempts saved ready inverses) (edge : Fin mesh.owner.internalEdges.length)
    (accepted : attempts.ReadyAt edge) : FacePeriodPreparation.SeamBounds saved.face ready edge
      (changes edge) (inverses edge) := by
  cases readback : attempts.get edge with
  | ready result => exact result.get
  | orientation _ _ _ =>
    unfold ReadyAt at accepted
    rw [readback] at accepted
    exact False.elim accepted

/-- Compute each original seam's finite grid cutoff from the same retained data. -/
@[noinline] public def cutoffs (attempts : SeamAttempts saved ready inverses) (accepted : ∀ edge, attempts.ReadyAt edge)
    (compatible : ∀ edge, saved.CompatibleAt edge) (request : Request) :
    FacePeriodPreparation.SeamCutoffs saved.face ready request :=
  DependentVector.ofFn fun edge =>
    (attempts.bounds edge (accepted edge)).cutoffs (saved.seams.get edge).1
      (saved.seamIdentities edge (compatible edge)) request

end SeamAttempts

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.AtlasPeriodPreparation
