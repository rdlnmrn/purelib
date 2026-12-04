module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Preparation
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Spatial
import Purelib.Data.List.Permutation

/-! # Spatial preparation of an original occurrence surface

The original incidence and submitted links are checked before spatial charts.
The successful chart bank supplies the occurrence matching and its cached
subdivisions, retaining the original cell and face identities.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
  (Gluing LinkOrder OccurrenceIncidence OccurrencePreparation prepareOccurrence)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- The original checks and charts, or their first indexed failure. -/
inductive SpatialPreparation (gluing : Gluing owner)
    (orders : VectorData (LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount) where
  /-- The retained chart bank and occurrence surface share the same spatial inputs. -/
  | surface (charts : Spatial.Charts owner positions) (surface : Surface gluing orders (Spatial.inputs charts))
      (matching_eq : surface.matching = ofSpatial surface.incidence charts)
  /-- The original incidence check failed. -/
  | incidence (result : OccurrencePreparation gluing) (violation : ¬ result.Accepted)
  /-- The submitted order at the indicated original vertex failed. -/
  | link (incidence : OccurrenceIncidence gluing) (vertex : Fin vertexCount)
      (result : incidence.LinkPreparation vertex (orders vertex)) (violation : ¬ result.Accepted)
  /-- The indicated original face has a degenerate spatial edge pair. -/
  | degenerate (incidence : OccurrenceIncidence gluing)
      (links : ∀ vertex, incidence.VertexLink vertex (orders vertex)) (index : Fin faceCount)
      (violation : Vector3.cross (Spatial.firstEdge owner positions index)
        (Spatial.secondEdge owner positions index) = ⟨0, 0, 0⟩)

namespace SpatialPreparation

variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {positions : VectorData (Vector3 Rational) vertexCount}

/-- The original occurrence surface and its spatial charts were prepared. -/
@[expose] def Accepted : SpatialPreparation gluing orders positions → Prop
  | .surface _ _ _ => True
  | _ => False

/-- Recover the actual chart bank from a successful spatial preparation. -/
@[expose] def charts (result : SpatialPreparation gluing orders positions) (accepted : result.Accepted) :
    Spatial.Charts owner positions :=
  match result with
  | .surface charts _ _ => charts
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .degenerate _ _ _ _ => False.elim accepted

/-- Recover the actual surface indexed by the returned chart bank. -/
@[expose] def value (result : SpatialPreparation gluing orders positions) (accepted : result.Accepted) :
    Surface gluing orders (Spatial.inputs (result.charts accepted)) :=
  match result with
  | .surface _ actual _ => actual
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .degenerate _ _ _ _ => False.elim accepted

/-- The returned surface retains the matching derived from its returned charts and incidence. -/
theorem matching_eq (result : SpatialPreparation gluing orders positions) (accepted : result.Accepted) :
    (result.value accepted).matching = ofSpatial (result.value accepted).incidence (result.charts accepted) := by
  cases result with
  | surface charts surface same => exact same
  | incidence _ _ => exact False.elim accepted
  | link _ _ _ _ => exact False.elim accepted
  | degenerate _ _ _ _ => exact False.elim accepted

end SpatialPreparation

/-- Prepare original incidence, links and charts once, then retain their derived matching and locals. -/
@[expose] def prepareSpatial (gluing : Gluing owner)
    (orders : VectorData (LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount) : SpatialPreparation gluing orders positions :=
  match prepareOccurrence gluing with
  | .incidence incidence =>
    let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
    match prepareLinks incidence orders vertices with
    | .rejected vertex result violation => .link incidence vertex result violation
    | .links all =>
      let links := fun vertex => all vertex
        (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)
      match Spatial.prepare owner positions with
      | .degenerate index violation => .degenerate incidence links index violation
      | .charts charts =>
        let matching := ofSpatial incidence charts
        .surface charts ⟨incidence, links, matching, Refinement.locals matching.bank⟩ rfl
  | result@(.cornerInverse _ _) => .incidence result (by subst result; exact id)
  | result@(.slotInverse _ _) => .incidence result (by subst result; exact id)
  | result@(.endpoints _ _) => .incidence result (by subst result; exact id)

/-- A successful spatial preparation retains the local subdivisions of its returned bank.

This law concerns the result of `prepareSpatial`: an independently supplied
`SpatialPreparation.surface` need not have been constructed with these locals.
-/
theorem prepareSpatial_locals (gluing : Gluing owner)
    (orders : VectorData (LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount)
    (accepted : (prepareSpatial gluing orders positions).Accepted) :
    ((prepareSpatial gluing orders positions).value accepted).locals =
      Refinement.locals ((prepareSpatial gluing orders positions).value accepted).matching.bank := by
  cases h : prepareOccurrence gluing with
  | incidence incidence =>
    cases hlinks : prepareLinks incidence orders
        (List.ofFn (fun vertex : Fin vertexCount => vertex)) with
    | rejected vertex result violation =>
      simp only [prepareSpatial, h, hlinks, SpatialPreparation.Accepted] at accepted
    | links all =>
      cases hcharts : Spatial.prepare owner positions with
      | degenerate index violation =>
        simp only [prepareSpatial, h, hlinks, hcharts, SpatialPreparation.Accepted] at accepted
      | charts charts =>
        have result_eq : prepareSpatial gluing orders positions =
            .surface charts
              ⟨incidence,
                (fun vertex => all vertex
                  (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)),
                ofSpatial incidence charts, Refinement.locals (ofSpatial incidence charts).bank⟩ rfl := by
          unfold prepareSpatial
          rewrite [h]
          dsimp only
          rewrite [hlinks]
          dsimp only
          rewrite [hcharts]
          rfl
        generalize hresult : prepareSpatial gluing orders positions = result at accepted ⊢
        have same := result_eq.symm.trans hresult
        cases same
        rfl
  | cornerInverse index violation =>
    simp only [prepareSpatial, h, SpatialPreparation.Accepted] at accepted
  | slotInverse index violation =>
    simp only [prepareSpatial, h, SpatialPreparation.Accepted] at accepted
  | endpoints index violation =>
    simp only [prepareSpatial, h, SpatialPreparation.Accepted] at accepted

/-- The original incidence, submitted links and nondegenerate spatial faces ensure success.

The checked incidence and the supplied incidence certify the same original
gluing and are equal by proof irrelevance. The supplied links consequently
apply to the incidence actually returned by the executable check.
-/
theorem prepareSpatial_accepted (gluing : Gluing owner)
    (orders : VectorData (LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount)
    (incidence : OccurrenceIncidence gluing)
    (links : ∀ vertex, incidence.VertexLink vertex (orders vertex))
    (nondegenerate : ∀ index, Vector3.cross (Spatial.firstEdge owner positions index)
      (Spatial.secondEdge owner positions index) ≠ ⟨0, 0, 0⟩) :
    (prepareSpatial gluing orders positions).Accepted := by
  cases prepareSpatial gluing orders positions with
  | surface charts surface same => exact True.intro
  | incidence result violation =>
    apply violation
    cases result with
    | incidence checked => exact True.intro
    | cornerInverse index bad => exact False.elim (bad (incidence.cornerInverse index))
    | slotInverse index bad => exact False.elim (bad (incidence.slotInverse index))
    | endpoints index bad => exact False.elim (bad (incidence.endpoints index))
  | link checked vertex result violation =>
    have same : checked = incidence := Subsingleton.elim _ _
    have valid : checked.VertexLink vertex (orders vertex) := same ▸ links vertex
    apply violation
    cases result with
    | link value => exact True.intro
    | empty bad => exact False.elim (valid.nonempty bad)
    | duplicate bad => exact False.elim (bad valid.unique)
    | wrongVertex index bad => exact False.elim (bad (valid.atVertex index))
    | missing index bad => exact False.elim (bad (valid.covered index))
    | adjacency index bad => exact False.elim (bad (valid.adjacent index))
    | endpoints bad => exact False.elim (bad valid.endpoints)
  | degenerate checked links index bad => exact False.elim (nondegenerate index bad)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
