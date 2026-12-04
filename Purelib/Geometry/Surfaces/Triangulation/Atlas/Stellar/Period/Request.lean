module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Bank
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Bank
import Purelib.Data.Vector.Dependent

/-! # Read Gauss–Bonnet from the original chart geometry at a requested accuracy -/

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

set_option genInjectivity false in
/-- The original prepared geometry either pays the requested accuracy or identifies an outstanding row.

Every obstruction retains the same original geometry and its checked data.
A paid reading includes the actual shared grids and signed observations.
-/
public inductive RequestedOutcome (saved : AtlasPeriodPreparation mesh depth changes)
    (inverses : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge true)
    (request : Request) where
  /-- The original face's bounded preparation has an unresolved or obstructed condition. -/
  | face (index : Fin faces) (failure : ¬ saved.face.ReadyAt index)
  /-- The original directed chart overlap still has a failed metric coefficient identity search. -/
  | metric (edge : Fin mesh.owner.internalEdges.length) (failure : ¬ saved.CompatibleAt edge)
  /-- The actual submitted chart change failed the original paired Jacobian orientation. -/
  | seam {ready : ∀ face, saved.face.ReadyAt face} (attempts : SeamAttempts saved ready inverses)
      (edge : Fin mesh.owner.internalEdges.length) (failure : ¬ attempts.ReadyAt edge)
  /-- This original closed vertex needs a chart program for its genuine endpoint transitions. -/
  | missingCommonChart (index : Fin mesh.surface.interiorVertices.length)
  /-- The checked original corner fan failed on one original closed link. -/
  | vertex {ready : ∀ face, saved.face.ReadyAt face} {program : VertexChartProgram mesh}
      (attempts : VertexChartProgram.VertexAttempts program saved.face ready request)
      (index : Fin mesh.surface.interiorVertices.length) (failure : ¬ attempts.ReadyAt index)
  /-- The original signed atlas readings meet the supplied positive squared Euler request. -/
  | paid {ready : ∀ face, saved.face.ReadyAt face}
      (reading : FacePeriodPreparation.PaidReading saved.face ready request)

/-- Choose the original mesh's common finite observation grids at the supplied accuracy.

Each seam uses its actual rational chart maps in both directions. Closed
links use the supplied genuine common chart program for the original
vertices. Every numerical floor and cutoff belongs to the prepared
original geometry. An atlas with no closed links needs no common program.
-/
@[noinline] public def readRequested (saved : AtlasPeriodPreparation mesh depth changes)
    (inverses : ∀ edge : Fin mesh.owner.internalEdges.length, mesh.SeamChange edge true)
    (common : Option (VertexChartProgram mesh)) (request : Request) :
    RequestedOutcome saved inverses request :=
  match saved.face.check with
  | .invalid face failure => .face face failure
  | .valid ready =>
    match Check.check saved.CompatibleAt with
    | .invalid edge failure => .metric edge failure
    | .valid compatible =>
      let seams := saved.prepareSeamAttempts ready compatible inverses
      match seams.check with
      | .invalid edge failure => .seam seams edge failure
      | .valid oriented =>
        let read (vertexCutoffs : Thunk (FacePeriodPreparation.VertexCutoffs saved.face ready request)) :
            RequestedOutcome saved inverses request :=
          .paid (saved.face.selectPaid ready request (Thunk.mk fun _ =>
            FacePeriodPreparation.boundaryCutoffsOfRows (seams.cutoffs oriented compatible request)
              vertexCutoffs.get))
        if empty : mesh.surface.interiorVertices.length = 0 then
          read (Thunk.mk fun _ => DependentVector.ofFn fun index => Fin.elim0 (index.cast empty))
        else
          match common with
          | none => .missingCommonChart ⟨0, Nat.pos_of_ne_zero empty⟩
          | some program =>
            let vertices := program.prepareVertexAttempts saved.face ready request
            match vertices.check with
            | .invalid index failure => .vertex vertices index failure
            | .valid accepted => read (Thunk.mk fun _ => vertices.cutoffs accepted)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.AtlasPeriodPreparation
