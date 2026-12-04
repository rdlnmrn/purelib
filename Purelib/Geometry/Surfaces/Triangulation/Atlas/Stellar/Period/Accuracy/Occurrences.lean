module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Accuracy
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Order

/-! # Common finite cutoffs of actual paired sides and closed vertex links -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

set_option genInjectivity false in
/-- The sufficient period depth and native cutoff of one retained original observation condition. -/
public structure ResidualCutoffs
    (holds : ∀ {grid clock}, Reading prepared ready grid clock → Prop) where
  /-- The minimum shared period depth for this particular original observation. -/
  period : Nat
  /-- The native cutoff of this observation on the actual shared period grid. -/
  native : ∀ grid : Quadrature, period ≤ grid.depth → {minimum : Nat //
    ∀ clock : Quadrature, minimum ≤ clock.depth → ∀ reading : Reading prepared ready grid clock, holds reading}

/-- The actual original paired sides, each with its own retained accuracy schedule. -/
public abbrev SeamCutoffs (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request) :=
  DependentVector (fun index : Fin mesh.owner.internalEdges.length =>
    ResidualCutoffs (fun {grid clock} (reading : Reading prepared ready grid clock) =>
      Purelib.Data.Rat.Fraction.abs
        (reading.samples.seamResidual (mesh.surface.incidence.internalCornerPair index)) ≤
          PeriodSamples.localAllowance mesh.surface request))

/-- The original interior vertex links, each with its own retained accuracy schedule. -/
public abbrev VertexCutoffs (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request) :=
  DependentVector (fun index : Fin mesh.surface.interiorVertices.length =>
    ResidualCutoffs (fun {grid clock} (reading : Reading prepared ready grid clock) =>
      Purelib.Data.Rat.Fraction.abs (reading.samples.vertexDefect (mesh.surface.interiorVertices.get index)) ≤
        PeriodSamples.localAllowance mesh.surface request))

/-- Combine the retained original local seam and vertex cutoff families at the same shared grids.

The maximum reads the exact retained row at each original occurrence.
Native cutoffs are computed once after the actual common period grid
has been selected. Each original row justifies its own signed residual.
-/
@[noinline] public def boundaryCutoffsOfRows {request : Request}
    (seams : SeamCutoffs prepared ready request) (vertices : VertexCutoffs prepared ready request) :
    BoundaryCutoffs prepared ready request := by
  let seamPeriod := seams.maximum fun _ row => row.period
  let vertexPeriod := vertices.maximum fun _ row => row.period
  refine ⟨Nat.max seamPeriod vertexPeriod, ?_⟩
  intro grid periodFine
  have seamFine := (Data.Nat.Order.le_max_left seamPeriod vertexPeriod).trans periodFine
  have vertexFine := (Data.Nat.Order.le_max_right seamPeriod vertexPeriod).trans periodFine
  let seamAt (index : Fin mesh.owner.internalEdges.length) :=
    (seams.get index).native grid ((DependentVector.get_le_maximum (fun _ row => row.period) seams index).trans
      seamFine)
  let vertexAt (index : Fin mesh.surface.interiorVertices.length) :=
    (vertices.get index).native grid ((DependentVector.get_le_maximum (fun _ row => row.period) vertices index).trans
      vertexFine)
  let seamRows := DependentVector.ofFn seamAt
  let vertexRows := DependentVector.ofFn vertexAt
  let seamDepth := seamRows.maximum fun _ row => row.val
  let vertexDepth := vertexRows.maximum fun _ row => row.val
  refine ⟨Nat.max seamDepth vertexDepth, ?_⟩
  intro clock nativeFine reading
  have seamsFine := (Data.Nat.Order.le_max_left seamDepth vertexDepth).trans nativeFine
  have verticesFine := (Data.Nat.Order.le_max_right seamDepth vertexDepth).trans nativeFine
  constructor
  · intro seam member
    let original := mesh.surface.incidence.internalCornerPairIndex seam member
    have fine := (DependentVector.get_le_maximum (fun _ row => row.val) seamRows original.val).trans seamsFine
    have observed := (seamRows.get original.val).property clock fine reading
    rw [original.property] at observed
    exact observed
  · intro vertex member
    obtain ⟨index, within, selected⟩ := Data.List.Membership.getElem_of_mem member
    let slot := (⟨index, within⟩ : Fin mesh.surface.interiorVertices.length)
    have fine := (DependentVector.get_le_maximum (fun _ row => row.val) vertexRows slot).trans verticesFine
    have observed := (vertexRows.get slot).property clock fine reading
    have same : mesh.surface.interiorVertices.get slot = vertex := selected
    rw [same] at observed
    exact observed

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation
