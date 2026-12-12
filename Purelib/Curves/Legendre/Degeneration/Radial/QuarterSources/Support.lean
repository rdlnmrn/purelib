module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.Steps.Acquisition.Quarter.Realization.Sources
import Purelib.Curves.Legendre.Degeneration.Radial.ObservationSources.Support
import Purelib.Curves.Legendre.Degeneration.Radial.DifferentialSources.Support

open Purelib.Roots.SquareRoot.Continuation

/-! # Intrinsic support for both actual original and finer quarter realizations -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Input.Realization

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer.Spatial
  renaming Acquisition → LayerAcquisition

variable {site : Fin 2} {parameter : Canonical} {unitQuarter : UnitCircuitQuarter}
variable {leg : Transport.Leg site parameter unitQuarter}
variable {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

attribute [local irreducible] coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] SquareRootTrackEquivalence.ownerRootName

namespace Sources

/-- Both actual quarter realizations supply their identical original source endpoints inside the grid ambient.

Only the original whole assembler factories and endpoint-index casts are
consumed. The old Steps and genuine finer Layer retain their own literal
paid paths, sources, requests and independent root Owners.
-/
theorem assemble_endpoints_inside : {input : Input leg} →
    {sourceOwner : OwnerAt site parameter unitQuarter (of_decide_eq_true rfl) input.sourceEndpoint} →
    {agreement : InitialAgreement input.sourceEndpoint input.sourceReading sourceOwner} →
    (retained : Realization input sourceOwner agreement) →
    (sources : Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) retained) →
    ∀ parent ∈ (assemble retained sources).geometry.parents,
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 0) ∧
        (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 1) := by
  intro input
  cases input with
  | inl originalInput =>
      rcases originalInput with ⟨current, reading, originalOwner, _original, atSource⟩
      intro sourceOwner agreement retained sources parent member
      have factory := assemble_ofSteps atSource retained sources
      have parents := congrArg (fun assembled => assembled.geometry.parents) factory
      have actual := Eq.mp (congrArg (fun parents => parent ∈ parents) parents) member
      exact Observation.Blocks.Sources.assemble_endpoints_inside retained.originalQuarter.cache.val current reading
        originalOwner retained.originalQuarter.steps sourceOwner agreement retained.receipt sources parent actual
  | inr fine =>
      intro sourceOwner agreement retained sources parent member
      have factory := assemble_ofFine fine retained sources
      have parents := (congrArg (fun assembled => assembled.geometry.parents) factory).trans
        (Spine.Sources.Assembled.castEndpoints_parents _ _ _)
      have actual := Eq.mp (congrArg (fun parents => parent ∈ parents) parents) member
      exact LayerAcquisition.Sources.assemble_endpoints_inside fine.numerical.finish
        fine.numerical.parts.remaining fine.numerical.parts.first
        (fun piece member => fine.numerical.layer.queried_of_factory fine.numerical.layer_eq
          fine.numerical.queried piece (fine.numerical.parts.remaining_member piece member))
        (fine.numerical.parts.startOwner sourceOwner fine.numerical.layer_eq)
        (fine.numerical.parts.startAgreement sourceOwner fine.numerical.layer_eq fine.numerical.queried agreement)
        retained.paid sources parent actual

end Sources

end Steps.Acquisition.Quarter.Input.Realization

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
