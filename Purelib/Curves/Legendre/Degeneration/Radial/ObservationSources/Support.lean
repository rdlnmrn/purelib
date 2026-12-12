module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.Steps.Acquisition.Observation.Source.Assembly
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Support

/-! # Intrinsic ambient support of the same original paid-quarter source parents -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading.Payment
  (widthRequest)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (Endpoint finalTarget)
open Purelib.Curves.Hyperelliptic.Meshes

variable {site : Fin 2} {parameter : Canonical} {unitQuarter : UnitCircuitQuarter}
variable {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 unitQuarter positive} {regular : parameter ≠ criticalValue site}
variable {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

attribute [local irreducible] coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt

namespace Steps.Acquisition.Observation.Blocks.Sources

/-- Every original assembled paid-quarter source endpoint lies in the same canonical grid ambient. -/
theorem assemble_endpoints_inside : (targets : List Endpoint) → (current : Endpoint) →
    (reading : ReadingAt actual current) →
    (originalOwner : OwnerAt site parameter unitQuarter positive current) →
    (original : Steps actual regular current reading originalOwner targets) →
    (sourceOwner : OwnerAt site parameter unitQuarter positive current) →
    (agreement : InitialAgreement current reading sourceOwner) →
    (paid : Acquisition original sourceOwner agreement) →
    (sources : Sources (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) targets current reading originalOwner original sourceOwner agreement paid) →
    ∀ parent ∈ (assemble targets current reading originalOwner original sourceOwner agreement paid sources
      ).geometry.parents,
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 0) ∧
        (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 1) := by
  intro targets
  induction targets with
  | nil =>
      intro current reading originalOwner original sourceOwner agreement paid sources parent member
      have empty := assemble_parents [] current reading originalOwner original sourceOwner agreement paid sources
      have impossible : parent ∈ [] := Eq.mp (congrArg (fun word : List _ => parent ∈ word) empty) member
      exact (List.not_mem_nil impossible).elim
  | cons target targets ih =>
      intro current reading originalOwner original sourceOwner agreement paid sources parent member
      have words := assemble_parents (target :: targets) current reading originalOwner original sourceOwner
        agreement paid sources
      let head := Spine.Sources.assemble (fun {_start _finish} segment => widthRequest paid.head.anchor segment)
        original.headGeometry.route.path original.headGeometry.route.within sourceOwner paid.head.paid.spine sources.1
      have tailWords := assemble_parents targets target original.nextReading original.headCovered.finishOwner
        original.tail paid.head.finishOwner paid.head.nextAgreement paid.tail sources.2
      have joined : parent ∈ head.geometry.parents ++
          (parentWords targets target original.nextReading original.headCovered.finishOwner original.tail
            paid.head.finishOwner paid.head.nextAgreement paid.tail sources.2).flatten :=
        Eq.mp (congrArg (fun word : List _ => parent ∈ word) words) member
      rcases Data.List.Membership.mem_append.mp joined with first | following
      · exact Spine.Sources.assemble_endpoints_inside _
          (fun {_start _finish} segment => widthRequest paid.head.anchor segment)
          original.headGeometry.route.path original.headGeometry.route.within sourceOwner paid.head.paid.spine
          sources.1 original.headGeometry.route_inAmbient parent first
      · exact ih target original.nextReading original.headCovered.finishOwner original.tail paid.head.finishOwner
          paid.head.nextAgreement paid.tail sources.2 parent
          (Eq.mp (congrArg (fun word : List _ => parent ∈ word) tailWords.symm) following)

end Steps.Acquisition.Observation.Blocks.Sources

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
