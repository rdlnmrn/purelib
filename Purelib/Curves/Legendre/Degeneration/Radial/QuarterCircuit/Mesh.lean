module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.Steps.Acquisition.Quarter.Circuit.Sources.Assembly
public import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid.Refinement.CoveredRoutes
import Purelib.Curves.Legendre.Degeneration.Radial.QuarterSources.Support
import Purelib.Curves.Legendre.Periods.Fibre
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence

open Purelib.Roots.Coherent

/-! # The actual four-quarter source supplies a retained regular-cell mesh word

One given execution, its four actual source families, their literal closed
assembly and genuine signed root chain remain data. Original covered
neighborhoods select the related mesh once; the existing finite cell fold
computes its real closed base walk and exact source winding. Intrinsic
radial bounds and the original whole source factories derive ambient
support. No canonical a/b word or mesh root-sheet return is assumed.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources

open Purelib
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes
open Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid (CoveredRoute)
open Purelib.Curves.Hyperelliptic.Topology
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain)
open Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence (ownerRootName)

variable {site : Fin 2} {parameter : Canonical}
variable {circuit : Transport.Circuit site parameter} {firstInput : Input circuit.first}
variable {sourceOwner : OwnerAt site parameter .first (of_decide_eq_true rfl) firstInput.sourceEndpoint}
variable {agreement : InitialAgreement firstInput.sourceEndpoint firstInput.sourceReading sourceOwner}
variable {initial : Input.Realization firstInput sourceOwner agreement}
variable {secondInput : Input circuit.second} {thirdInput : Input circuit.third} {fourthInput : Input circuit.fourth}
variable (execution : Cache initial secondInput thirdInput fourthInput)
variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}
variable (sources : Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) execution)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {base : FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable (original : LiftedPuncturedGrid base)

open Input in
/-- Every literal parent of the actual four-quarter assembly lies in its original grid ambient.

Each actual quarter supplies the proof from its retained paid paths. The
original ordered parent-list factories and exact seam casts preserve every
occurrence, including empty and repeated Blocks.
-/
theorem assemble_endpoints_inside : ∀ parent ∈ (assemble sources).geometry.parents,
    (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 0) ∧
      (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 1) := by
  have parents := assemble_parents sources
  change (assemble sources).geometry.parents =
    (Realization.Sources.parentWords execution.first sources.first).flatten ++
      ((Realization.Sources.parentWords execution.second.paid sources.second).flatten ++
        ((Realization.Sources.parentWords execution.third.paid sources.third).flatten ++
          ((Realization.Sources.parentWords execution.fourth.paid sources.fourth).flatten ++ []))) at parents
  rewrite [← Realization.Sources.assemble_parents execution.first sources.first,
    ← Realization.Sources.assemble_parents execution.second.paid sources.second,
    ← Realization.Sources.assemble_parents execution.third.paid sources.third,
    ← Realization.Sources.assemble_parents execution.fourth.paid sources.fourth] at parents
  intro parent member
  have actual := Eq.mp (congrArg (fun parents => parent ∈ parents) parents) member
  rcases Data.List.Membership.mem_append.mp actual with first | afterFirst
  · exact Realization.Sources.assemble_endpoints_inside execution.first sources.first parent first
  · rcases Data.List.Membership.mem_append.mp afterFirst with second | afterSecond
    · exact Realization.Sources.assemble_endpoints_inside execution.second.paid sources.second parent second
    · rcases Data.List.Membership.mem_append.mp afterSecond with third | afterThird
      · exact Realization.Sources.assemble_endpoints_inside execution.third.paid sources.third parent third
      · rcases Data.List.Membership.mem_append.mp afterThird with fourth | empty
        · exact Realization.Sources.assemble_endpoints_inside execution.fourth.paid sources.fourth parent fourth
        · exact (List.not_mem_nil empty).elim

/-- The same complete original closed source assembly and its whole original factory. -/
@[expose] def MeshAssembly :=
  {assembled : Spine.Sources.Assembled (frame := frame) (basis := basis) (count := modelCount)
      (floor := floor) (sheet := sheet) (targets := sourceTargets)
      (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter)
      (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter) //
    assembled = assemble sources}

/-- Whole assembly identity transports the actual source endpoint coverage, without rebuilding either source. -/
theorem MeshAssembly.parents_inside (assembled : MeshAssembly execution sources) :
    ∀ parent ∈ assembled.val.geometry.parents,
      (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 0) ∧
        (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 1) := by
  intro parent member
  have parents := congrArg (fun value : Spine.Sources.Assembled (frame := frame) (basis := basis)
    (count := modelCount) (floor := floor) (sheet := sheet) (targets := sourceTargets)
    (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter)
    (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter) =>
      value.geometry.parents) assembled.property
  exact assemble_endpoints_inside execution sources parent
    (Eq.mp (congrArg (fun parents => parent ∈ parents) parents) member)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The given execution and source caches, original signed roots and actual newly constructed same-grid base word.

The root chain retains its original incoming and return comparisons,
including empty stationary blocks. It is not replaced by the geometric
base-word closure. All new grid/cell work is the original CoveredRoute
producer on those exact covered parents.
-/
structure MeshWord where
  /-- The retained four-quarter execution cache with its whole identity receipt. -/
  storedExecution : {stored : Cache initial secondInput thirdInput fourthInput // stored = execution}
  /-- The retained four-quarter source-family cache with its whole identity receipt. -/
  storedSources : {stored : Sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution // stored = sources}
  /-- The retained closed four-quarter source assembly and its whole factory receipt. -/
  assembled : MeshAssembly execution sources
  /-- The retained signed root chain transported to the assembled parent list. -/
  roots : {value : RootChain assembled.val.geometry.parents
      (ownerRootName sourceOwner.parameterNonzero sourceOwner)
      (ownerRootName sourceOwner.parameterNonzero sourceOwner) //
    value = PreparedBankRootChains.RootChain.castChildren
      (congrArg (fun value : Spine.Sources.Assembled (frame := frame) (basis := basis) (count := modelCount)
        (floor := floor) (sheet := sheet) (targets := sourceTargets)
        (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter)
        (coordinate site parameter 2 .first (of_decide_eq_true rfl) firstInput.sourceEndpoint.parameter) =>
          value.geometry.parents) assembled.property).symm (rootChain sources)}
  /-- The retained covered route on the original lifted punctured grid for the assembled parents. -/
  route : {word : CoveredRoute original assembled.val.covered assembled.val.geometry.chain
      assembled.parents_inside //
    word = LiftedPuncturedGrid.coveredRoute original assembled.val.covered assembled.val.geometry.chain
      assembled.parents_inside}

end

/-- Consume the actual given quarter/source caches, then build one related grid and one genuine closed anchor word.

The assembly and signed roots are each read once. Existing original
factories retain all native quarter realizations and full-cubic handoffs.
No quarter, source bank, original query, old primitive or old observation
executes again. Missing new grid frames remain real original extension work.
-/
def meshWord : MeshWord execution sources original :=
  let assembled := assemble sources
  let certified : MeshAssembly execution sources := ⟨assembled, rfl⟩
  let roots := rootChain sources
  let routed := LiftedPuncturedGrid.coveredRoute original assembled.covered assembled.geometry.chain
    certified.parents_inside
  ⟨⟨execution, rfl⟩, ⟨sources, rfl⟩, certified, ⟨roots, rfl⟩, ⟨routed, rfl⟩⟩

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
