module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.Mesh
import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.FineOriginPhysical
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops

/-! # Actual physical crops at every retained fine-circuit grid crossing

The given MeshWord retains its original execution, source families, signed
root chain and clearance-refined mesh. The existing global and fine-origin
locators select each original physical parent once. Original request and
comparison constructors then retain every source-to-face crop in literal
parent/interval order. No physical circuit, grid, source or root query is
replayed to obtain the incidence certificate.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {site : Fin 2} {parameter : Canonical} {circuit : Transport.Circuit site parameter}
variable {firstFine : Input.Fine circuit.first}
variable {sourceOwner : OwnerAt site parameter .first (of_decide_eq_true rfl)
  firstFine.numerical.initial.lowerEndpoint}
variable {agreement : InitialAgreement firstFine.numerical.initial.lowerEndpoint firstFine.numerical.initial.source
  sourceOwner}
variable {initial : Input.Realization (.inr firstFine) sourceOwner agreement}
variable {secondFine : Input.Fine circuit.second} {thirdFine : Input.Fine circuit.third}
variable {fourthFine : Input.Fine circuit.fourth}
variable {execution : Cache initial (.inr secondFine) (.inr thirdFine) (.inr fourthFine)}
variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}
variable (sources : Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) execution)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {base : FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable {original : LiftedPuncturedGrid base}

/-- Read each actual original physical occurrence once through its original global and fine-origin locators.

Whole assembly identity transports the existing dependent product. Each
entry retains the original selected Segment, sources, child index and root
thread; no coordinate or sheet equality supplies an Owner attachment.
-/
def physicalOccurrences (assembled : MeshAssembly execution sources) :
    DependentProduct assembled.val.geometry.parents (fun index =>
      Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets) (assembled.val.geometry.parents[index.val]'index.isLt)) := by
  rcases assembled with ⟨assembled, factory⟩
  cases factory
  exact DependentProduct.ofFn (assemble sources).geometry.parents (fun index =>
    let position := locate sources index
    let origin := keepOriginAt sources index position
    origin.physicalOccurrence.castParent origin.parent_eq)

namespace MeshWord

variable (mesh : MeshWord execution sources original) (target : Rational) (positive : 0 < target)

/-- The SAME mesh word, original physical origins and all actual regular-face crop caches.

The request and lazy-domain banks are genuinely new finite preparations on
the retained parents and retained fine frame. Every new bank and comparison
keeps its whole original factory. Empty source lists use the original empty
dependent products; stationary and repeated occurrences keep separate slots.
-/
@[expose] def Cropped : Type _ :=
  {value : MeshWord execution sources original // value = mesh} ×
  let assembled := mesh.assembled
  let routed := mesh.route
  (occurrences : {value : DependentProduct assembled.val.geometry.parents (fun index =>
      Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets)
        (assembled.val.geometry.parents[index.val]'index.isLt)) //
    value = physicalOccurrences sources assembled}) ×
  Spine.Sources.RegularCrops.OnRoute (parameter := parameter) (frame := frame) (basis := basis)
    (count := modelCount) (floor := floor) (sheet := sheet) (targets := sourceTargets)
    (originalRoute := original) (covered := assembled.val.covered) (routeChain := assembled.val.geometry.chain)
    (inside := assembled.parents_inside) (route := routed.val) (occurrences := occurrences.val)
    (routeTarget := target) (positive := positive)

/-- Attach the actual retained physical thread to every literal regular-grid fragment of this SAME fine circuit.

Only the original readonly origin locators, genuine primitive requests and
first analytic face/crop caches are new operations. The existing mesh word,
source preparations, source Owners and signed closing chain remain given.
Local source-to-face sheet incidence follows internally for every entry.
-/
def cropped : Cropped sources mesh target positive := by
  let stored : {value : MeshWord execution sources original // value = mesh} := ⟨mesh, rfl⟩
  let assembled := mesh.assembled
  let routed := mesh.route
  let occurrences : {value : DependentProduct assembled.val.geometry.parents (fun index =>
      Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets)
        (assembled.val.geometry.parents[index.val]'index.isLt)) //
    value = physicalOccurrences sources assembled} := ⟨physicalOccurrences sources assembled, rfl⟩
  let attached := Spine.Sources.RegularCrops.onRoute (parameter := parameter) (frame := frame) (basis := basis)
    (count := modelCount) (floor := floor) (sheet := sheet) (targets := sourceTargets)
    (originalRoute := original) (covered := assembled.val.covered) (routeChain := assembled.val.geometry.chain)
    (inside := assembled.parents_inside) (route := routed.val) (occurrences := occurrences.val)
    (routeTarget := target) (positive := positive)
  exact ⟨stored, occurrences, attached⟩

/-- The retained circuit's physical crops with a separately controlled coefficient floor.

The original mesh and physical occurrence list are retained. The controlled
requests are selected before the face comparison and crop banks are built.
-/
@[expose] def ControlledCropped (coefficientTarget : Rational) (coefficientPositive : 0 < coefficientTarget)
    (minimum : Nat) : Type _ :=
  {value : MeshWord execution sources original // value = mesh} ×
  let assembled := mesh.assembled
  let routed := mesh.route
  (occurrences : {value : DependentProduct assembled.val.geometry.parents (fun index =>
      Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets)
        (assembled.val.geometry.parents[index.val]'index.isLt)) //
    value = physicalOccurrences sources assembled}) ×
  Spine.Sources.RegularCrops.ControlledOnRoute (parameter := parameter) (frame := frame) (basis := basis)
    (count := modelCount) (floor := floor) (sheet := sheet) (targets := sourceTargets)
    (originalRoute := original) (covered := assembled.val.covered) (routeChain := assembled.val.geometry.chain)
    (inside := assembled.parents_inside) (route := routed.val) (occurrences := occurrences.val)
    (routeTarget := target) (positive := positive) coefficientTarget coefficientPositive minimum

/-- Select controlled requests and attach their physical crops to the given circuit mesh. -/
def controlledCropped (coefficientTarget : Rational) (coefficientPositive : 0 < coefficientTarget)
    (minimum : Nat) : ControlledCropped sources mesh target positive coefficientTarget coefficientPositive minimum := by
  let stored : {value : MeshWord execution sources original // value = mesh} := ⟨mesh, rfl⟩
  let assembled := mesh.assembled
  let routed := mesh.route
  let occurrences : {value : DependentProduct assembled.val.geometry.parents (fun index =>
      Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets)
        (assembled.val.geometry.parents[index.val]'index.isLt)) //
    value = physicalOccurrences sources assembled} := ⟨physicalOccurrences sources assembled, rfl⟩
  let attached := Spine.Sources.RegularCrops.controlledOnRoute
    (parameter := parameter) (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
    (sheet := sheet) (targets := sourceTargets) (originalRoute := original) (covered := assembled.val.covered)
    (routeChain := assembled.val.geometry.chain) (inside := assembled.parents_inside) (route := routed.val)
    (occurrences := occurrences.val) (routeTarget := target) (positive := positive)
    coefficientTarget coefficientPositive minimum
  exact ⟨stored, occurrences, attached⟩

namespace Cropped

/-- Restrict the circuit's original source bank on its actual ordered crop intervals.

The supplied mesh retains the complete assembled source product and the
same split used for its physical crops. This construction selects no new
root, source preparation or primitive observation.
-/
def sourceModels (row : Jets.Source.Row) :
    Spine.Sources.CropModels (splits := mesh.route.val.splits.value)
      mesh.assembled.val.covered mesh.assembled.val.prepared row :=
  Spine.Sources.CropModels.build mesh.assembled.val.covered mesh.assembled.val.prepared row

end Cropped

end MeshWord

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
