module

import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.InputsMesh
import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Physical
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.System.IO
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Geometry.Path.Gaussian.Lifted.Basic

import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Fixture
import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.LineFrames
import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Inspection

/-! # Value-zero physical payment on a retained source path

The fixed regular parameter constructs its own circuit, branch grid and crop
bank. The supplied source path remains the owner of its independent target
schedule; the comparison reads the genuine cached closing gaps and the
original programme model on that same request owner.
-/

namespace Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Geometry.Path.Gaussian.Lifted.Basic
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
open Steps.Acquisition.Quarter.Circuit
open Steps.Acquisition.Quarter
open Radial.Clearance.Envelope
open Purelib.Riemann.Meshes

/-- Positivity of the unit target request. -/
private theorem one_positive : (0 : Rational) < 1 := by decide

/-- Positivity of the fixed radial circuit scale. -/
private theorem two_positive : (0 : Rational) < 2 := by decide

open Purelib.RootIsolation in
/-- Construct the lifted mesh from one retained bank of original line frames.

The displayed counts force the actual retained base, frame, edge and triangle
lists in order, before the same objects are passed to the payment construction. -/
private def lineLift (site : Fin 2)
    (base : FramedPuncturedGrid (Fibre.frameCurve (frame site)) (selectedBranches site) (higher site)) :
    IO (LiftedPuncturedGrid base) := do
  progress s!"base lines: {base.bank.grid.vertical.length} vertical, {base.bank.grid.horizontal.length} horizontal"
  let vertices := SquareRoot.Grid.LiftedVertices.VertexBank.build base.bank.grid
  progress s!"retained vertex coordinates: {vertices.coordinates.length}"
  let frames ← lineFrames base.bank.grid
  progress s!"retained line frames: {frames.entries.length}"
  let edges ← lineEdges frames
  progress s!"retained root edges: {edges.entries.length}"
  let mesh := GridLiftedMesh.LiftedMesh.build vertices edges base.faces
  progress s!"retained lifted triangles: {mesh.triangles.length}"
  return ⟨vertices, frames, edges, mesh⟩

open Steps.Acquisition.Quarter.Circuit.Execution in
/-- Compare the physical increment sum with the original programme on a given source path.

The circuit, grid, requests, crop bank, selected stage and certified gap
are built once. The supplied path owns the source target schedule; no
caller-supplied payment or sample comparison is used.
-/
public def consume (site : Fin 2) {start finish : LiftedPoint 2}
    (sourcePath : LiftedPath 2 start finish) (requested : Rational) (positive : 0 < requested) : IO Unit := do
  progress "preparing physical payment grid"
  let originalFrame := frame site
  let curve := Fibre.frameCurve originalFrame
  let branches := selectedBranches site
  let base := FramedPuncturedGrid.ofData curve branches (higher site)
  let grid ← lineLift site base
  progress "selecting frame and branch data"
  let basis : Differential 1 := ⟨⟨0, by decide⟩⟩
  let targets := CellEndpoints.Targets.build sourcePath 0
  let circuit := Radial.Transport.Circuit.build site (parameter site) (regular site) (radius site)
  let request : Data.Rat.AccuracyRequest := ⟨1, one_positive⟩
  progress "acquiring geometric circuit inputs"
  let kept := GeometryInputs.ofCircuitBuild circuit (regular site) (radius site) rfl (data site) 0 request
  progress "preparing circuit execution"
  let sourceFactories := Radial.Transport.Circuit.build_source_eq site (parameter site) (regular site) (radius site)
  let execution := kept.execute sourceFactories
  progress "preparing closed physical gap data"
  let sharePositive :=
    PreparedParents.Trace.Physical.Spine.Sources.RegularCrops.FaceBank.ValueZeroProgrammePreparation.sharePositive
      requested positive
  let sourceRow : Source.Row := .connection 0
  let result := GeometryInputs.Execution.prepareGapData (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) execution grid requested positive
    (requested / 4) sharePositive 0 0 (by rfl) sourceRow
  progress "reading retained gap data"
  let sources := result.sourceData
  let mesh := result.word
  let paid : Cache.Sources.MeshWord.ValueZeroGapData (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := kept.sourceOwner execution.source)
    (agreement := kept.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third)
    (fourthFine := kept.fourth) (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) (execution := execution.paid) (original := grid)
    sources mesh (requested / 4) sharePositive 0 0 := result.croppedGaps.2.val
  let gap := Cache.Sources.MeshWord.ValueZeroGapData.gap (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := kept.sourceOwner execution.source)
    (agreement := kept.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third)
    (fourthFine := kept.fourth) (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) (execution := execution.paid) (original := grid)
    sources mesh (requested / 4) sharePositive 0 0 paid
  let physical := Cache.Sources.MeshWord.ValueZeroGapData.physicalValue (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := kept.sourceOwner execution.source)
    (agreement := kept.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third)
    (fourthFine := kept.fourth) (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) (execution := execution.paid) (original := grid)
    sources mesh (requested / 4) sharePositive 0 0 paid
  let modelPositive :=
    PreparedParents.Trace.Physical.Spine.Sources.RegularCrops.FaceBank.ValueZeroProgrammePreparation.sharePositive
      (requested / 4) sharePositive
  progress "reading the source integral at the selected programme stage"
  let sample := Cache.Sources.MeshWord.ValueZeroPaid.sourceValue (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := kept.sourceOwner execution.source)
    (agreement := kept.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third)
    (fourthFine := kept.fourth) (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) (execution := execution.paid) (original := grid)
    sources mesh ((requested / 4) / 4) modelPositive 0 0 paid.1 sourceRow
  have _certificate : Data.Gaussian.Norm.Basic.normSq (physical - sample) < requested :=
    Cache.Sources.MeshWord.ValueZeroGapData.physical_source_lt (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := kept.sourceOwner execution.source)
    (agreement := kept.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third)
    (fourthFine := kept.fourth) (frame := originalFrame) (basis := basis) (modelCount := 0)
    (floor := 0) (sheet := 0) (sourceTargets := targets) (execution := execution.paid) (original := grid)
      sources mesh requested positive 0 0 paid sourceRow
  if !decide (Data.Gaussian.Norm.Basic.normSq (physical - sample) < requested) then
    throw (IO.userError "the physical sum and original programme failed their certified comparison")
  System.IO.println s!"cached gap real numerator: {gap.re.num}"

/-- A quarter's actual source coordinate paired with the selected sheet label. -/
private def targetPoint (site : Fin 2) (quarter : Geometry.Gaussian.UnitCircle.Quarter.UnitCircuitQuarter) :
    LiftedPoint 2 :=
  ⟨Radial.Transport.Spatial.coordinate site (parameter site) 2 quarter two_positive 0, 0⟩

/-- The displayed target-path edge preserves the selected sheet. -/
private def targetEdge (site : Fin 2)
    (fromQuarter toQuarter : Geometry.Gaussian.UnitCircle.Quarter.UnitCircuitQuarter) :
    LiftedCell (targetPoint site fromQuarter) (targetPoint site toQuarter) :=
  ⟨Data.Fin.Bijection.identity 2, rfl⟩

/-- An independent closed target schedule through the four quarter source coordinates.

These straight displayed edges set the source request's count and schedule;
the physical circuit and its curved geometry remain independently retained.
-/
private def targetPath (site : Fin 2) : LiftedPath 2 (targetPoint site .first) (targetPoint site .first) :=
  .cons (targetEdge site .first .second) (.cons (targetEdge site .second .third)
    (.cons (targetEdge site .third .fourth) (.cons (targetEdge site .fourth .first) (.nil _))))

/-- Execute the retained circuit-gap comparison with its concrete four-edge target schedule. -/
public def run (site : Fin 2) : IO Unit := consume site (targetPath site) 1 one_positive

end Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
