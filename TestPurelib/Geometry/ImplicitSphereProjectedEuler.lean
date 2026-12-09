module

public import Purelib.Examples.Geometry.Sphere.ShellMesh
public import Purelib.Geometry.Space.Sphere
public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialClosed
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvature
import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarter
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarterGap
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftComparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialSeam
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.SourceSeam
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.TargetVertex
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
import Purelib.System.IO

/-! # The actual Euler comparison across a cut of the original sphere mesh -/

namespace TestPurelib.Geometry.ImplicitSphereProjectedEuler

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Data.Vector (DependentVector)
open Purelib.Examples.Geometry.Sphere.ShellMesh (activeRefinedInput input)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
open TransferSurvey
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (RadialCell RadialCorner)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.System.IO (println)

/-- Compare the original sphere triangles with the same sphere mesh cut through its interior. -/
public def check (prepared : SectionInput.Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) : IO Unit := do
  let start := AffineCut.Stage.start mesh.manifold.incidence (AffineFaceCut.oldPosition prepared proposal)
  let plane : Plane3 Rational := ⟨⟨1, 0, 0⟩, 0⟩
  let step := start.cut plane
  let .accepted ready := step.inspection.outcome
    | throw (IO.userError "The original cut through the sphere failed.")
  let stage := step.accept ready
  unless start.faceCount = 144 ∧ stage.faceCount = 200 do
    throw (IO.userError "The original sphere cut changed its source or target face counts.")
  let shared := input.partition.common input.partition
  let survey := CommonCut.inspect shared prepared.proper stage
  let .complete located := CommonCut.select survey
    | throw (IO.userError "A cut child did not remain in its original sphere tetrahedron.")
  let normals := DependentVector.ofFn (fun child : Fin stage.faceCount =>
    let located := (survey.get child).locations (located child)
    let leaf := (shared.lastParents located.1.val).val
    (prepared.sections.affineExtensionPlane leaf located.2.2.val.index).normal)
  let direction := fun child axis => spatialCoordinate (normals.get child) axis
  let transferred := CommonCut.inspectTransfers prepared survey located direction
  let .glued accepted joined := transferred.checkIncidence
    | throw (IO.userError "The original sphere cut did not preserve a projection or shared edge.")
  let targets := transferred.inspectTargets accepted
  let .located ready := targets.verify
    | throw (IO.userError "An original sphere cut child escaped its target triangle.")
  let .compared saved := targets.compare ready mesh joined
    | throw (IO.userError "The original cut sphere did not give a checked projected comparison.")
  unless stage.owner.eulerCharacteristic = 2 ∧ mesh.euler = 2 do
    throw (IO.userError "The checked projected sphere comparison changed the original Euler count.")
  for vertex in List.ofFn (fun vertex : Fin proposal.vertexCount => vertex) do
    let shown := saved.covers.sourceOfVertex mesh saved.covered vertex
    let projected := TargetFace.targetCorner (transferred.transferAt shown.val.face (accepted shown.val.face))
      shown.val.position
    unless projected = prepared.meshVertexPosition proposal vertex do
      throw (IO.userError "The original sphere target vertex lost its exact source corner.")
  println "The 200 cut sphere triangles cover all 144 original triangles and preserve Euler characteristic 2."

/-- Check cone selection and original target placement across the independently prepared sphere. -/
public def checkIndependent (first : SectionInput.Prepared input equation) {proposal : MeshProposal first.flat.source}
    (mesh : SectionMesh proposal) (last : SectionInput.Prepared activeRefinedInput equation)
    {targetProposal : MeshProposal last.flat.source} (targetMesh : SectionMesh targetProposal)
    {quarter : QuarterPeriod.Quadrature}
    (firstReading : CurvatureReading first 0 0 quarter) (lastReading : CurvatureReading last 0 0 quarter) :
    IO {value : Int // value = mesh.euler ∧ value = targetMesh.euler} := do
  let center : Vector3 Rational := ⟨0, 0, 0⟩
  let .ok ⟨_, ⟨initial, left, .exhausted _ survey⟩, _⟩ := CommonCut.compareCentered mesh targetMesh 0
    | throw (IO.userError "The centered sphere comparison must retain its original zero-cut attempt.")
  unless initial.stage.faceCount = 144 ∧ left = 0 ∧ initial.processed.isEmpty do
    throw (IO.userError "The stopped centered sphere request changed the original source stage.")
  let .ok ⟨_, ⟨cutStage, unused, .exhausted pending _⟩, _⟩ := CommonCut.compareCentered mesh targetMesh 2
    | throw (IO.userError "The centered sphere comparison did not retain its two-cut attempt.")
  unless cutStage.stage.faceCount = 152 ∧ cutStage.stage.owner.eulerCharacteristic = 2 ∧
      cutStage.processed.length = 2 ∧ unused = 0 ∧ pending.parent.val = 3 do
    throw (IO.userError "The centered sphere batch changed its actual subdivision or next cut.")
  let mut placed := 0
  let mut crossing := 0
  for child in List.ofFn (fun child : Fin initial.stage.faceCount => child) do
    let face := initial.stage.parent child
    match survey.get child with
    | .placed saved =>
      let image := saved.projected.targetImage last.proper
      let ⟨target, checked⟩ := inspectTargetImage image
      let .valid _ := checked.admission
        | throw (IO.userError s!"The centered image of source face {face.val} left the target face.")
      unless target.index = saved.target.val.1 do
        throw (IO.userError s!"Cone and checked image placement differ for source face {face.val}.")
      if face.val = 0 then
        let weights : Fin 3 → Rational := fun _ => 1 / 3
        have nonnegative : ∀ slot, 0 ≤ weights slot := by decide +kernel
        have total : sumFin weights = 1 := by decide +kernel
        let received := saved.projected.coordinates last.proper weights nonnegative total
        let returned := saved.projected.inverseCoordinates last.proper received
        unless ∀ slot, returned.val slot = weights slot do
          throw (IO.userError "The centered centroid did not recover its original one-third weights.")
        unless (TargetCones.cell last target.index).val = 6 do
          throw (IO.userError "The first sphere face changed its original target cell.")
      placed := placed + 1
    | .crossing _ => crossing := crossing + 1
    | .uncovered _ =>
      throw (IO.userError s!"The source barycenter of face {face.val} escaped every target sphere cone.")
    | .centerSign .. => throw (IO.userError s!"The target cell refused the center for source face {face.val}.")
    | .ray .. => throw (IO.userError s!"The target cell refused a projected corner of source face {face.val}.")
  unless placed = 102 ∧ crossing = 42 do
    throw (IO.userError "The original sphere must exercise both whole centered images and exact cut requests.")
  let some pair := (List.ofFn (fun pair : Fin mesh.owner.internalEdges.length => pair)).head?
    | throw (IO.userError "The original sphere has no first paired source edge.")
  let index : Purelib.Geometry.Space.Box.Partition.Tetrahedra.Index activeRefinedInput.partition ←
    if bounded : 6 < activeRefinedInput.partition.leaves.length * 6 then
      pure ⟨6, bounded⟩
    else throw (IO.userError "The original seam target cell index escaped the target partition.")
  let before := CommonCut.sourceSeamPoint mesh pair false false
  let after := CommonCut.sourceSeamPoint mesh pair true false
  let .inl cell := RadialCell.inspect last.sections center (divNat index) (modNat index)
    | throw (IO.userError "The common center failed in the original target cell of the sphere seam.")
  let .projected projected := RadialCorner.inspect cell last.proper before
    | throw (IO.userError "The first occurrence of the original sphere seam failed its centered ray.")
  let .projected opposite := RadialCorner.inspect cell last.proper after
    | throw (IO.userError "The opposite occurrence of the original sphere seam failed its centered ray.")
  let shared := RadialCorner.agrees_sameCell projected opposite (CommonCut.sourceSeamPoint_eq mesh pair false)
  let point (axis : Fin 3) : { coordinate : Rational // coordinate = opposite.point axis } :=
    ⟨projected.point axis, shared axis⟩
  unless projected.step.val = 966 / 947 ∧
      (point 0).val = -(1035 / 1894) ∧ (point 1).val = -(1035 / 1894) ∧ (point 2).val = -(483 / 947) do
    throw (IO.userError "The original centered sphere seam zero changed.")
  let .valid centerRows := SectionVolume.RadialCenter.inspect last.sections center
    | throw (IO.userError "The independent sphere refused the origin.")
  let nextIndex : Purelib.Geometry.Space.Box.Partition.Tetrahedra.Index activeRefinedInput.partition ←
    if bounded : 7 < activeRefinedInput.partition.leaves.length * 6 then
      pure ⟨7, bounded⟩
    else throw (IO.userError "The second original seam cell escaped the target partition.")
  let .inl other := RadialCell.inspect last.sections center (divNat nextIndex) (modNat nextIndex)
    | throw (IO.userError "The center failed in the other original target tetrahedron.")
  let .projected firstEnd := RadialCorner.inspect cell last.proper (CommonCut.sourceSeamPoint mesh pair false true)
    | throw (IO.userError "The shared source vertex left the first target tetrahedron.")
  let .projected nextEnd := RadialCorner.inspect other last.proper (CommonCut.sourceSeamPoint mesh pair true true)
    | throw (IO.userError "The shared source vertex left the second target tetrahedron.")
  let shared := RadialCorner.agrees last.proper last.checkedFaces
    (SectionVolume.RadialCenter.admitted centerRows) firstEnd nextEnd (CommonCut.sourceSeamPoint_eq mesh pair true)
  let point (axis : Fin 3) : { coordinate : Rational // coordinate = nextEnd.point axis } :=
    ⟨firstEnd.point axis, shared axis⟩
  unless firstEnd.step.val = 483 / 464 ∧ nextEnd.step.val = 483 / 464 ∧
      (∀ axis, (point axis).val = nextEnd.point axis) do
    throw (IO.userError "The exact centered sphere seam between two original tetrahedra changed.")
  println s!"Centered target cones placed {placed} original sphere faces and identified {crossing} needing cuts."
  let common := CommonCut.Overlay.compare mesh targetMesh
  let .sewn _ _ images admitted candidate report := common
    | throw (IO.userError "The original independent spheres did not produce a common overlay candidate.")
  unless first.flat.faceCount = 144 ∧ last.flat.faceCount = 200 ∧
      200 ≤ images.faces.length ∧ candidate.owner.boundary.length = 0 do
    throw (IO.userError "The common overlay lost its original mesh counts or closed incidence.")
  let some count := common.count
    | throw (IO.userError "The common overlay did not certify both original sphere meshes.")
  unless count.val = 2 do
    throw (IO.userError "The common overlay changed the certified Euler count.")
  println s!"One closed overlay certifies Euler characteristic {count.val} for both independent sphere meshes."
  let ⟨.closed _ _ incidence, ⟨firstReport, lastReport⟩⟩ := report
    | throw (IO.userError "The retained sphere overlay has no closed incidence.")
  let .checked before beforeReady (.compared firstCover) := firstReport
    | throw (IO.userError "The original first sphere placements did not certify coverage.")
  let .checked after afterReady (.compared lastCover) := lastReport
    | throw (IO.userError "The original second sphere placements did not certify coverage.")
  let request := Request.ofPositive 1 (by decide +kernel)
  let firstObserved := first.readCurvatureParallel firstReading.mesh 0 1 quarter
  let lastObserved := last.readCurvatureParallel lastReading.mesh 0 1 quarter
  let firstBank := TargetBank.inspectRadialMasses firstCover.covers firstCover.covered firstObserved
  let .valid firstPaid := firstBank.verify
    | throw (IO.userError "The first sphere radial mass bank did not conserve all native cells.")
  let lastBank := TargetBank.inspectRadialMasses lastCover.covers lastCover.covered lastObserved
  let .valid lastPaid := lastBank.verify
    | throw (IO.userError "The second sphere radial mass bank did not conserve all native cells.")
  let curvature := Overlay.checkCurvatureWithBanks (images := images) (admitted := admitted)
    (candidate := candidate) (incidence := incidence) firstBank firstPaid lastBank lastPaid request
  let some paid := Overlay.CurvaturePayment.paidBound (images := images) (admitted := admitted)
      (candidate := candidate) (incidence := incidence) curvature
    | throw (IO.userError "The original sphere meshes did not pay the observed whole-curvature comparison.")
  unless paid.val.val < 1 do
    throw (IO.userError "The common sphere's original signed contributions exceeded the one-turn allowance.")
  println "The original sphere meshes pay the whole-curvature request through their common triangle charges."
  let geometric := Overlay.checkCurvatureWithBanks (images := images) (admitted := admitted)
    (candidate := candidate) (incidence := incidence) firstBank firstPaid lastBank lastPaid request .geometric
  let some paidGeometric := Overlay.CurvaturePayment.paidBound (images := images) (admitted := admitted)
      (candidate := candidate) (incidence := incidence) geometric
    | throw (IO.userError "The common sphere did not pay the original unit squared-error request geometrically.")
  unless paidGeometric.val.val < 1 do
    throw (IO.userError "The geometric error bound exceeded one full turn on the original sphere meshes.")
  println "The original sphere meshes also pay the unit squared-error request through the native geometric bounds."
  let stage := Stage.start incidence candidate.index.keys.get
  if positive : 0 < stage.faceCount then
    let child : Fin stage.faceCount := ⟨0, positive⟩
    let face := Fin.cast (Stage.start_faceCount incidence candidate.index.keys.get) child
    let paired := (images.readings.get face).placements (admitted face)
    let exactPair := Overlay.pairs_eq_placements images.readings admitted face
    let left := (candidate.firstImages_get incidence child).trans (congrArg Prod.fst exactPair)
    let right := (candidate.lastImages_get incidence child).trans (congrArg Prod.snd exactPair)
    let tag : FaceLift.ConvexWeights := ⟨fun _ => 1 / 3, by decide +kernel, by decide +kernel⟩
    let firstValue := paired.1.val.quarterAt_bank before beforeReady child left firstReading tag
    let lastValue := paired.2.val.quarterAt_bank after afterReady child right lastReading tag
    unless 0 < firstValue ∧ 0 < lastValue do
      throw (IO.userError "The common interior tag did not retain the original positive sphere curvature.")
    let firstRows : TargetFaceRows first (before.get child).1.index paired.1.val.2.targetImage.corner := fun slot =>
      (congrArg (fun image => image.corner slot) left) ▸ before.cornerRow beforeReady ⟨child, slot⟩
    let lastRows : TargetFaceRows last (after.get child).1.index paired.2.val.2.targetImage.corner := fun slot =>
      (congrArg (fun image => image.corner slot) right) ▸ after.cornerRow afterReady ⟨child, slot⟩
    let jetPair := paired.1.val.affinePairAt paired.2.val firstRows lastRows firstReading lastReading tag
    let displacement := jetPair.displacement 0
    let gradient := jetPair.polynomialChange (equation.coordinateDerivative 0)
    let hessian := jetPair.polynomialChange ((equation.coordinateDerivative 0).coordinateDerivative 0)
    unless displacement.lower < 0 ∧ 0 < displacement.upper ∧ gradient.lower < 0 ∧ 0 < gradient.upper ∧
        hessian.lower = 0 ∧ hessian.upper = 0 do
      throw (IO.userError "The signed original sphere jet comparison changed or lost its exact Hessian equality.")
    println "The shared overlay tag encloses both original sample and gradient differences with exact Hessian equality."
    let firstFace := (firstReading.faces.get (before.get child).1.index).2
    let lastFace := (lastReading.faces.get (after.get child).1.index).2
    if firstPositive : 0 < firstFace.cells.length then
      if lastPositive : 0 < lastFace.cells.length then
        let firstSlot : Fin firstFace.cells.length := ⟨0, firstPositive⟩
        let lastSlot : Fin lastFace.cells.length := ⟨0, lastPositive⟩
        let clipped := Overlay.pairedCellClip paired.1.val paired.2.val firstRows lastRows firstFace lastFace
          firstSlot firstSlot lastSlot lastSlot
        let some leaf := (List.ofFn id : List (Fin clipped.work.leaves.length)).find?
            (fun leaf => decide (0 < ratAbs (Overlay.clipDoubleArea clipped leaf)))
          | throw (IO.userError "The paired radial cells lost their original positive-area overlap.")
        let firstExpressions := RationalMap.Expressions.ofMap (paired.1.val.2.coordinateMap firstRows)
        let lastExpressions := RationalMap.Expressions.ofMap (paired.2.val.2.coordinateMap lastRows)
        let area := ratAbs (Overlay.clipDoubleArea clipped leaf)
        let firstNative := paired.1.val.nativeLeafQuarter (clip := clipped) firstRows firstReading leaf tag
        let lastNative := paired.2.val.nativeLeafQuarter (clip := clipped) lastRows lastReading leaf tag
        let firstDensity := paired.1.val.clipQuarterDensity firstRows firstExpressions firstReading leaf tag
        let lastDensity := paired.2.val.clipQuarterDensity lastRows lastExpressions lastReading leaf tag
        let commonTag := Overlay.clipTag clipped leaf tag
        let fee := area * ((paired.2.val.clipJacobianRange lastRows leaf).width *
              ratAbs (paired.2.val.quarterAt lastRows lastReading commonTag) +
            (paired.1.val.clipJacobianRange firstRows leaf).width *
              ratAbs (paired.1.val.quarterAt firstRows firstReading commonTag))
        have _paid := Overlay.pairedNativeLeafQuarter_sub_clipQuarter_le paired.1.val paired.2.val firstRows lastRows
          firstExpressions lastExpressions firstReading lastReading leaf tag
        unless 0 < firstNative ∧ 0 < lastNative ∧
            ratAbs ((lastNative - firstNative) - area * (lastDensity - firstDensity)) ≤ fee do
          throw (IO.userError "The original signed quarter comparison exceeded the paired Jacobian allowance.")
        let total := Overlay.pairedNativeLeafQuarterGap paired.1.val paired.2.val firstRows lastRows
          firstExpressions lastExpressions firstReading lastReading leaf tag
        unless ratAbs (lastNative - firstNative) ≤ total.val do
          throw (IO.userError "The original signed quarters exceeded their combined frame and curvature bound.")
        println "The original signed sphere quarters satisfy the combined common-leaf curvature bound."
        println "The original sphere quarter densities pay their paired area error on the common clip leaf."
      else
        throw (IO.userError "The second original sphere face lost its radial cells.")
    else
      throw (IO.userError "The first original sphere face lost its radial cells.")
  else
    throw (IO.userError "The common sphere overlay lost its first triangle.")
  pure count

end TestPurelib.Geometry.ImplicitSphereProjectedEuler
