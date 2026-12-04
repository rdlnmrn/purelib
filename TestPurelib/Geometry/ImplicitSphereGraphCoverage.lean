module

public import Purelib.Examples.Geometry.Sphere.ShellMesh
public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Graph
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GraphRefinement
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection.Orientation
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GraphCover
import Purelib.Geometry.Surfaces.Implicit.Margins
import Purelib.Data.Fin
import Purelib.System.IO

/-! # Side-preserving chart coverage on independently prepared unit-sphere face banks -/

namespace TestPurelib.Geometry.ImplicitSphereGraphCoverage

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Examples.Geometry.Sphere.ShellMesh (input activeRefinedInput diagonalRefinedInput)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open SectionInput.Prepared (FaceCorners CornersBank CurvatureReading)
open Graph.Patch.Boundary (Subedge)
open Graph.Patch.Boundary.Subedge (Arrangement)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {sourceInput targetInput : SectionInput box}

/-- Choose the original coordinate intervals using all the actual samples in the selected bank. -/
private def candidate {surface : SectionInput.Prepared sourceInput equation} {size : Nat}
    {faces : Fin size → Fin surface.flat.faceCount}
    (corners : CornersBank surface faces 8) (head : Fin size) (normal : Fin 3) : Box :=
  let points := (List.ofFn fun row => List.ofFn fun slot => ((corners.get row).get slot).point).flatten
  let initial := ((corners.get head).get 0).point
  let lower := fun axis => points.foldl (fun current point => min current (point axis)) (initial axis)
  let upper := fun axis => points.foldl (fun current point => max current (point axis)) (initial axis)
  Box.between
    (fun axis => if axis = normal then
      (if 0 < lower axis then lower axis / 2 else -(17 / 16))
      else lower axis - 1 / 1024)
    (fun axis => if axis = normal then
      (if 0 < lower axis then 17 / 16 else upper axis / 2)
      else upper axis + 1 / 1024)

/-- Check signed readings and the exact original side clocks on two original chart banks. -/
private def covers (first : SectionInput.Prepared sourceInput equation)
    (last : SectionInput.Prepared targetInput equation) {size : Nat}
    (sourceFaces : Fin size → Fin first.flat.faceCount) (targetFaces : Fin size → Fin last.flat.faceCount)
    (head : Fin size) (sourceAxis targetAxis : Fin 3) (reversed : Bool) : Bool :=
  let left := first.prepareCorners sourceFaces 8
  let right := last.prepareCorners targetFaces 8
  let sourceBox := candidate left head sourceAxis
  let targetBox := candidate right head targetAxis
  match Patch.inspect equation sourceBox sourceAxis, Patch.inspect equation targetBox targetAxis with
  | .certified firstChart _, .certified lastChart _ =>
    let originalLeft := left.inspectOrientations firstChart
    let originalRight := right.inspectOrientations firstChart
    match originalLeft.verify, originalRight.verify with
    | .valid leftReady, .valid rightReady =>
      let checked := fun row => (originalLeft.get row).orientedFace (leftReady row)
      let triangles : Fin size → Triangle := fun row => (checked row).orientation.triangle
      let sides : Fin size → Fin 3 := fun row => (checked row).orientation.side 0
      let firstRanges := DerivativeRanges.ofEquation equation sourceBox
      let edgeBank := originalLeft.prepareStrips leftReady (fun row : Fin size => (row, 0)) 8 firstRanges 0 le_rfl
      let edges : ∀ row, Subedge firstChart (triangles row) (sides row) :=
        fun row => (edgeBank.get row).1
      let bounds : ∀ row, (edges row).Bound firstRanges 0 :=
        fun row => (edgeBank.get row).2
      match CornersBank.inspectAlignment left right lastChart bounds with
      | .inspected leftInside rightInside scans (.accepted complete _ _ targetStrips targetPaid) =>
        let complements := scans.inspectSourceComplements complete
        match complements.verify, (Arrangement.inspectSourceResidue complements).verify with
        | .valid reconstructed, .accepted residueComplete _ _ sourceStrips sourcePaid =>
          let firstJet := PolynomialJet.ofRanges firstRanges
          let lastJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation targetBox)
          let variation := lastChart.periodVariation lastJet
          let grid := QuarterPeriod.Quadrature.build 2
          have _originalClock := fun row : Fin size =>
            (checked row).edgeBound_parameter 0 8 firstRanges 0 le_rfl (1 / 3)
          have _leftRead := CornersBank.normalizedSignedReading_eq originalLeft leftReady firstJet grid
          have _rightRead := CornersBank.normalizedSignedReading_eq originalRight rightReady firstJet grid
          have _gap := CornersBank.abs_signedReading_sub_le_of_complements left right lastChart variation grid
            (fun face => leftInside face 0) (fun face => rightInside face 0) scans complete complements reconstructed
            targetStrips targetPaid residueComplete sourceStrips sourcePaid
          let leftReading := CornersBank.normalizedSignedReading originalLeft leftReady firstJet grid
          let rightReading := CornersBank.normalizedSignedReading originalRight rightReady firstJet grid
          let missingReported := if reversed then true else
            let noSource : CornersBank first (Fin.elim0 : Fin 0 → Fin first.flat.faceCount) 8 :=
              DependentVector.ofFn (fun index => index.elim0)
            match CornersBank.inspectAlignment noSource right lastChart bounds with
            | .inspected _ _ _ (.unplaced row _ _) => row.val == 0
            | _ => false
          missingReported && decide ((∀ row, (checked row).orientation.reversed = reversed ∧
            (edges row).clocks.start = (if reversed then 1 else 0) ∧
            (edges row).clocks.finish = (if reversed then 0 else 1)) ∧
            0 < leftReading ∧ leftReading = rightReading ∧ leftReading = left.signedReading firstChart firstJet grid ∧
            left.signedReading lastChart lastJet grid = right.signedReading lastChart lastJet grid ∧
            (∀ row, 0 < (Subedge.sourceOccurrences scans.get complete row).length))
        | _, _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

/-- Three different collinear parameter vertices retain an exact zero-area outcome. -/
private def collinearReported : Bool :=
  let vertices : Fin 3 → Point Rational := fun slot =>
    ⟨if slot.val = 0 then -1 else if slot.val = 1 then 0 else 1, 0⟩
  match Triangle.Orientation.inspect vertices with
  | .zero _ => true
  | .oriented _ => false

/-- Check a signed native radial tag against the accepted graph of its own original diagonal tetrahedron. -/
public def checkCoveredNativeTag (original : SectionInput.Prepared input equation) : IO Unit := do
  let volume := VolumeInspection.inspect equation input.partition
  let .valid uniform := volume.verify
    | throw (IO.userError "The original sphere volume did not resolve.")
  let wall := original.boundary.margin original.boundaryReady
  let regular := volume.margin uniform
  let ranges := SecantRanges.ofEquation equation Purelib.Examples.Geometry.Sphere.ShellMesh.domain
  let .prepared prepared := diagonalRefinedInput.prepareWithSimplex equation 80
    | throw (IO.userError "The diagonal refinement did not certify the original sphere sections.")
  let .ready mesh := prepared.triangulate
    | throw (IO.userError "The refined diagonal sphere did not assemble a closed mesh.")
  let face : Fin prepared.flat.faceCount ←
    if bounded : 592 < prepared.flat.faceCount then pure ⟨592, bounded⟩
    else throw (IO.userError "The covered diagonal face is missing.")
  let tag : Point Rational := ⟨1 / 2, 1 / 2⟩
  let weights := SectionInput.Prepared.FaceLift.CurvatureObservation.radialWeights tag
  let seed := prepared.liftFace face weights
    (SectionInput.Prepared.FaceLift.CurvatureObservation.radialWeights_nonnegative tag
      (by decide +kernel) (by decide +kernel))
    (SectionInput.Prepared.FaceLift.CurvatureObservation.radialWeights_total tag)
  let leaf := divNat seed.cell
  let index := modNat seed.cell
  unless mesh.euler = 2 ∧ prepared.flat.faceCount = 672 ∧ leaf.val = 111 ∧ index.val = 0 do
    throw (IO.userError "The original diagonal face changed its tetrahedron.")
  let .covered covered := Graph.Patch.NeighborhoodScale.inspectCell ranges wall.property.1 regular.property.1
    wall.property.2 regular.property.2
    (diagonalRefinedInput.partition.leaf_refines (List.get_mem diagonalRefinedInput.partition.leaves leaf))
    ((prepared.sections.get leaf).get index) (prepared.sectionsReady leaf index)
    | throw (IO.userError "The original diagonal tetrahedron did not retain its whole-cell graph.")
  let chart := covered.chartOfCrossing seed.retained
  let quarter := QuarterPeriod.Quadrature.build 2
  let observed := seed.observeCurvature 0 0 quarter
  let slot : Fin observed.cells.length ←
    if bounded : 0 < observed.cells.length then pure ⟨0, bounded⟩
    else throw (IO.userError "The covered diagonal face lost its radial tag.")
  let sample := (observed.samples.get slot).get slot
  let jet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation chart.val.box)
  let comparison := SectionInput.Prepared.FaceLift.CurvatureObservation.Sample.GraphReference.ofCellChart
    sample chart jet
  let native := sample.term / quarter.fullTurnDenominator
  let gap := ratAbs (native - comparison.value)
  unless observed.cells.length = 1 ∧ sample.parameter = tag ∧ sample.lift.cell = seed.cell ∧
      0 < native ∧ 0 < comparison.value ∧ comparison.value = sample.graphTerm chart.val.patch jet ∧
      gap ≤ comparison.allowance ∧ gap < 1 / 32 do
    throw (IO.userError "The original radial tag or signed diagonal sphere graph comparison changed.")
  Purelib.System.IO.println "The original diagonal sphere tag paid its retained whole-cell graph comparison."

/-- Check the same original one-face case and the enlarged two-face bank with negative source orientation. -/
public def check (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation) : IO Unit := do
  let sourceFace : Fin first.flat.faceCount ←
    if valid : 49 < first.flat.faceCount then pure ⟨49, valid⟩
    else throw (IO.userError "Original sphere face 49 is missing.")
  let targetFace : Fin last.flat.faceCount ←
    if valid : 105 < last.flat.faceCount then pure ⟨105, valid⟩
    else throw (IO.userError "Refined sphere face 105 is missing.")
  unless covers first last (fun _ : Fin 1 => sourceFace) (fun _ : Fin 1 => targetFace) 0 0 1 false do
    throw (IO.userError "The original sphere face pair failed its two-chart coverage or signed comparison.")
  let otherSource : Fin first.flat.faceCount ←
    if valid : 100 < first.flat.faceCount then pure ⟨100, valid⟩
    else throw (IO.userError "Original sphere face 100 is missing.")
  let otherTarget : Fin last.flat.faceCount ←
    if valid : 156 < last.flat.faceCount then pure ⟨156, valid⟩
    else throw (IO.userError "Refined sphere face 156 is missing.")
  let sourceFaces := fun row : Fin 2 => if row.val = 0 then sourceFace else otherSource
  let targetFaces := fun row : Fin 2 => if row.val = 0 then targetFace else otherTarget
  unless collinearReported && covers first last sourceFaces targetFaces 0 1 0 true do
    throw (IO.userError "The original sphere bank failed its negative source orientation or lost its signed readings.")
  Purelib.System.IO.println "The two original sphere mesh banks preserve positive and reversed graph-side readings."
  checkCoveredNativeTag first

/-- Choose a local implicit sphere graph at the actual retained native point. -/
private def nativeChart (point : Fin 3 → Rational) : Box × Fin 3 :=
  let magnitude := fun i => ratAbs (point i)
  let first : Fin 3 := if magnitude 0 ≤ magnitude 1 then 1 else 0
  let axis : Fin 3 := if magnitude first ≤ magnitude 2 then 2 else first
  let positive := (0 : Rational) ≤ point axis
  let lower := fun i => if i = axis then (if positive then 1/4 else -(5/4)) else point i - 1/32
  let upper := fun i => if i = axis then (if positive then 5/4 else -(1/4)) else point i + 1/32
  (Box.between lower upper, axis)

/-- Check one graph comparison using the actual retained native radial term and its original quarter. -/
private def checkNativeFace {source : SectionInput box} {prepared : SectionInput.Prepared source equation}
    {quarter : QuarterPeriod.Quadrature} (reading : CurvatureReading prepared 0 0 quarter) (index : Nat) : IO Unit := do
  let face : Fin prepared.flat.faceCount ←
    if bounded : index < prepared.flat.faceCount then pure ⟨index, bounded⟩
    else throw (IO.userError "The original sphere face is missing from the native bank.")
  let original := (reading.faces.get face).2
  let slot : Fin original.cells.length ←
    if bounded : 0 < original.cells.length then pure ⟨0, bounded⟩
    else throw (IO.userError "The original sphere face lost its native midpoint.")
  let sample := (original.samples.get slot).get slot
  let chart := nativeChart sample.crossing.point
  let .certified checked := sample.inspectGraph chart.1 chart.2
    | throw (IO.userError "A fixture chart did not cover the original sphere sample.")
  let gap := ratAbs (sample.term / quarter.fullTurnDenominator - checked.value)
  unless 0 < checked.value ∧ gap ≤ checked.allowance ∧ gap < 1 / 32 do
    throw (IO.userError "The graph term disagreed with the original signed native radial observation.")

/-- Exercise graph pullbacks on both original sphere banks without replaying their radial observations. -/
public def checkNativeTags {first : SectionInput.Prepared input equation}
    {last : SectionInput.Prepared activeRefinedInput equation} {quarter : QuarterPeriod.Quadrature}
    (source : CurvatureReading first 0 0 quarter) (target : CurvatureReading last 0 0 quarter) : IO Unit := do
  checkNativeFace source 49
  checkNativeFace source 100
  checkNativeFace target 105
  checkNativeFace target 156

/-- Compare all original signed graph tags on independently selected spatial, crossing and period grids. -/
public def checkIndependentNativeGrids : IO Unit := do
  let .prepared sphere := input.prepare equation
    | throw (IO.userError "The original sphere preparation failed.")
  let .ready mesh := sphere.triangulate
    | throw (IO.userError "The original sphere triangulation failed.")
  unless sphere.flat.faceCount = 144 ∧ mesh.euler = 2 do
    throw (IO.userError "The original prepared sphere mesh changed.")
  let centerGrid := QuarterPeriod.Quadrature.build 1
  let firstGrid := QuarterPeriod.Quadrature.build 2
  let lastGrid := QuarterPeriod.Quadrature.build 3
  let basis := sphere.readCurvatureParallelWith mesh 0 1 centerGrid 16
  let firstRaw := basis.resampleParallel 0 1 firstGrid
  let lastRaw := basis.resampleParallel 1 2 lastGrid
  let before : (basis.resample 0 1 firstGrid).GraphCheck :=
    basis.resampleParallel_eq 0 1 firstGrid ▸ firstRaw.inspectGraph nativeChart true
  let after : (basis.resample 1 2 lastGrid).GraphCheck :=
    basis.resampleParallel_eq 1 2 lastGrid ▸ lastRaw.inspectGraph nativeChart true
  let .certified _ left := before
    | throw (IO.userError "The original coarse graph grid had an unresolved tag.")
  Purelib.System.IO.println "Certified all 144 original coarse graph tags."
  let .certified _ right := after
    | throw (IO.userError "The original fine graph grid had an unresolved tag.")
  Purelib.System.IO.println "Certified all 576 original fine graph tags."
  have firstPeriod : centerGrid.depth + 0 ≤ firstGrid.depth := by
    dsimp only [centerGrid, firstGrid]
    rw [QuarterPeriod.Quadrature.build_depth, QuarterPeriod.Quadrature.build_depth]
    decide +kernel
  have lastPeriod : centerGrid.depth + 0 ≤ lastGrid.depth := by
    dsimp only [centerGrid, lastGrid]
    rw [QuarterPeriod.Quadrature.build_depth, QuarterPeriod.Quadrature.build_depth]
    decide +kernel
  let bound := CurvatureReading.GraphComparison.gapOfResamplePair basis left right 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) firstPeriod lastPeriod
  let observed := ratAbs (right.value - left.value)
  unless observed ≤ bound.val ∧ observed < 1 do
    throw (IO.userError "The independently refined signed graph readings exceeded their checked bound.")
  Purelib.System.IO.println "The independent spatial, crossing and auxiliary grids meet the signed enclosure."

end TestPurelib.Geometry.ImplicitSphereGraphCoverage
