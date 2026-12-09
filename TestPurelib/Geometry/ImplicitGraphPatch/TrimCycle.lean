module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingAffine
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingFrameWord
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWindingPeriod
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimEulerGeometry
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngularEuler
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleTerminal
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.AreaCoverStrip
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingAffine
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingFrameWord
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWindingPeriod
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimEulerGeometry
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.AreaCoverStrip
meta import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngularEuler
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleTerminal

/-! # A closed ambient circle on a curved, nonrational implicit graph -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.TrimCycle

open Purelib.Data.Fin (Check)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Implicit (DerivativeRanges PolynomialJet StrictSign)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
  (AreaCover ReadingRequest TurningTerms inspectAreaCover)
open Purelib.Polynomial.Multivariate (Sparse)

open Patch.Trim
open Patch.Trim.Boundary.AreaCover (StripScales StripStage stripAreaScale stripDepth)

/-- The actual surface is the positive-height graph of `z² = x + 2`. -/
private def equation : Sparse Rational 3 :=
  let z : Sparse Rational 3 := Sparse.atom 2
  (z.mul z).sub ((Sparse.atom 0).add (Sparse.constant 2))

/-- The ambient trim is the inside of the circle `x² + y² = 1/8`. -/
private def trim : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  ((x.mul x).add (y.mul y)).sub (Sparse.constant (1 / 8))

/-- Both original graph height faces stay strictly clear on every chart in the grid. -/
private def height : Bounds := ⟨1, 2, by decide +kernel⟩

/-- The original coordinate intervals retain two outer bands and the central band. -/
private def low : Bounds := ⟨-1 / 2, -1 / 8, by decide +kernel⟩

/-- The same inner band supplies the original sides of the center chart. -/
private def mid : Bounds := ⟨-1 / 8, 1 / 8, by decide +kernel⟩

/-- The opposite outer band retains its own original rational endpoints. -/
private def high : Bounds := ⟨1 / 8, 1 / 2, by decide +kernel⟩

/-- Index the eight boundary charts around the center, beginning at the bottom left. -/
private def rectangle (index : Fin 8) : Bounds × Bounds :=
  match index.val with
  | 0 => (low, low)
  | 1 => (mid, low)
  | 2 => (high, low)
  | 3 => (high, mid)
  | 4 => (high, high)
  | 5 => (mid, high)
  | 6 => (low, high)
  | _ => (low, mid)

/-- Keep the original intervals of one chart with the common graph height. -/
private def chartBox (index : Fin 8) : Box :=
  let spans := rectangle index
  ⟨fun coordinate => if coordinate = 0 then spans.1 else if coordinate = 1 then spans.2 else height⟩

/-- The two horizontal side charts vary in the second coordinate and the others vary in the first. -/
private def pivot (index : Fin 8) : Fin 3 := if index.val = 1 ∨ index.val = 5 then 1 else 0

/-- The selected original trim pivot is distinct from the graph height. -/
private theorem pivot_ne_height (index : Fin 8) : pivot index ≠ 2 := by
  unfold pivot
  split <;> decide +kernel

/-- The side charts cross both original faces and refine those original endpoint observations. -/
private def sideChart {surface : Sparse Rational 3} {index : Fin 8} (patch : Patch surface (chartBox index) 2) :
    Option (ChartArc surface trim) := do
  let tests := Patch.TrimCell.Tests.ofHeights patch trim (pivot index) (pivot_ne_height index)
    (fun _ => height) (fun _ => by change height.Refines height; exact ⟨le_rfl, le_rfl⟩)
  let .crossed crossing := tests.check | none
  let .ready arc := crossing.inspectArc 4 | none
  let .finished lowerSpan _ lower := (arc.ports false).2.refine 4 3 | none
  let .finished upperSpan _ upper := (arc.ports true).2.refine 4 3 | none
  return ChartArc.ofCrossing ((arc.setPort false ⟨lowerSpan, lower⟩).setPort true ⟨upperSpan, upper⟩)

/-- The corner charts retain two actual adjacent wall crossings, refined to a different depth. -/
private def cornerChart {surface : Sparse Rational 3} {index : Fin 8} (patch : Patch surface (chartBox index) 2)
    (depth : Nat) : Option (ChartArc surface trim) := do
  let .observed _ _ walls := (Patch.Trim.Boundary.inspect patch trim 4).2 | none
  let .crossed crossing := walls.inspectAdjacent | none
  let .finished _ _ first := crossing.first.bracket.refine 4 depth | none
  let .finished _ _ last := crossing.last.bracket.refine 4 depth | none
  let .oriented directed := crossing.inspectDirection first last | none
  return ChartArc.ofAdjacent directed

/-- Admit the correct original local arc at the selected position of the supplied chart grid. -/
private def inspectChart (surface : Sparse Rational 3) (depth : Nat) (index : Fin 8) :
    Option (ChartArc surface trim) := do
  let .certified patch _ := Patch.inspect surface (chartBox index) 2 | none
  if index.val % 2 = 0 then cornerChart patch depth else sideChart patch

/-- The eight original boundary charts and the retained middle rectangle share this graph box. -/
private def wholeChart : Box :=
  ⟨fun axis => if axis = 2 then height else ⟨-1 / 2, 1 / 2, by decide +kernel⟩⟩

/-- Cut the original vertical span at both retained boundary chart walls. -/
private def gridColumn (box : Rectangle) (lower : box.yLower ≤ -1 / 8 ∧ -1 / 8 ≤ box.yUpper)
    (upper : (-(1 / 8) : Rational) ≤ 1 / 8 ∧ 1 / 8 ≤ box.yUpper) : Mesh box :=
  .horizontal (-1 / 8) lower (Mesh.uniform _ 0)
    (.horizontal (1 / 8) upper (Mesh.uniform _ 0) (Mesh.uniform _ 0))

/-- The original global graph rectangle is the projection of the checked chart. -/
private def wholeRectangle : Rectangle :=
  ⟨-1 / 2, 1 / 2, -1 / 2, 1 / 2, by decide +kernel, by decide +kernel⟩

/-- The original area mesh uses the actual left, middle and right chart cuts. -/
private def coverMesh : Mesh wholeRectangle :=
  .vertical (-1 / 8) (by decide +kernel)
    (gridColumn _ (by decide +kernel) (by decide +kernel))
    (.vertical (1 / 8) (by decide +kernel)
      (gridColumn _ (by decide +kernel) (by decide +kernel))
      (gridColumn _ (by decide +kernel) (by decide +kernel)))

/-- Retain the original graph jet over the common chart used for the independent area read. -/
private def areaJet (surface : Sparse Rational 3) :
    PolynomialJet (DerivativeRanges.ofEquation surface wholeChart) :=
  PolynomialJet.ofRanges (DerivativeRanges.ofEquation surface wholeChart)

/-- The nine-cell area mesh certifies exactly the closed bank's eight original chart occurrences. -/
private def checkArea (surface : Sparse Rational 3) (bank : Fin 8 → ChartArc surface trim)
    (grid : Quadrature) (curved : Bool) :
    Option ((patch : Patch surface wholeChart 2) ×
      (area : AreaReading patch trim (areaJet surface) grid 4 coverMesh) × AreaCover area bank) := do
  let .certified patch _ := Patch.inspect surface wholeChart 2 | none
  let jet := areaJet surface
  let area := Patch.Trim.observeArea patch trim jet grid 4 coverMesh
  let .ready cover := inspectAreaCover area bank | none
  have _covered (point : Fin 3 → Rational) := cover.joint_iff (point := point)
  let coarse := Patch.Trim.observeArea patch trim jet grid 4 (Mesh.uniform patch.parameterBox 0)
  let .uncovered _ coarseRows missing _ := inspectAreaCover coarse bank | none
  let .uncovered .. := coarseRows.get missing | none
  let smaller := (bank 0).patch
  let smallerJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation surface (bank 0).box)
  let smallerArea := Patch.Trim.observeArea smaller trim smallerJet grid 4 (Mesh.uniform smaller.parameterBox 0)
  let .chartOutside outside _ := inspectAreaCover smallerArea bank | none
  let zeroTrim : Sparse Rational 3 := Sparse.constant 0
  let zeroSide := Patch.Trim.observeArea patch zeroTrim jet grid 4 (Mesh.uniform patch.parameterBox 0)
  let emptyBank : Fin 0 → ChartArc surface zeroTrim := Fin.elim0
  let .uncovered _ zeroRows contact _ := inspectAreaCover zeroSide emptyBank | none
  let .kept _ := (zeroSide.cells.get contact).item.mask | none
  let .uncovered .. := zeroRows.get contact | none
  let assignments := List.ofFn fun index : Fin area.cells.length =>
    match cover.rows.get index with
    | .covered chart _ => some chart.val
    | .clear (.negative _) => some 8
    | _ => none
  let areaSign := if curved then decide (area.value < 0) else
    decide (area.value = 0 ∧ area.enclosure.lower = 0 ∧ area.enclosure.upper = 0)
  if areaSign && decide (missing.val = 0 ∧ outside.val = 1 ∧
    assignments = [some 0, some 7, some 6, some 1, some 8, some 5, some 2, some 3, some 4]) then
    some ⟨patch, area, cover⟩
  else none

/-- Check the single-sign scope and terminal allowance of an already retained original arc read. -/
private def checksArc {surface : Sparse Rational 3} {arc : ChartArc surface trim}
    {request : ReadingRequest arc.patch trim} (saved : ChartArc.Observation arc request) (opposite curved : Bool) :
    Bool :=
  let allowance := saved.allowance
  let direction := arc.readingDirection
  let unused := Patch.Trim.clockAxis arc.normal arc.readingClock
  let seen := StrictSign.check (arc.patch.trimSlopeRange direction.secants unused)
  match seen, arc.terminalSpan with
  | .possible _, none =>
    opposite && decide (allowance.1 = 0 ∧ allowance.2 = 0)
  | .signed _, some terminal =>
    !opposite && decide (0 < terminal.width ∧ 0 < allowance.1) &&
      (curved || decide (allowance.2 = 0))
  | _, _ => false

/-- The checked curved trim bank pays actual refined omission and interior curvature variation. -/
private def checkRefinedArea {surface : Sparse Rational 3} {patch : Patch surface wholeChart 2}
    {grid : Quadrature} {area : AreaReading patch trim (areaJet surface) grid 4 coverMesh}
    {bank : Fin 8 → ChartArc surface trim} (cover : AreaCover area bank) : Bool := Id.run do
  let .paid (fine := fine) covered budget _ := cover.inspectRefinement 1 6 (1 / 16) | return false
  let omissions := List.ofFn fun index : Fin fine.cells.length =>
    if uncertain : (fine.cells.get index).item.unresolved = true then
      some (covered.omissionChart index uncertain).val.val
    else none
  have _checked := budget.value_sub_interior_le
  let scales : StripScales := ⟨2, by decide +kernel, 4, 4⟩
  let scale := stripAreaScale scales bank
  let request := (3 / 4 : Rational) * scale
  let depth := stripDepth scales bank request
  let .ready stage := StripStage.inspect fine scales depth | return false
  let .limited _ _ := StripStage.inspect fine {scales with trimWidth := 0} depth | return false
  if positive : 0 < request then
    have _paid := covered.unresolvedWeight_le_at_stripDepth positive stage
    if !(decide (depth = 1 ∧ (covered.stripBoxes scales depth).length = 16 ∧
        fine.unresolvedWeight ≤ request)) then return false
  else return false
  return (omissions.any (· == some 4)) && decide (fine.cells.length = 36 ∧
    fine.unresolvedWeight < area.unresolvedWeight ∧
    0 < budget.omitted ∧ budget.omitted < area.omissionBound ∧ fine.value < 0 ∧
    Fraction.abs (fine.value - fine.interior Patch.Trim.AreaLeaf.value) ≤ budget.omitted)

/-- The original cached angular path and its retained wall rays give one strict-half-plane frame word. -/
private def checkArcFrameWord {surface : Sparse Rational 3} {arc : ChartArc surface trim}
    {request : ReadingRequest arc.patch trim} {grid : Quadrature}
    {original : ChartArc.Observation arc request} {attempt : original.AngularOutcome grid}
    (saved : ChartArc.ClosedBank.FrameArcReading attempt)
    (first last : PortRay arc.entry.planarClock arc.entry.clockAscending) : Bool := Id.run do
  let result := saved.sampled
  let word := saved.word
  let ascending := ChartArc.ClosedBank.frameClockAscending arc
  have _same := word.attachedScans_turn first last
  let attached := word.attachedScans first last
  let middle := word.scans
  let empty := Patch.Trim.Boundary.Reading.AngularPath.done (last := result.finalNode) (chordGrid := grid)
  let .ready singleton := empty.checkFrameWord arc.entry.planarClock arc.entry.clockAscending ascending |
    return false
  have _empty := singleton.scans_empty rfl
  have _fee := word.attachedReading_gap_le first last grid
  return Nat.beq attached.length 4 && Nat.beq singleton.scans.length 0 &&
    decide (Fraction.abs (Patch.Trim.Boundary.Reading.AngularPath.scanReading attached grid -
      Patch.Trim.Boundary.Reading.AngularPath.scanReading middle grid) ≤ word.attachmentFee first last)

/-- Read the actual closed contour and the independently triangulated kept polygon. -/
private def circleReading (reverse : Bool) (depth : Nat := 4) (curved : Bool := false)
    (checkGeometry : Bool := false) :
    Option (List (Rational × Rational) × Int × TurningTerms × (Rational × Rational)) := do
  let y : Sparse Rational 3 := Sparse.atom 1
  let original := if curved then equation.sub ((Sparse.constant (1 / 3)).mul (y.mul y)) else equation
  let surface := if reverse then (Sparse.constant (-1)).mul original else original
  let rows := DependentVector.ofFn (inspectChart surface depth)
  let .valid admitted := Check.check (fun index : Fin 8 => (rows.get index).isSome = true) | none
  let bank (index : Fin 8) := (rows.get index).get (admitted index)
  let partialBank (index : Fin 2) := bank (Fin.castLE (by decide) index)
  let .unresolved observed missing _ := ChartArc.checkClosedFromFaces (ChartArc.inspectFaces partialBank) |
    none
  let .unmatched _ := (observed.get missing).val | none
  let attempts := ChartArc.inspectFaces bank
  let .ready closed := ChartArc.checkClosedFromFaces attempts | none
  let grid := Quadrature.build 2
  let some ⟨parent, area, cover⟩ := checkArea surface bank grid curved | none
  let refinementCheck := if curved then checkRefinedArea cover else true
  let [component] := closed.components.components | none
  let orbit := component.orbit
  let .ready chords forward := closed.checkChords orbit | none
  let walls := closed.readWalls orbit 4
  let .ready frames frameForward := closed.checkWallFrame orbit walls grid | none
  let framed := closed.frameTurn orbit walls frames frameForward
  have _frameTurn := closed.frameTurn_eq_tangentTurn orbit walls frames frameForward chords forward
  let expected := if reverse then [0, 7, 6, 5, 4, 3, 2, 1] else [0, 1, 2, 3, 4, 5, 6, 7]
  let widths := List.ofFn fun position : Fin orbit.length =>
    let exit := (bank (orbit.node position)).exit
    let entry := (bank (orbit.node (orbit.nextIndex position))).entry
    let join := closed.cycleJoin orbit position
    have _bounds := join.refines
    have _same := closed.cycleJoin_readback orbit position
    have _distance := join.trim_gap_le exit.bracket.first entry.bracket.first
    have _frame := closed.projectionFrame_eq orbit position
    have _inside := closed.vertices_inside orbit position
    have _wall := closed.exit_eq_next_entry orbit position
    let next := orbit.nextIndex position
    have _directed := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
    have _shared := closed.wallHalfPlane orbit walls position (chords.get position).val
      (chords.get next).val (forward position) (forward next)
    have _sample := join.sample_projectedExit 4
    have _physical := join.sample_on_faces 4
    decide (exit.key = entry.key ∧ exit.span.width ≠ entry.span.width ∧
      0 < join.span.width ∧ join.span.width < 1 / 16 ∧
      0 < exit.signedClock (closed.wallTangent orbit walls position))
  let ⟨boundary, .ready total⟩ := ChartArc.ClosedBank.inspectBoundary orbit grid 1 4 3 | none
  let angleAttempts := ChartArc.ClosedBank.observeAngular boundary (Quadrature.build 2)
  let .ready frameWord := ChartArc.ClosedBank.checkFrameWords angleAttempts | none
  have _scansMeet := frameWord.rows_chain frames frameForward
  have _closedPath := frameWord.rows_direction_path frames frameForward
  have _integerTurn := frameWord.rows_integer_turn frames frameForward
  let frameScans := frameWord.rows frames frameForward
  let scanTurn := Lifted.sum (by decide +kernel) ChartArc.ClosedBank.FrameScan.turn frameScans
  let scanCheck := decide (frameScans.length = 32 ∧ scanTurn.winding = framed.winding ∧
    scanTurn.direction.value.re = 1 ∧ scanTurn.direction.value.im = 0)
  let frameWordChecks := List.ofFn fun position : Fin orbit.length =>
    checkArcFrameWord (frameWord.readAt position)
      (closed.frameEntryPort orbit walls frames frameForward position)
      (closed.frameExitPort orbit walls frames frameForward position)
  let arcChecks := List.ofFn fun position : Fin orbit.length =>
    checksArc (boundary.get position) ((orbit.node position).val % 2 = 1) curved
  let .ready region := closed.preparePolygon orbit | none
  let winding := region.checkWinding
  let .valid accepted := winding.result | none
  let samePeriod := fun position : Fin orbit.length =>
    ReadingRequest.ofEquations_period (bank (orbit.node position)).patch trim grid 1 4 3
  have _frameEuler := ChartArc.ClosedBank.frameTurn_eq_euler frames frameForward chords forward region winding accepted
  let greenCheck ← if checkGeometry then do
    let paths := fun position : Fin orbit.length => (frameWord.readAt position).sampled
    let .sweep (.chamber _ _ _ _ _ (.order failed _ _) _) _ :=
      closed.prepareConnectionPolygon orbit paths | none
    let jet := areaJet surface
    let .ready polygon := PolygonGreen.inspect parent jet grid 4 region | none
    let uniform := Patch.Trim.observeArea parent trim jet grid 4 (Mesh.uniform parent.parameterBox 3)
    let .ready uniformCover := inspectAreaCover uniform bank | none
    let overlap := PolygonGreen.inspectMask polygon uniform
    let connection := closed.readKeptConnectionPolygon orbit paths total polygon uniformCover.charts samePeriod
    have _boundaryFee := connection.gap_le
    let .ready angleTotal := ChartArc.ClosedBank.checkAngular angleAttempts | none
    let angular := frameWord.checkEulerAngular frames frameForward angleTotal total chords forward region winding
      accepted grid samePeriod 256 (by decide +kernel)
    let .ready angularPaid := angular.2 | none
    let fixed := Request.ofPositive 256 (by decide +kernel)
    let .inconclusive limited _ := closed.checkFiniteEuler uniformCover total samePeriod region fixed | none
    let measured := polygon.fee +
      (overlap.densityRetag + overlap.branches.keptDeficit + overlap.branches.discardedExcess +
        overlap.branches.mixedDiscrepancy) +
      (connection.connectorFee + connection.polygonFee) + (angularPaid.retagValue + 256) +
      uniform.enclosure.width + total.terminalGeodesic
    let tolerance := Fraction.abs measured + 1
    have positive : 0 < tolerance :=
      Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
    let accuracy := Request.ofPositive (tolerance ^ 2) (Arithmetic.exact_rational_sq_pos positive.ne')
    let .paid compared within := closed.checkFiniteEuler uniformCover total samePeriod region accuracy | none
    have _geometry := compared.radius_le_of_geometry polygon overlap connection angularPaid
    have _square := compared.squared_lt accuracy within (fun cell => cell.value)
      (fun row _ => row.item.value_contains) (fun _ => .omitted)
    pure (decide (failed.map Fin.val = [1, 0, 31, 28] ∧
      polygon.nominalArea < 0 ∧ connection.connectorFee > 0 ∧ 0 < connection.polygonFee ∧
      compared.radius = limited.radius ∧ compared.radius ≤ measured ∧
      0 < overlap.densityRetag + overlap.branches.keptDeficit + overlap.branches.discardedExcess +
        overlap.branches.mixedDiscrepancy ∧
      region.triangles.mesh.triangulation.eulerCharacteristic = 1))
  else pure true
  let angleCheck :=
    if depth = 13 && !curved then
      match ChartArc.ClosedBank.checkAngular angleAttempts with
      | .ready angles =>
        have _paid := angles.central_gap_le total
        have _attached := frameWord.periodValue_gap_le frames frameForward angles total grid samePeriod
        let stage := frameWord.checkEulerAngular frames frameForward angles total chords forward region winding
          accepted grid samePeriod (1 / 16) (by decide +kernel)
        let fee := angles.allowance + frameWord.wallAngularFee frames frameForward grid
        let attached := frameWord.periodValue frames frameForward grid (Quadrature.build 2)
        let enough := match stage.2 with
          | .periodUnpaid _ => decide (grid.depth < stage.1.val.1)
          | .clockUnpaid _ _ => decide (stage.1.val.1 ≤ grid.depth ∧ (2 : Nat) < stage.1.val.2)
          | .ready paid =>
            have _originalAngle := paid.paid
            decide (Fraction.abs (total.terms.angular - 1) ≤ paid.retagValue + 1 / 16)
        enough && decide (1 / 2 < angles.value ∧ angles.value < 3 / 2 ∧ 0 < angles.allowance ∧
          Fraction.abs (attached - total.terms.angular) ≤ fee)
      | .unresolved _ _ => false
    else true
  have _winding := winding.exteriorWinding accepted
  have _regionEuler := closed.tangentTurn_eq_euler orbit chords forward walls region winding accepted
  let affine := Lifted.sum (by decide +kernel)
    (fun position => (closed.keptCorner orbit chords forward position).scan.traversal.turn)
    (List.ofFn fun position => position)
  let tangent := closed.tangentTurn orbit chords forward walls
  let other := closed.readWalls orbit 2
  have _same := closed.tangentTurn_depth_eq orbit chords forward walls other
  have _affine := closed.tangentTurn_eq_chordTurn orbit chords forward walls
  have _normal := closed.normalizedTangentTurn_eq_chordTurn orbit chords forward walls
  let normalized := ChartArc.ClosedBank.normalizeTurn (bank := bank) (start := component.start) tangent
  let tangentChecks := decide (framed.winding = tangent.winding ∧
    tangent.winding = (if reverse then -1 else 1) ∧
    tangent.direction.value.re = 1 ∧ tangent.direction.value.im = 0 ∧
    normalized.winding = region.triangles.mesh.triangulation.eulerCharacteristic ∧
    affine.winding = normalized.winding ∧ affine.direction.value.re = 1 ∧ affine.direction.value.im = 0)
  let accuracy := if curved then Request.ofPositive 1 (by decide +kernel)
    else Request.ofPositive (1 / 16) (by decide +kernel)
  let comparison := ChartArc.ClosedBank.checkFiniteEuler cover total
    (fun position => ReadingRequest.ofEquations_period (bank (orbit.node position)).patch trim grid 1 4 3)
    region accuracy
  let comparisonCheck := match comparison with
    | .paid paid within =>
      have _square := paid.squared_lt accuracy within (fun cell => cell.value)
        (fun row _ => row.item.value_contains) (fun _ => .omitted)
      decide (depth = 13)
    | .inconclusive _ _ => decide (depth = 4)
    | .incompleteOrbit _ _ => false
  if decide (missing.val = (if reverse then 0 else 1) ∧ orbit.nodes.map Fin.val = expected) &&
      widths.all id && arcChecks.all id && tangentChecks && scanCheck && frameWordChecks.all id &&
      comparisonCheck && angleCheck && refinementCheck && greenCheck then
    some ((closed.keptPolygon orbit).map (fun point => (point.x, point.y)),
      region.triangles.mesh.triangulation.eulerCharacteristic, total.terms,
      (total.terminalGeodesic, total.terminalConnection))
  else none

/-- Both actual gradient orientations produce the same kept polygon and Euler count. -/
private def checkedCircle : Bool :=
  match circleReading false, circleReading true with
  | some (before, firstEuler, firstTurns, firstFees), some (after, lastEuler, lastTurns, lastFees) =>
    decide (before.length = 8 ∧ before = after ∧ firstEuler = 1 ∧ lastEuler = 1 ∧
      1 / 2 < firstTurns.geodesic ∧ firstTurns.geodesic < 3 / 2 ∧ firstTurns.connection = 0 ∧
      firstTurns.angular = lastTurns.angular ∧ firstTurns.connection = lastTurns.connection ∧
      firstFees = lastFees ∧ 0 < firstFees.1 ∧ firstFees.2 = 0)
  | _, _ => false

#guard checkedCircle

/-- Finer original terminal brackets pay a finite boundary request on the same checked loop. -/
private def refinedCircle : Bool :=
  match circleReading false 13 with
  | some (_, euler, terms, fees) =>
    let gap := Fraction.abs (terms.geodesic - (euler : Rational)) + fees.1
    decide (euler = 1 ∧ 0 < fees.1 ∧ gap ^ 2 < (1 / 16 : Rational))
  | none => false

#guard refinedCircle

/-- The same guarded angular comparison keeps the independent Euler count under normal reversal. -/
private def refinedReversedCircle : Bool :=
  match circleReading true 13 with
  | some (_, euler, _, _) => decide (euler = 1)
  | none => false

#guard refinedReversedCircle

/-- The same closed circle pays the original area and boundary read on a graph with nonzero curvature. -/
private def curvedCircle : Bool :=
  match circleReading false 13 true with
  | some (_, euler, _, _) => decide (euler = 1)
  | none => false

#guard curvedCircle

/-- Pay a finite Gauss–Bonnet request on the original curved contour and its independent Euler count. -/
public def checkCurvedTrimGreen : Bool :=
  (circleReading false 4 true (checkGeometry := true)).isSome

end TestPurelib.Geometry.ImplicitGraphPatch.TrimCycle
