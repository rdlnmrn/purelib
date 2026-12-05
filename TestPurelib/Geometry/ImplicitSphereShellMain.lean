module

import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.Geometry.Sphere.ShellMesh
import Purelib.Examples.Geometry.Sphere.StellarMesh.Implicit.Period
import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Request
import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge.SectorArcs
import Purelib.Geometry.Space.Edge.Transverse
import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Link.Arc
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Root
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Approximation
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialProjective
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Closed
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparisonCurvature
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection.Separation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.System.IO
import Purelib.Tactic.Ring
import TestPurelib.Geometry.ImplicitGaussContraction
import TestPurelib.Geometry.ImplicitSphereCut
import TestPurelib.Geometry.ImplicitSphereExterior
import TestPurelib.Geometry.ImplicitSphereGraphCoverage
import TestPurelib.Geometry.ImplicitSphereExteriorCycle
import TestPurelib.Geometry.ImplicitSphereNormalCell
import TestPurelib.Geometry.ImplicitSphereProjectedEuler
import TestPurelib.Geometry.ImplicitSphereTriangleTransfer

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check divNat)
open Purelib.Data.Rat.Bounds.Square (add_sq_le_two)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_lt_add_direct mul_lt_mul_of_pos_left_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Examples.Geometry.Sphere
open Purelib.Examples.Geometry.Sphere.ShellMesh
  (domain input prepare refinedInput activeRefinedInput)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence.EdgeSupport (Star)
open Purelib.Geometry.Space.Edge (Transverse)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit
  (DerivativeRanges MeshProposal PointApproximation PolynomialJet SecantRanges SectionInput SectionMesh
    spatialCoordinate)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Geometry.Surfaces.Implicit.GaussMap (NormalSecants)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation (ProjectiveImage)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared (edgeWeights liftMate_sample_eq)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.Comparison
  (curvature_gap_sq_paid_of_euler_eq)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
  (ReturnBudget componentMap componentMap_roundTrip roundTrip)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (Corner)

/-- An original point on the unit sphere with two nonzero coordinates. -/
private def point (axis : Fin 3) : Rational :=
  if axis = 0 then -3 / 5 else if axis = 1 then 4 / 5 else 0

/-- Compose the two independently checked sphere errors in full-turn units. -/
private theorem compareSphereReadings {first last target : Rational}
    (firstPaid : (first - 2) ^ 2 < target) (lastPaid : (last - 2) ^ 2 < target) :
    (first - last) ^ 2 < 2 * (target + target) := by
  have quarterEq : 2 * (target + target) / 4 = target := by
    rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
      show 2 * (target + target) * (4 : Rational)⁻¹ = target * (4 * (4 : Rational)⁻¹) by ring1,
      show (4 : Rational) * (4 : Rational)⁻¹ = 1 by decide +kernel,
      Purelib.Data.Rat.Fraction.Field.mul_one_direct]
  exact Purelib.Geometry.Plane.Metric.Turning.Period.Budget.quarter_sq_sub_lt
    (quarterEq.symm ▸ firstPaid) (quarterEq.symm ▸ lastPaid)

/-- Verify all retained unresolved tetrahedra of the zero-depth generated sphere. -/
private def checkUnresolvedGeneratedSphere (box : Box) (request : Request) : IO Unit := do
  let budget := { SectionInput.CurvatureBudget.default with geometryDepth := 0 }
  let attempt := SectionInput.readRequested box equation request budget
  match attempt.progress, attempt.geometry with
  | .geometryStopped _, .sections _ _ grid (.unresolvedSimplex inspection _ leaf _) =>
    let rows := inspection.sections.unresolved
    let indices := rows.map fun (row : inspection.sections.Unresolved) => (row.val.1.val, row.val.2.val)
    unless grid.moved.partition.leaves.length = 1 ∧ leaf.val = 0 ∧
        indices = ([0, 1, 2, 3, 4, 5] : List Nat).map (fun localIndex => (0, localIndex)) do
      throw (IO.userError "The depth-zero sphere lost an original unresolved tetrahedron.")
    for row in rows do
      match row.inspection with
      | .oneSide reading true _ _ range =>
        unless (0 < reading.value 0 ∧ range.range.lower ≤ 0 ∧ 0 ≤ range.range.upper) do
          throw (IO.userError "The retained coarse range lost its unresolved zero.")
      | _ => throw (IO.userError "The coarse sphere lost its original one-sided inspection.")
  | _, _ => throw (IO.userError "The depth-zero generated sphere returned an unexpected outcome.")

/-- Compute the curved unit-sphere reference reading used to cross-check the implicit shell meshes. -/
private def computeReferenceTotal (request : Request) :
    IO { reading : Rational // (reading - 2) ^ 2 < request.targetSq } := do
  let .paid reference := StellarMesh.readRequested (StellarMesh.mesh 0) 1 request
    | throw (IO.userError "The curved unit-sphere reference did not pay its original request.")
  have paid : (reference.reading.samples.total - (2 : Rational)) ^ 2 < request.targetSq := by
    have original := StellarMesh.equationTotal_paid reference
    rw [StellarMesh.equationTotal_eq reference.reading] at original
    exact original
  unless (reference.reading.samples.total - (2 : Rational)) ^ 2 < request.targetSq do
    throw (IO.userError "The curved unit-sphere reading did not agree with the certified Euler count.")
  pure ⟨reference.reading.samples.total, paid⟩

/-- Generate a closed unit sphere mesh and return its checked curvature reading. -/
private def computeGeneratedSphere (request : Request) :
    IO { reading : Rational // (reading - 2) ^ 2 < request.targetSq } := do
  let axis : Bounds := ⟨-(17 / 16), 17 / 16, by decide +kernel⟩
  let box : Box := ⟨fun _ => axis⟩
  checkUnresolvedGeneratedSphere box request
  let attempted := SectionInput.readRequested box equation request
  match attempted.progress with
  | .geometryStopped _ =>
    match attempted.geometry with
    | .degenerate axis _ => throw (IO.userError s!"The generated sphere box has zero width on axis {axis.val}.")
    | .boundary _ axis upper leaf _ =>
      throw (IO.userError s!"Generated sphere boundary axis {axis.val}, upper={upper}, leaf {leaf.val} is unresolved.")
    | .sections _ _ _ (.unresolvedSimplex inspection _ leaf unresolved) =>
      match inspection.sections.verifyLeaf leaf with
      | .valid ready => False.elim (unresolved ready)
      | .invalid index _ =>
        throw (IO.userError s!"Unresolved generated sphere section at leaf {leaf.val}, tetrahedron {index.val}.")
    | .sections _ _ _ (.automaticPairWithSimplex _ _ _ _ first last pair _) =>
      let location := s!"leaves {first.val}, {last.val}, local pair {pair.val}"
      throw (IO.userError s!"The generated sphere intersection is unresolved at {location}.")
    | .sections .. => throw (IO.userError "The generated sphere section check stopped before preparing a mesh.")
  | .meshStopped .. => throw (IO.userError "The generated sphere sections did not certify a closed mesh.")
  | .reading selected _ original _ _ outcome _ =>
    if counted : selected.2.flat.faceCount = 360 ∧ original.mesh.euler = 2 then
      let .paid comparison paid := outcome
        | throw (IO.userError "The generated sphere's original curvature did not agree with its checked Euler count.")
      have generated : (original.value - (2 : Rational)) ^ 2 < request.targetSq := by
        rw [comparison.squared_eq, comparison.residual_eq, counted.2] at paid
        exact paid
      pure ⟨original.value, generated⟩
    else
      let counts := s!"{selected.2.flat.faceCount} faces and Euler count {original.mesh.euler}"
      throw (IO.userError s!"The generated sphere has {counts}.")

/-- Compare the independently generated sphere reading with the curved-sphere reference reading. -/
private def checkGeneratedSphereComparison (request : Request)
    (generated : { reading : Rational // (reading - 2) ^ 2 < request.targetSq })
    (reference : { reading : Rational // (reading - 2) ^ 2 < request.targetSq }) : IO Unit := do
  let compared : { difference : Rational // difference ^ 2 < 2 * (request.targetSq + request.targetSq) } :=
    ⟨generated.val - reference.val, compareSphereReadings generated.property reference.property⟩
  unless compared.val ^ 2 < 2 * (request.targetSq + request.targetSq) do
    throw (IO.userError "The generated sphere's comparison exceeded the combined checked error.")

/-- Keep a coarse original sphere pivot when the stored derivative range separates it from zero. -/
private def checkProjectedPivot (saved : SectionInput.Prepared input equation) : IO Unit := do
  let point (axis : Fin 3) : Rational :=
    if axis = 0 then 2 / 7 else if axis = 1 then 3 / 7 else 6 / 7
  let .located _ _ _ _ origin _ := saved.observeFace point
    | throw (IO.userError "The rational original sphere projection point did not locate a face.")
  let observation := origin.lift.observeCurvature 0 0 (QuarterPeriod.Quadrature.build 1)
  if present : 0 < observation.cells.length then
    let cell : Fin observation.cells.length := ⟨0, present⟩
    let image := ProjectiveImage.build observation (NormalSecants.prepare observation.first) (Nat.le_refl 0) cell cell
    let motionFloor := ratAbs (spatialCoordinate image.anchor image.chart.axis) - image.motion
    unless motionFloor ≤ 0 ∧ 0 < image.pivotFloor do
      throw (IO.userError "The stored derivative range did not certify the original coarse sphere pivot.")
  else
    throw (IO.userError "The original sphere face has no radial cell.")

/-- The two clock inputs follow a common coordinate line, staying in the central transverse slabs. -/
private def affineCutPoint (axisValue transverse : Rational) : Fin 3 → Rational :=
  fun axis => if axis = 0 then axisValue else if axis = 1 then transverse else 0

open Purelib.Data.Rat (Interval) in
open Purelib.Data.Rat.Fraction.Order in
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (locate) in
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (SegmentSlopes) in
/-- Certify the first interpolant crossing on a real checked sphere mesh cut. -/
private def checkAffineCut (saved : SectionInput.Prepared input equation) (transverse : Rational)
    (atSeam : Bool) : IO Unit := do
  let first := affineCutPoint 0 transverse
  let last := affineCutPoint (5 / 4) transverse
  letI (endpoint : Fin 3 → Rational) : Decidable (domain.Contains endpoint) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((domain.axis axis).lower ≤ endpoint axis ∧ endpoint axis ≤ (domain.axis axis).upper)))
  if contained : domain.Contains first ∧ domain.Contains last then do
    let clock : Interval := ⟨0, 1, by decide +kernel⟩
    let split := input.partition.splitSegment saved.proper first last contained.1 contained.2 clock
      (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩
    let slopes := SegmentSlopes.build saved.sections split saved.proper
    match slopes.inspect with
    | .invalid index _ =>
      unless index.val = 0 ∧ slopes.get index = 0 do
        throw (IO.userError "The sphere slope check lost the original flat piece.")
    | .valid _ => throw (IO.userError "An initial flat sphere piece passed the positive slope check.")
    let left := locate input.partition saved.proper first contained.1
    let right := locate input.partition saved.proper last contained.2
    let start := left.ofEqualCoordinates (fun direction => by
      change first direction = first direction + (last direction - first direction) * 0
      ring1)
    let finish := right.ofEqualCoordinates (fun direction => by
      change last direction = first direction + (last direction - first direction) * 1
      ring1)
    if negative : saved.sections.affineValue start < 0 then do
      if positive : 0 < saved.sections.affineValue finish then do
        let found := saved.sections.segmentZero split saved.proper saved.checkedFaces start finish negative positive
        unless found.clock = 16 / 35 ∧ found.lowerValue < 0 ∧
            0 < found.occurrence.val ∧ saved.sections.affineValue found.location = 0 do
          throw (IO.userError "The checked sphere section did not return its exact first interpolant zero.")
        let interval := split.clocks.intervals.get found.occurrence
        unless (found.clock == interval.upper) = atSeam ∧ (found.upperValue == 0) = atSeam do
          throw (IO.userError "The retained zero clock lost its intended interior or seam location.")
      else
        throw (IO.userError "The original sphere section's final affine endpoint was not positive.")
    else
      throw (IO.userError "The original sphere section's initial affine endpoint was not negative.")
  else
    throw (IO.userError "The supplied section cut left the certified sphere box.")

/-- Check the actual sphere interpolant zero inside and on the upper face of its selected segment piece. -/
private def checkAffineSegmentZeros (saved : SectionInput.Prepared input equation) : IO Unit := do
  checkAffineCut saved (1 / 5) false
  checkAffineCut saved (-33 / 70) true

open Purelib.Data.Rat (Interval) in
/-- The unit clock used by the original common line. -/
private def affineComparisonWindow : Interval := ⟨0, 1, by decide +kernel⟩

open Purelib.Geometry.Space.Box.Partition (SegmentSplit) in
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (locate) in
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (SegmentZero) in
/-- Use the original independent section samples to find one exact line root. -/
private def findAffineComparisonRoot {proposal : SectionInput domain}
    (prepared : SectionInput.Prepared proposal equation)
    {first last : Fin 3 → Rational}
    (split : SegmentSplit proposal.partition first last affineComparisonWindow) (startIn : domain.Contains first)
    (finishIn : domain.Contains last) : IO (SegmentZero prepared.sections split prepared.proper) := do
  let left := locate proposal.partition prepared.proper first startIn
  let right := locate proposal.partition prepared.proper last finishIn
  let source := left.ofEqualCoordinates (fun axis => by
    change first axis = first axis + (last axis - first axis) * 0
    ring1)
  let target := right.ofEqualCoordinates (fun axis => by
    change last axis = first axis + (last axis - first axis) * 1
    ring1)
  if negative : prepared.sections.affineValue source < 0 then
    if positive : 0 < prepared.sections.affineValue target then
      pure (prepared.sections.segmentZero split prepared.proper prepared.checkedFaces source target negative positive)
    else
      throw (IO.userError "The original sphere cut did not end at a positive sample.")
  else
    throw (IO.userError "The original sphere cut did not begin at a negative sample.")

open Purelib.Data.Rat.Fraction.Order in
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (SegmentSlopes) in
/-- Prove both independent sphere splits strictly monotone on one local line and compare their distinct roots. -/
private def checkAffineRootComparison (source : SectionInput.Prepared input equation)
    (target : SectionInput.Prepared activeRefinedInput equation) : IO Unit := do
  let first := affineCutPoint (-1 / 2) (1 / 5)
  let last := affineCutPoint (-5 / 4) (1 / 5)
  letI (point : Fin 3 → Rational) : Decidable (domain.Contains point) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((domain.axis axis).lower ≤ point axis ∧ point axis ≤ (domain.axis axis).upper)))
  if contained : domain.Contains first ∧ domain.Contains last then do
    let initial := input.partition.splitSegment source.proper first last contained.1 contained.2
      affineComparisonWindow (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩
    let refined := activeRefinedInput.partition.splitSegment target.proper first last contained.1 contained.2
      affineComparisonWindow (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩
    let initialSlopes := SegmentSlopes.build source.sections initial source.proper
    let refinedSlopes := SegmentSlopes.build target.sections refined target.proper
    match initialSlopes.inspect, refinedSlopes.inspect with
    | .valid _, .valid paid =>
        let a ← findAffineComparisonRoot source initial contained.1 contained.2
        let b ← findAffineComparisonRoot target refined contained.1 contained.2
        let saved := a.compare b refinedSlopes target.checkedFaces paid
        let clockDiscrepancy := ratAbs (b.clock - a.clock)
        let spatialDiscrepancy :=
          ratAbs (Box.segmentPoint first last b.clock 0 - Box.segmentPoint first last a.clock 0)
        unless a.clock = 2 / 21 ∧ b.clock = 6 / 29 ∧ clockDiscrepancy = 68 / 609 ∧
            clockDiscrepancy ≤ saved.clockBound ∧ refinedSlopes.floor = 27 / 32 ∧
            spatialDiscrepancy = 17 / 203 ∧
            spatialDiscrepancy ≤ ratAbs (last 0 - first 0) * saved.clockBound do
          throw (IO.userError "The independent sphere section roots lost their exact supported comparison.")
    | _, _ => throw (IO.userError "An original sphere piece failed the local positive slope check.")
  else
    throw (IO.userError "The common line left the original sphere box.")

/-- Check that the existing sphere mesh generates and reciprocally pairs all eight arcs at its first edge root. -/
private def checkRootArcs (saved : SectionInput.Prepared input equation)
    {proposal : MeshProposal saved.flat.source} (mesh : SectionMesh proposal) : IO Unit := do
  if present : 0 < saved.flat.faceCount then
    let first : Corner mesh.owner := ⟨⟨0, present⟩, 0⟩
    let root : Fin proposal.vertexCount := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) first.vertex.isLt⟩
    let arcs := mesh.linkArcs root
    let anchor :: _ := arcs
      | throw (IO.userError "The first sphere root has no generated facet arcs.")
    let port := anchor.1.port
    let some support := port.edgeSupport saved.sectionVertexLabels
      | throw (IO.userError "The generated sphere arc lost its original sign-changing edge.")
    let .ok chart := Transverse.inspect support.edge
      | throw (IO.userError "The generated sphere arc has a degenerate transverse chart.")
    let star := Star.build support saved.checkedFaces chart
    let .closed cycle _ := star.inspect
      | throw (IO.userError "The original four-sector sphere fan did not close.")
    unless cycle.entries.length = 4 ∧ arcs.length = 8 do
      throw (IO.userError "The original sphere crossing lost a tetrahedral sector or a directed facet arc.")
    let geometry := arcs.map (fun entry => entry.2.arcOccurrence)
    for row in List.ofFn (fun index : Fin cycle.entries.length => index) do
      let .ordered ordered _ := (cycle.arcBank row geometry).inspect
        | throw (IO.userError "A sphere sector could not order its original facet arcs.")
      unless ordered.entries.length = 2 do
        throw (IO.userError "A sphere sector lost one of its two original bounding arcs.")
    for arc in arcs do
      let .facet _ := arc.1.mate.val.inspectArc
        | throw (IO.userError "An original sphere facet arc lost its actual facet mate.")
      unless arc.1.mate.val.mate.val.edge = arc.1.edge do
        throw (IO.userError "The original sphere facet arc did not return to its own directed slot.")
  else throw (IO.userError "The sphere shell has no original triangle.")

/-- Report the elapsed time and start the next original sphere regression phase. -/
private def reportPhase (name : String) (started : Nat) : IO Nat := do
  let stopped ← IO.monoMsNow
  Purelib.System.IO.println s!"Implicit sphere {name} finished in {stopped - started} ms"
  (← IO.getStdout).flush
  return stopped

set_option genInjectivity false in
/-- An original prepared sphere and its checked closed triangulation. -/
private structure ClosedMesh (source : SectionInput domain) where
  /-- The original certified section data. -/
  prepared : SectionInput.Prepared source equation
  /-- The mesh assembled from those exact sections. -/
  mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)

/-- Retain the original preparation once and check its mesh and Euler counts. -/
private def withClosedMesh {source : SectionInput domain} (label : String) (faces : Nat)
    (outcome : SectionInput.Outcome source equation) (check : ClosedMesh source → IO Unit) : IO Unit := do
  let .prepared prepared := outcome
    | throw (IO.userError s!"The {label} sphere subdivision did not certify all original tetrahedra.")
  let .ready mesh := prepared.triangulate
    | throw (IO.userError s!"The {label} sphere sections did not give a certified closed mesh.")
  unless prepared.flat.faceCount = faces ∧ mesh.euler = 2 do
    throw (IO.userError s!"The {label} sphere mesh counts changed.")
  check ⟨prepared, mesh⟩

/-- Read the signed sphere curvature at the original quarter-period accuracy. -/
private def ClosedMesh.readCurvature {source : SectionInput domain} (closed : ClosedMesh source)
    (quarter : QuarterPeriod.Quadrature) :=
  closed.prepared.readCurvature closed.mesh 0 0 quarter

/-- Check the original geometry, the active refinement and the retained return transports. -/
private def checkTransport (first : ClosedMesh input) (last : ClosedMesh activeRefinedInput) : IO Unit := do
  let started ← IO.monoMsNow
  let saved := first.prepared
  let mesh := first.mesh
  let active := last.prepared
  let activeMesh := last.mesh
  checkProjectedPivot saved
  checkAffineSegmentZeros saved
  TestPurelib.Geometry.ImplicitSphereProjectedEuler.check saved mesh
  checkRootArcs saved mesh
  let .located value value_eq _ _ origin _ := saved.observeFace point
    | throw (IO.userError "The checker could not locate the given rational point on the unit sphere.")
  if zero : value = 0 then
    let atClock := origin.lift.fiber.atTime origin.clock origin.clock_inside.1.le origin.clock_inside.2.le
    let spatial := atClock.position origin.lift.vertices
    unless ∀ axis : Fin 3, spatialCoordinate spatial axis = point axis do
      throw (IO.userError "The exact recovered sphere clock changed the original point.")
    let sample := origin.lift.crossingSample 12
    let clockZero := origin.clock_zero (value_eq.symm.trans zero)
    let checkedClock : { clock // sample.bracket.interval.Contains clock } :=
      ⟨origin.clock, sample.contains_zero ⟨origin.clock_inside.1.le, origin.clock_inside.2.le⟩ clockZero⟩
    unless sample.bracket.interval.Contains checkedClock.val do
      throw (IO.userError "The original sphere root left its retained bracket.")
  else
    throw (IO.userError "The retained original point had a nonzero polynomial residual.")
  let start : Corner mesh.owner := ⟨origin.index, 0⟩
  match matched : mesh.manifold.incidence.mate start with
  | none => throw (IO.userError "A closed sphere edge did not have its checked opposite occurrence.")
  | some paired =>
    let clock : Rational := 1 / 3
    have lower : 0 ≤ clock := by decide +kernel
    have upper : clock ≤ 1 := by decide +kernel
    let left := saved.liftEdge start.face start.position clock lower upper
    let right := saved.liftEdge paired.face paired.position (1 - clock) (by decide +kernel) (by decide +kernel)
    let compared : { value // value = right.sample 2 } :=
      ⟨left.sample 2, liftMate_sample_eq saved mesh start paired matched clock lower upper 2⟩
    unless ∀ axis : Fin 3, spatialCoordinate compared.val axis = spatialCoordinate (right.sample 2) axis do
      throw (IO.userError "The original lifted samples disagree along a checked sphere seam.")
  let lifted := origin.lift
  let first := DerivativeRanges.ofEquation equation (input.partition.leaves.get (divNat lifted.cell))
  let sample := lifted.crossingSample lifted.interiorDepth
  let density := sample.preparePeriodDensity (PolynomialJet.ofRanges first) (Nat.le_refl _)
  unless 0 < density.val (1 / 2) do
    throw (IO.userError "The rational period density of the lifted sphere face was nonpositive.")
  let started ← reportPhase "original mesh geometry" started
  unless refinedInput.partition.leaves.length = 36 do
    throw (IO.userError "The conforming refinement did not retain its 36 original leaves.")
  let .prepared refined := refinedInput.prepare equation
    | throw (IO.userError "The refined sphere subdivision did not certify all original tetrahedra.")
  let .ready refinedMesh := refined.triangulate
    | throw (IO.userError "The refined sphere sections did not give a certified closed mesh.")
  unless refined.flat.faceCount = 144 ∧ refinedMesh.euler = 2 do
    throw (IO.userError "The refined sphere mesh counts changed.")
  checkAffineRootComparison saved active
  TestPurelib.Geometry.ImplicitSphereGraphCoverage.check saved active
  TestPurelib.Geometry.ImplicitSphereCut.check saved active mesh
  TestPurelib.Geometry.ImplicitSphereTriangleTransfer.checkAxisSlabSeam saved active activeMesh
  TestPurelib.Geometry.ImplicitSphereExterior.check mesh activeMesh
  TestPurelib.Geometry.ImplicitSphereExteriorCycle.check mesh activeMesh
  let started ← reportPhase "refined mesh geometry" started
  let ranges := SecantRanges.ofEquation equation domain
  let shellComponents := mesh.manifold.incidence.components
  let activeComponents := activeMesh.manifold.incidence.components
  unless shellComponents.roots.length = 1 ∧ activeComponents.roots.length = 1 do
    throw (IO.userError "The original and active sphere must each have one checked component.")
  let graphBox : Box := ⟨fun axis =>
    if axis = 0 then ⟨7 / 16, 9 / 16, by decide +kernel⟩
    else if axis = 1 then ⟨-(1 / 16), 1 / 16, by decide +kernel⟩
    else ⟨3 / 4, 1, by decide +kernel⟩⟩
  let parameter : Point Rational := ⟨1 / 2, 0⟩
  let .certified chart _ := Patch.inspect equation graphBox 2
    | throw (IO.userError "The original sphere graph did not certify its opposite faces.")
  have inside : chart.Contains parameter := by
    change ((7 / 16 : Rational) ≤ 1 / 2 ∧ 1 / 2 ≤ 9 / 16) ∧ (-(1 / 16 : Rational) ≤ 0 ∧ 0 ≤ 1 / 16)
    decide +kernel
  if included : ∀ axis : Fin 3, (domain.axis axis).lower ≤ (graphBox.axis axis).lower ∧
      (graphBox.axis axis).upper ≤ (domain.axis axis).upper then
    let localPoint := chart.pointApproximation parameter inside
    let enclosingPoint := localPoint.inBox included
    let first := saved.locatePointApproximation mesh shellComponents ranges enclosingPoint
    let last := active.locatePointApproximation activeMesh activeComponents ranges enclosingPoint
    let mapped : {index : Fin active.flat.faceCount // index = activeComponents.root last.location.index} :=
      ⟨componentMap saved active ranges activeMesh activeComponents first.location.index,
        first.componentMap_eq last ranges⟩
    unless enclosingPoint.residual first.depth ≠ 0 ∧
        enclosingPoint.residual first.depth = localPoint.residual first.depth ∧
        mapped.val = activeComponents.root last.location.index do
      throw (IO.userError "The productive sphere graph crossing lost its original residual or component.")
    Purelib.System.IO.println "Both original sphere meshes locate the same nonrational graph crossing."
  else throw (IO.userError "The original sphere graph escaped the prepared domain.")
  let forward := componentMap saved active ranges activeMesh activeComponents origin.index
  let returned : { index : Fin saved.flat.faceCount // index = shellComponents.root origin.index } :=
    ⟨componentMap active saved ranges mesh shellComponents forward,
      componentMap_roundTrip ranges mesh activeMesh shellComponents activeComponents origin.index⟩
  unless activeComponents.root forward = forward ∧ returned.val = shellComponents.root origin.index do
    throw (IO.userError "The component map did not return to the retained original sphere root.")
  let requestedGap : Rational := 1 / 16
  let budget := ReturnBudget.forProjection saved active ranges requestedGap (by decide +kernel)
  let weights : Fin 3 → Rational := fun _ => 1 / 3
  let center := saved.liftFace origin.index weights (by decide +kernel) (by decide +kernel : sumFin weights = 1)
  let midpoint := saved.liftEdge origin.index 0 (1 / 2) (by decide +kernel) (by decide +kernel)
  let centerPoint := saved.linearPosition origin.index weights
  let edgePoint := saved.linearPosition origin.index (edgeWeights 0 (1 / 2))
  match Check.check (fun axis => spatialCoordinate centerPoint axis = spatialCoordinate edgePoint axis) with
  | .valid _ => throw (IO.userError "The original sphere face midpoint and center agree.")
  | .invalid axis distinct =>
    let separation := center.sampleSeparation midpoint ranges axis distinct
    let first := center.crossingSample separation.2.val.1
    let last := midpoint.crossingSample separation.2.val.2
    if ∀ axis : Fin 3, ratAbs (last.point axis - first.point axis) ≤ separation.1 then
      throw (IO.userError "Distinct lifted sphere samples missed their certified rational separation.")
  let originalPoint := PointApproximation.ofFaceLift center
  let selected := saved.locatePointApproximation mesh shellComponents ranges originalPoint
  let later := selected.depth + 2
  have enough : selected.depth ≤ later := Nat.le_add_right _ _
  let next := saved.locateNearFace (originalPoint.sample later) (originalPoint.inside later)
    (originalPoint.residual_eq later ▸ selected.residual_lt later enough)
  let root : {index : Fin saved.flat.faceCount // index = shellComponents.root selected.location.index} :=
    ⟨shellComponents.root next.index, (selected.component_eq later enough next).symm⟩
  unless root.val = shellComponents.root origin.index ∧
      originalPoint.residual later = equation.eval (originalPoint.sample later) do
    throw (IO.userError "The productive sphere point changed its original residual or stable component.")
  let activeLocation := active.locatePointApproximation activeMesh activeComponents ranges originalPoint
  let transported : {index : Fin active.flat.faceCount //
      index = activeComponents.root activeLocation.location.index} :=
    ⟨componentMap saved active ranges activeMesh activeComponents selected.location.index,
      selected.componentMap_eq activeLocation ranges⟩
  unless transported.val = activeComponents.root activeLocation.location.index do
    throw (IO.userError "The same productive sphere point selected different original and refined components.")
  let trip := budget.roundTrip mesh activeMesh center
  let firstPosition := saved.linearPosition origin.index weights
  let lastPosition := saved.linearPosition trip.returned.target.index trip.returned.target.coordinates.val
  unless ∀ axis : Fin 3,
      ratAbs (spatialCoordinate firstPosition axis - spatialCoordinate lastPosition axis) ≤ requestedGap do
    throw (IO.userError "The computed return exceeded the requested original coordinate error.")
  match roundTrip mesh refinedMesh origin 26 26 ranges ⟨value, value_eq⟩ with
  | .forwardUncovered _ _ =>
    throw (IO.userError "The forward crossing observation missed the refined sphere mesh clearance.")
  | .returnUncovered _ _ _ =>
    throw (IO.userError "The return crossing observation missed the original sphere mesh clearance.")
  | .segmentUncovered _ _ _ _ =>
    throw (IO.userError "The segment comparison missed the original sphere mesh clearance.")
  | .certified forward returned comparison =>
    let sourcePosition := saved.linearPosition origin.index origin.coordinates.val
    let targetPosition := refined.linearPosition forward.target.index forward.target.coordinates.val
    unless spatialCoordinate sourcePosition 0 ≠ spatialCoordinate targetPosition 0 do
      throw (IO.userError "The refined mesh returned the original linear coordinate at the selected observation.")
    unless returned.target.index = origin.index do
      throw (IO.userError "The round trip did not return to the original sphere mesh face.")
    unless ∀ axis : Fin 3, comparison.rates.get axis < 1 / 16 do
      throw (IO.userError "The paid return coordinate bound was not below one sixteenth.")
  discard <| reportPhase "component transport and return" started

/-- Check both independently prepared curvatures and their common Euler comparison. -/
private def checkRefinedCurvature (request : Request) (first : ClosedMesh input)
    (last : ClosedMesh activeRefinedInput) : IO Rational := do
  let started ← IO.monoMsNow
  let saved := first.prepared
  let mesh := first.mesh
  let active := last.prepared
  let activeMesh := last.mesh
  let quarter := QuarterPeriod.Quadrature.build 5
  let original := first.readCurvature quarter
  let .paid _ _ := original.checkEuler request
    | throw (IO.userError "The implicit mesh's signed curvature did not agree with its checked Euler count.")
  let started ← reportPhase "original mesh curvature" started
  let homotopyEuler ← TestPurelib.Geometry.ImplicitSphereTriangleTransfer.check saved active mesh activeMesh
  let refinedReading := last.readCurvature quarter
  TestPurelib.Geometry.ImplicitSphereGraphCoverage.checkNativeTags original refinedReading
  let _ ← TestPurelib.Geometry.ImplicitSphereProjectedEuler.checkIndependent saved mesh active activeMesh
    original refinedReading
  let .paid _ _ := refinedReading.checkEuler request
    | throw (IO.userError "The refined sphere's signed curvature did not agree with its checked Euler count.")
  have equal : original.mesh.euler = refinedReading.mesh.euler := by
    change (saved.readCurvature mesh 0 0 quarter).mesh.euler =
      (active.readCurvature activeMesh 0 0 quarter).mesh.euler
    rw [saved.readCurvature_mesh, active.readCurvature_mesh]
    exact homotopyEuler.down
  let firstAllowance := ratAbs (original.value - (original.mesh.euler : Rational))
  let lastAllowance := ratAbs (refinedReading.value - (refinedReading.mesh.euler : Rational))
  if paid : (firstAllowance + lastAllowance) ^ 2 < request.targetSq then
    have _comparison := curvature_gap_sq_paid_of_euler_eq equal
      (Basic.le_refl firstAllowance) (Basic.le_refl lastAllowance) request paid
    Purelib.System.IO.println "The two original signed sphere curvature readings meet the same squared-error request."
  else
    throw (IO.userError "The combined original sphere Euler allowances exceeded the comparison request.")
  discard <| reportPhase "refined mesh curvature" started
  return original.value

/-- Compare the original implicit reading with the independently checked curved reference. -/
private def checkMeshReference (request : Request) (reading : Rational)
    (readReference : IO { value : Rational // (value - 2) ^ 2 < request.targetSq }) : IO Unit := do
  let started ← IO.monoMsNow
  let reference ← readReference
  unless (reading - reference.val) ^ 2 < request.targetSq do
    throw (IO.userError "The implicit mesh's signed curvature did not agree with the curved-sphere reading.")
  discard <| reportPhase "curved reference comparison" started

/-- Compare the generated mesh with the retained curved reference at the same accuracy. -/
private def checkGeneratedCurvature (request : Request)
    (reference : { reading : Rational // (reading - 2) ^ 2 < request.targetSq }) : IO Unit := do
  let started ← IO.monoMsNow
  let generated ← computeGeneratedSphere request
  checkGeneratedSphereComparison request generated reference
  discard <| reportPhase "generated curvature comparison" started

/-- Run the local contraction and normal-cell checks. -/
private def checkLocalCurvature : IO Unit := do
  let started ← IO.monoMsNow
  TestPurelib.Geometry.ImplicitGaussContraction.check
  let started ← reportPhase "Gauss contraction" started
  TestPurelib.Geometry.ImplicitSphereNormalCell.check
  discard <| reportPhase "normal cell" started

/-- Check the complete implicit sphere fixture or one selected comparison. -/
public def main (args : List String) : IO Unit := do
  let request := Request.ofPositive 1 (by decide +kernel)
  match args with
  | [] =>
    withClosedMesh "original" 144 prepare fun first =>
      withClosedMesh "active" 200 (activeRefinedInput.prepare equation) fun last => do
        checkTransport first last
        let reading ← checkRefinedCurvature request first last
        let reference ← computeReferenceTotal request
        checkMeshReference request reading (pure reference)
        checkGeneratedCurvature request reference
        checkLocalCurvature
  | ["mesh-transport"] =>
    withClosedMesh "original" 144 prepare fun first =>
      withClosedMesh "active" 200 (activeRefinedInput.prepare equation) fun last =>
        checkTransport first last
  | ["mesh-curvature"] =>
    withClosedMesh "original" 144 prepare fun first =>
      withClosedMesh "active" 200 (activeRefinedInput.prepare equation) fun last =>
        discard <| checkRefinedCurvature request first last
  | ["mesh-reference"] =>
    withClosedMesh "original" 144 prepare fun first =>
      let reading := (first.readCurvature (QuarterPeriod.Quadrature.build 5)).value
      checkMeshReference request reading (computeReferenceTotal request)
  | ["generated-curvature"] => checkGeneratedCurvature request (← computeReferenceTotal request)
  | ["local-curvature"] => checkLocalCurvature
  | ["--graph-resample"] => TestPurelib.Geometry.ImplicitSphereGraphCoverage.checkIndependentNativeGrids
  | _ => throw (IO.userError
    ("Expected mesh-transport, mesh-curvature, mesh-reference, " ++
      "generated-curvature, local-curvature, --graph-resample, or no arguments."))
