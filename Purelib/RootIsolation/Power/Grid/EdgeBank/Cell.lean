module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Grid.EdgeBank
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Cycle
public import Purelib.RootIsolation.Power.Grid.LiftedVertices
public import Purelib.RootIsolation.Power.Mesh.Transport
public import Purelib.Polynomial.Geometry.Grid.CellBoundary
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
import Purelib.Polynomial.Geometry.ClearPath.ClearSegment
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Positive
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Sewing.PolygonSewing

open Purelib.Data.Gaussian

/-! Original cached grid-edge traces subdivide into the same retained
ordinary-cell exterior words. Each positive side keeps its actual entry,
endpoint frames, measured trace depth and selected owner matching. -/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Frame.Preparation
open Region.Budget (Mesh)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Topology.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Mesh
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Data.Rat
open Purelib.Topology.Surface.Sewing (SewingTree)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

/-- Read the same cached positive horizontal connection on either original cell side. -/
@[expose] def horizontal (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (top : Bool) :
    Connection frames ⟨cell.box.xLower, if top then cell.box.yUpper else cell.box.yLower⟩
      ⟨cell.box.xUpper, if top then cell.box.yUpper else cell.box.yLower⟩ :=
  bank.edge (CellBoundary.Cell.horizontalEdge cell member top)

/-- Read the same cached positive vertical connection on either original cell side. -/
@[expose] def vertical (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (right : Bool) :
    Connection frames ⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yLower⟩
      ⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yUpper⟩ :=
  bank.edge (CellBoundary.Cell.verticalEdge cell member right)

/-- Equal horizontal side coordinates select the same complete cached transport entry.

Both original cells query the same retained edge bank. Their exact endpoint
identities preserve the stored path, continuation rows and endpoint matching.
-/
theorem horizontal_entry_eq (bank : EdgeBank frames) (first last : ClearGrid.Cell polynomial ambient)
    (firstMember : first ∈ grid.cells) (lastMember : last ∈ grid.cells) (firstTop lastTop : Bool)
    (lower : first.box.xLower = last.box.xLower) (upper : first.box.xUpper = last.box.xUpper)
    (height : (if firstTop then first.box.yUpper else first.box.yLower) =
      (if lastTop then last.box.yUpper else last.box.yLower)) :
    (bank.horizontal first firstMember firstTop).entry = (bank.horizontal last lastMember lastTop).entry := by
  have sameKey :
      ((⟨first.box.xLower, if firstTop then first.box.yUpper else first.box.yLower⟩ : Basic.Canonical),
        (⟨first.box.xUpper, if firstTop then first.box.yUpper else first.box.yLower⟩ : Basic.Canonical)) =
      ((⟨last.box.xLower, if lastTop then last.box.yUpper else last.box.yLower⟩ : Basic.Canonical),
        (⟨last.box.xUpper, if lastTop then last.box.yUpper else last.box.yLower⟩ : Basic.Canonical)) :=
    congrArg₂ Prod.mk (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) lower height)
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) upper height)
  cases firstTop <;> cases lastTop <;> exact Entry.lookup_congr sameKey bank.entries _ _

/-- Equal vertical side coordinates select the same complete cached transport entry.

Both original cells retain the same exact side endpoints. Lookup reuses the
original path and matching, including all continuation and classification data.
-/
theorem vertical_entry_eq (bank : EdgeBank frames) (first last : ClearGrid.Cell polynomial ambient)
    (firstMember : first ∈ grid.cells) (lastMember : last ∈ grid.cells) (firstRight lastRight : Bool)
    (width : (if firstRight then first.box.xUpper else first.box.xLower) =
      (if lastRight then last.box.xUpper else last.box.xLower))
    (lower : first.box.yLower = last.box.yLower) (upper : first.box.yUpper = last.box.yUpper) :
    (bank.vertical first firstMember firstRight).entry = (bank.vertical last lastMember lastRight).entry := by
  have sameKey :
      ((⟨if firstRight then first.box.xUpper else first.box.xLower, first.box.yLower⟩ : Basic.Canonical),
        (⟨if firstRight then first.box.xUpper else first.box.xLower, first.box.yUpper⟩ : Basic.Canonical)) =
      ((⟨if lastRight then last.box.xUpper else last.box.xLower, last.box.yLower⟩ : Basic.Canonical),
        (⟨if lastRight then last.box.xUpper else last.box.xLower, last.box.yUpper⟩ : Basic.Canonical)) :=
    congrArg₂ Prod.mk (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) width lower)
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) width upper)
  cases firstRight <;> cases lastRight <;> exact Entry.lookup_congr sameKey bank.entries _ _

/-- Equal horizontal sides retain the same complete cached endpoint bijection. -/
theorem horizontal_matching_eq (bank : EdgeBank frames) (first last : ClearGrid.Cell polynomial ambient)
    (firstMember : first ∈ grid.cells) (lastMember : last ∈ grid.cells) (firstTop lastTop : Bool)
    (lower : first.box.xLower = last.box.xLower) (upper : first.box.xUpper = last.box.xUpper)
    (height : (if firstTop then first.box.yUpper else first.box.yLower) =
      (if lastTop then last.box.yUpper else last.box.yLower)) :
    (bank.horizontal first firstMember firstTop).matching = (bank.horizontal last lastMember lastTop).matching := by
  have same := bank.horizontal_entry_eq first last firstMember lastMember firstTop lastTop lower upper height
  cases firstTop <;> cases lastTop <;> exact congrArg Entry.matching same

/-- Equal vertical sides retain the same complete cached endpoint bijection. -/
theorem vertical_matching_eq (bank : EdgeBank frames) (first last : ClearGrid.Cell polynomial ambient)
    (firstMember : first ∈ grid.cells) (lastMember : last ∈ grid.cells) (firstRight lastRight : Bool)
    (width : (if firstRight then first.box.xUpper else first.box.xLower) =
      (if lastRight then last.box.xUpper else last.box.xLower))
    (lower : first.box.yLower = last.box.yLower) (upper : first.box.yUpper = last.box.yUpper) :
    (bank.vertical first firstMember firstRight).matching = (bank.vertical last lastMember lastRight).matching := by
  have same := bank.vertical_entry_eq first last firstMember lastMember firstRight lastRight width lower upper
  cases firstRight <;> cases lastRight <;> exact congrArg Entry.matching same

/-- The retained horizontal entry keeps the original requested side's exact positive endpoint key. -/
private theorem horizontal_key (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (top : Bool) :
    (bank.horizontal cell member top).entry.key =
      (⟨cell.box.xLower, if top then cell.box.yUpper else cell.box.yLower⟩,
        ⟨cell.box.xUpper, if top then cell.box.yUpper else cell.box.yLower⟩) := by
  cases top <;> exact (Entry.lookup _ bank.entries _).property

/-- The retained vertical entry keeps the original requested side's exact positive endpoint key. -/
private theorem vertical_key (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (right : Bool) :
    (bank.vertical cell member right).entry.key =
      (⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yLower⟩,
        ⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yUpper⟩) := by
  cases right <;> exact (Entry.lookup _ bank.entries _).property

/-- The actual cached horizontal trace refines to the complete side word at any larger retained depth. -/
theorem horizontal_refinedEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (top : Bool) (depth : Nat)
    (paid : (bank.horizontal cell member top).entry.transport.binaryDepth ≤ depth) :
    (Segment.Budget.Trace.refinedEdges
      (segment := (bank.horizontal cell member top).entry.edge.segment)
      (bank.horizontal cell member top).entry.transport.transport.trace)
        (depth - (bank.horizontal cell member top).entry.transport.binaryDepth) =
      PreparedBoxBoundary.horizontalEdges depth cell.box.xLower cell.box.xUpper
        (if top then cell.box.yUpper else cell.box.yLower) := by
  let entry := (bank.horizontal cell member top).entry
  have word : (Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) (depth - entry.transport.binaryDepth) =
      entry.edge.segment.dyadicEdges depth Segment.Budget.startParameter Segment.Budget.finishParameter := by
    have retained := bank.edge_entry_mem (CellBoundary.Cell.horizontalEdge cell member top)
    have shape : (Segment.Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) =
        Subdivision.dyadicEdges entry.transport.binaryDepth Segment.Budget.startParameter
          Segment.Budget.finishParameter := by
      cases same
      exact ofFrames_parameterEdges frames atLeastTwo entry retained
    have refined := Segment.Budget.Trace.refinedEdges_eq (segment := entry.edge.segment) entry.transport.transport.trace
      entry.transport.binaryDepth (depth - entry.transport.binaryDepth) Segment.Budget.finishParameter shape
    rewrite [Nat.add_sub_of_le paid] at refined
    exact refined
  have first := congrArg Prod.fst (horizontal_key bank cell member top)
  have last := congrArg Prod.snd (horizontal_key bank cell member top)
  change entry.start = _ at first
  change entry.finish = _ at last
  have level : entry.start.im = entry.finish.im :=
    (congrArg Basic.Canonical.im first).trans (congrArg Basic.Canonical.im last).symm
  have geometry := entry.edge.segment.dyadicEdges_horizontal level depth
    Segment.Budget.startParameter Segment.Budget.finishParameter
  change entry.edge.segment.dyadicEdges depth Segment.Budget.startParameter Segment.Budget.finishParameter =
    PreparedBoxBoundary.horizontalEdges depth (entry.edge.segment.pointAt 0).re
      (entry.edge.segment.pointAt 1).re entry.start.im at geometry
  have firstRe := congrArg Basic.Canonical.re first
  have lastRe := congrArg Basic.Canonical.re last
  have height := congrArg Basic.Canonical.im first
  rewrite [entry.edge.segment.pointAt_zero, entry.edge.segment.pointAt_one, firstRe, lastRe, height] at geometry
  exact word.trans geometry

/-- The actual cached vertical trace refines to the complete side word at any larger retained depth. -/
theorem vertical_refinedEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (right : Bool) (depth : Nat)
    (paid : (bank.vertical cell member right).entry.transport.binaryDepth ≤ depth) :
    (Segment.Budget.Trace.refinedEdges
      (segment := (bank.vertical cell member right).entry.edge.segment)
      (bank.vertical cell member right).entry.transport.transport.trace)
        (depth - (bank.vertical cell member right).entry.transport.binaryDepth) =
      PreparedBoxBoundary.verticalEdges depth (if right then cell.box.xUpper else cell.box.xLower)
        cell.box.yLower cell.box.yUpper := by
  let entry := (bank.vertical cell member right).entry
  have word : (Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) (depth - entry.transport.binaryDepth) =
      entry.edge.segment.dyadicEdges depth Segment.Budget.startParameter Segment.Budget.finishParameter := by
    have retained := bank.edge_entry_mem (CellBoundary.Cell.verticalEdge cell member right)
    have shape : (Segment.Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) =
        Subdivision.dyadicEdges entry.transport.binaryDepth Segment.Budget.startParameter
          Segment.Budget.finishParameter := by
      cases same
      exact ofFrames_parameterEdges frames atLeastTwo entry retained
    have refined := Segment.Budget.Trace.refinedEdges_eq (segment := entry.edge.segment) entry.transport.transport.trace
      entry.transport.binaryDepth (depth - entry.transport.binaryDepth) Segment.Budget.finishParameter shape
    rewrite [Nat.add_sub_of_le paid] at refined
    exact refined
  have first := congrArg Prod.fst (vertical_key bank cell member right)
  have last := congrArg Prod.snd (vertical_key bank cell member right)
  change entry.start = _ at first
  change entry.finish = _ at last
  have level : entry.start.re = entry.finish.re :=
    (congrArg Basic.Canonical.re first).trans (congrArg Basic.Canonical.re last).symm
  have geometry := entry.edge.segment.dyadicEdges_vertical level depth
    Segment.Budget.startParameter Segment.Budget.finishParameter
  change entry.edge.segment.dyadicEdges depth Segment.Budget.startParameter Segment.Budget.finishParameter =
    PreparedBoxBoundary.verticalEdges depth entry.start.re (entry.edge.segment.pointAt 0).im
      (entry.edge.segment.pointAt 1).im at geometry
  have firstIm := congrArg Basic.Canonical.im first
  have lastIm := congrArg Basic.Canonical.im last
  have horizontal := congrArg Basic.Canonical.re first
  rewrite [entry.edge.segment.pointAt_zero, entry.edge.segment.pointAt_one, firstIm, lastIm, horizontal] at geometry
  exact word.trans geometry

/-- Every geometrically refined cached horizontal side is supported by the actual cell bank at its retained depth. -/
theorem horizontal_supported (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (moves : Mesh.EdgeBank mesh) (top : Bool)
    (paid : (bank.horizontal cell member top).entry.transport.binaryDepth ≤ budget.depth)
    {edge : PreparedBoxBoundary.Edge}
    (included : edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := (bank.horizontal cell member top).entry.edge.segment)
      (bank.horizontal cell member top).entry.transport.transport.trace)
      (budget.depth - (bank.horizontal cell member top).entry.transport.binaryDepth)) :
    ∃ entry ∈ moves.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rewrite [horizontal_refinedEdges frames atLeastTwo bank same cell member top budget.depth paid] at included
  exact moves.horizontal_supported_of_leaf 0 budget.depth (Nat.zero_add _).symm List.mem_cons_self top included

/-- Every geometrically refined cached vertical side is supported by the actual cell bank at its retained depth. -/
theorem vertical_supported (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (moves : Mesh.EdgeBank mesh) (right : Bool)
    (paid : (bank.vertical cell member right).entry.transport.binaryDepth ≤ budget.depth)
    {edge : PreparedBoxBoundary.Edge}
    (included : edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := (bank.vertical cell member right).entry.edge.segment)
      (bank.vertical cell member right).entry.transport.transport.trace)
      (budget.depth - (bank.vertical cell member right).entry.transport.binaryDepth)) :
    ∃ entry ∈ moves.entries, entry.key = edge ∨ entry.key.swap = edge := by
  rewrite [vertical_refinedEdges frames atLeastTwo bank same cell member right budget.depth paid] at included
  exact moves.vertical_supported_of_leaf 0 budget.depth (Nat.zero_add _).symm List.mem_cons_self right included

/-- A supported stored entry retains its original endpoint labels through exact coordinate identifications. -/
private theorem along_entry_comparison
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    (moves : Mesh.EdgeBank mesh) (entry : Entry frames) (extra : Nat)
    (supported : ∀ edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) extra,
      ∃ retained ∈ moves.entries, retained.key = edge ∨ retained.key.swap = edge)
    {first last : Basic.Canonical} (firstEq : entry.start = first) (lastEq : entry.finish = last)
    (firstGrid : FromStates.ContainsVertex grid first) (lastGrid : FromStates.ContainsVertex grid last)
    (firstMember : first ∈ mesh.vertices.coordinates) (lastMember : last ∈ mesh.vertices.coordinates)
    (source : Comparison (frames.rootFrame first firstGrid) (mesh.vertices.cachedAt first firstMember).2.frame)
    (target : Comparison (frames.rootFrame last lastGrid) (mesh.vertices.cachedAt last lastMember).2.frame)
    (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => Mesh.EdgeBank.lookup edge.1 edge.2 moves.entries)
      ((Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) extra)).forward (source.target sheet) =
        target.target (entry.transport.matching.forward sheet) := by
  have firstPoint := entry.edge.segment.pointAt_zero.trans firstEq
  have lastPoint := entry.edge.segment.pointAt_one.trans lastEq
  have sampledFirst : entry.edge.segment.pointAt 0 ∈ mesh.vertices.coordinates := firstPoint.symm ▸ firstMember
  have sampledLast : entry.edge.segment.pointAt 1 ∈ mesh.vertices.coordinates := lastPoint.symm ▸ lastMember
  let sampledSource : Comparison (frames.initialFrame entry.edge).2.val
      (mesh.vertices.cachedAt (entry.edge.segment.pointAt 0) sampledFirst).2.frame :=
    Comparison.ofFrames (frames.initialFrame entry.edge).2.val
      (mesh.vertices.cachedAt (entry.edge.segment.pointAt 0) sampledFirst).2.frame
  let sampledTarget : Comparison (frames.finalFrame entry.edge).2.val
      (mesh.vertices.cachedAt (entry.edge.segment.pointAt 1) sampledLast).2.frame :=
    Comparison.ofFrames (frames.finalFrame entry.edge).2.val
      (mesh.vertices.cachedAt (entry.edge.segment.pointAt 1) sampledLast).2.frame
  have sourceSame : source.target sheet = sampledSource.target sheet := by
    have agreement := sampledSource.equivalent sheet
    have originalName := (frames.initialFrame_name entry.edge sheet).trans
      (frames.rootFrame_name_congr firstEq entry.edge.vertices.1 firstGrid sheet)
    have cellName := mesh.vertices.cachedAt_name_congr firstPoint sampledFirst firstMember (sampledSource.target sheet)
    have transported := Eq.ndrec (motive := fun name => NamedEquivalent
        (((frames.rootFrame first firstGrid).owners sheet).value (frames.nonzero first firstGrid)).name name)
      (Eq.ndrec (motive := fun name => NamedEquivalent name
        ((((mesh.vertices.cachedAt (entry.edge.segment.pointAt 0) sampledFirst).2.frame.owners
          (sampledSource.target sheet)).value
          (mesh.vertices.cachedAt (entry.edge.segment.pointAt 0) sampledFirst).2.original.1).name))
        agreement originalName) cellName
    exact (mesh.vertices.cachedAt first firstMember).2.frame.distinguish _ _
      ((source.equivalent sheet).symm.trans transported)
  have targetSame (index : Fin degree.value) : sampledTarget.target index = target.target index := by
    have agreement := sampledTarget.equivalent index
    have originalName := (frames.finalFrame_name entry.edge index).trans
      (frames.rootFrame_name_congr lastEq entry.edge.vertices.2 lastGrid index)
    have cellName := mesh.vertices.cachedAt_name_congr lastPoint sampledLast lastMember (sampledTarget.target index)
    have transported := Eq.ndrec (motive := fun name => NamedEquivalent
        (((frames.rootFrame last lastGrid).owners index).value (frames.nonzero last lastGrid)).name name)
      (Eq.ndrec (motive := fun name => NamedEquivalent name
        ((((mesh.vertices.cachedAt (entry.edge.segment.pointAt 1) sampledLast).2.frame.owners
          (sampledTarget.target index)).value
          (mesh.vertices.cachedAt (entry.edge.segment.pointAt 1) sampledLast).2.original.1).name))
        agreement originalName) cellName
    exact (mesh.vertices.cachedAt last lastMember).2.frame.distinguish _ _
      (transported.symm.trans (target.equivalent index))
  have whole := moves.along_transport_comparison entry.edge.withinAmbient extra entry.transport.transport supported
    sampledFirst sampledLast sampledSource sampledTarget sheet
  exact (congrArg (Fin.Bijection.along (fun edge => Mesh.EdgeBank.lookup edge.1 edge.2 moves.entries)
    ((Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) extra)).forward sourceSame).trans
    (whole.trans (targetSame (entry.transport.matching.forward sheet)))

/-- The original positive horizontal matching agrees with the complete cell-side transport through endpoint frames. -/
theorem horizontal_comparison (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (moves : Mesh.EdgeBank mesh) (top : Bool)
    (paid : (bank.horizontal cell member top).entry.transport.binaryDepth ≤ budget.depth)
    (firstMember : (⟨cell.box.xLower, if top then cell.box.yUpper else cell.box.yLower⟩ : Basic.Canonical)
      ∈ mesh.vertices.coordinates)
    (lastMember : (⟨cell.box.xUpper, if top then cell.box.yUpper else cell.box.yLower⟩ : Basic.Canonical)
      ∈ mesh.vertices.coordinates)
    (source : Comparison (frames.rootFrame _ (CellBoundary.Cell.horizontalEdge cell member top).vertices.1)
      (mesh.vertices.cachedAt _ firstMember).2.frame)
    (target : Comparison (frames.rootFrame _ (CellBoundary.Cell.horizontalEdge cell member top).vertices.2)
      (mesh.vertices.cachedAt _ lastMember).2.frame) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision moves.horizontal budget.depth cell.box.xLower cell.box.xUpper
      (if top then cell.box.yUpper else cell.box.yLower)).forward (source.target sheet) =
        target.target ((bank.horizontal cell member top).matching.forward sheet) := by
  let entry := (bank.horizontal cell member top).entry
  have keys := bank.horizontal_key cell member top
  have whole := along_entry_comparison moves entry (budget.depth - entry.transport.binaryDepth)
    (fun _ included => horizontal_supported frames atLeastTwo bank same cell member budget mesh moves top paid included)
    (congrArg Prod.fst keys) (congrArg Prod.snd keys)
    (CellBoundary.Cell.horizontalEdge cell member top).vertices.1
    (CellBoundary.Cell.horizontalEdge cell member top).vertices.2 firstMember lastMember source target sheet
  have word := horizontal_refinedEdges frames atLeastTwo bank same cell member top budget.depth paid
  change (Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) (budget.depth - entry.transport.binaryDepth) = _ at word
  rewrite [word] at whole
  have side := moves.along_horizontal
    budget.depth cell.box.xLower cell.box.xUpper (if top then cell.box.yUpper else cell.box.yLower)
    (source.target sheet)
  have matching : (bank.horizontal cell member top).matching.forward sheet =
      entry.transport.matching.forward sheet := by
    have retained := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
      entry.matching_eq
    cases top <;> exact retained
  exact side.symm.trans (whole.trans (congrArg target.target matching.symm))

/-- The original positive vertical matching agrees with the complete cell-side transport through endpoint frames. -/
theorem vertical_comparison (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : EdgeBank frames) (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (moves : Mesh.EdgeBank mesh) (right : Bool)
    (paid : (bank.vertical cell member right).entry.transport.binaryDepth ≤ budget.depth)
    (firstMember : (⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yLower⟩ : Basic.Canonical)
      ∈ mesh.vertices.coordinates)
    (lastMember : (⟨if right then cell.box.xUpper else cell.box.xLower, cell.box.yUpper⟩ : Basic.Canonical)
      ∈ mesh.vertices.coordinates)
    (source : Comparison (frames.rootFrame _ (CellBoundary.Cell.verticalEdge cell member right).vertices.1)
      (mesh.vertices.cachedAt _ firstMember).2.frame)
    (target : Comparison (frames.rootFrame _ (CellBoundary.Cell.verticalEdge cell member right).vertices.2)
      (mesh.vertices.cachedAt _ lastMember).2.frame) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision moves.vertical budget.depth (if right then cell.box.xUpper else cell.box.xLower)
      cell.box.yLower cell.box.yUpper).forward (source.target sheet) =
        target.target ((bank.vertical cell member right).matching.forward sheet) := by
  let entry := (bank.vertical cell member right).entry
  have keys := bank.vertical_key cell member right
  have whole := along_entry_comparison moves entry (budget.depth - entry.transport.binaryDepth)
    (fun _ included => vertical_supported frames atLeastTwo bank same cell member budget mesh moves right paid included)
    (congrArg Prod.fst keys) (congrArg Prod.snd keys)
    (CellBoundary.Cell.verticalEdge cell member right).vertices.1
    (CellBoundary.Cell.verticalEdge cell member right).vertices.2 firstMember lastMember source target sheet
  have word := vertical_refinedEdges frames atLeastTwo bank same cell member right budget.depth paid
  change (Segment.Budget.Trace.refinedEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) (budget.depth - entry.transport.binaryDepth) = _ at word
  rewrite [word] at whole
  have side := moves.along_vertical
    budget.depth (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper
    (source.target sheet)
  have matching : (bank.vertical cell member right).matching.forward sheet =
      entry.transport.matching.forward sheet := by
    have retained := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
      entry.matching_eq
    cases right <;> exact retained
  exact side.symm.trans (whole.trans (congrArg target.target matching.symm))

/-- Compose the original cell's four cached grid-edge matchings in counterclockwise boundary order. -/
def boundary (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient) (member : cell ∈ grid.cells) :
    Fin.Bijection degree.value degree.value :=
  Fin.Bijection.comp (bank.vertical cell member false).matching.reverse
    (Fin.Bijection.comp (bank.horizontal cell member true).matching.reverse
      (Fin.Bijection.comp (bank.vertical cell member true).matching (bank.horizontal cell member false).matching))

/-- The original inverse boundary applies the same cached sides in inward traversal order. -/
theorem boundary_backward (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (sheet : Fin degree.value) :
    (bank.boundary cell member).backward sheet =
      (bank.horizontal cell member false).matching.backward
        ((bank.vertical cell member true).matching.backward
          ((bank.horizontal cell member true).matching.forward
            ((bank.vertical cell member false).matching.forward sheet))) := by
  rfl

/-- The original four-edge boundary walk reads the same complete cached counterclockwise matching. -/
theorem boundary_along (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (sheet : Fin degree.value) :
    (bank.along (CellBoundary.Cell.boundaryWalk cell member)).forward sheet =
      (bank.boundary cell member).forward sheet := by rfl

/-- Construct the first returned sampled root polygon over the original cell's counterclockwise boundary.

The original four-edge boundary supplies nonemptiness. Its same cached
boundary matching constructs the first-return orbit and all saved samples;
no return, single-cycle or analytic success certificate is supplied.
-/
def boundaryCycle (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (sheet : Fin degree.value) :
    Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet :=
  let loop := CellBoundary.Cell.boundaryWalk cell member
  have positive : 0 < loop.edgeCount :=
    (CellBoundary.Cell.boundaryWalk_edgeCount cell member).symm ▸ Nat.succ_pos 3
  let matching := bank.boundary cell member
  Lift.Cycle.ofMatching bank loop positive matching (fun label => (bank.boundary_along cell member label).symm) sheet

/-- The constructed cell cycle retains the original complete cached boundary matching. -/
theorem boundaryCycle_matching (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (sheet : Fin degree.value) :
    (bank.boundaryCycle cell member sheet).matching = bank.boundary cell member :=
  Lift.Cycle.ofMatching_matching bank (CellBoundary.Cell.boundaryWalk cell member) _
    (bank.boundary cell member) _ sheet

/-- A winding-one original cell constructs a single cycle of its same cached counterclockwise sheet matching. -/
theorem boundary_singleCycle (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells)
    (winding : Winding.Box.Basic.quadrupledBoxWinding polynomial cell.box = 4) :
    Fin.Bijection.IsSingleCycle (bank.boundary cell member) :=
  (bank.singleCycle_of_winding_one (CellBoundary.Cell.boundaryWalk cell member)
    ((CellBoundary.Cell.boundaryWalk_edgeCount cell member).symm ▸ Nat.succ_pos 3)
    ((CellBoundary.Cell.boundaryWalk_winding cell member).trans winding)).of_same
      (fun sheet => bank.boundary_along cell member sheet)

/-- The original grid-cell quadrilateral above one starting sheet, using its same cached boundary transports.

The first corner keeps the original sheet. Bottom and right transports
give the next two labels; the inverse top transport gives the fourth.
Every bounded vertex belongs to the same original coordinate bank.
-/
@[expose] def quadrilateral (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    IndexedQuadrilateral (vertices.liftedCount degree) :=
  let lowerRight := (bank.horizontal cell member false).matching.forward sheet
  let upperRight := (bank.vertical cell member true).matching.forward lowerRight
  let upperLeft := (bank.horizontal cell member true).matching.backward upperRight
  ⟨vertices.liftedIndex degree cell.box.anchor (cell.anchor_mem member) sheet,
    vertices.liftedIndex degree ⟨cell.box.xUpper, cell.box.yLower⟩ (cell.corner_mem member true false) lowerRight,
    vertices.liftedIndex degree ⟨cell.box.xUpper, cell.box.yUpper⟩ (cell.corner_mem member true true) upperRight,
    vertices.liftedIndex degree ⟨cell.box.xLower, cell.box.yUpper⟩ (cell.corner_mem member false true) upperLeft⟩

/-- The retained lifted quadrilateral reads the four exact coordinates of its same original grid cell. -/
theorem quadrilateral_coordinates (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).first = cell.box.anchor ∧
      vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).second =
        (⟨cell.box.xUpper, cell.box.yLower⟩ : Basic.Canonical) ∧
      vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).third =
        (⟨cell.box.xUpper, cell.box.yUpper⟩ : Basic.Canonical) ∧
      vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).fourth =
        (⟨cell.box.xLower, cell.box.yUpper⟩ : Basic.Canonical) := by
  unfold quadrilateral
  exact ⟨vertices.liftedCoordinate_index degree _ (cell.anchor_mem member) _,
    vertices.liftedCoordinate_index degree _ (cell.corner_mem member true false) _,
    vertices.liftedCoordinate_index degree _ (cell.corner_mem member true true) _,
    vertices.liftedCoordinate_index degree _ (cell.corner_mem member false true) _⟩

/-- The lifted quadrilateral retains the original starting label and actual cached transported corner labels. -/
theorem quadrilateral_sheets (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    vertices.liftedSheet degree (bank.quadrilateral cell member vertices sheet).first = sheet ∧
      vertices.liftedSheet degree (bank.quadrilateral cell member vertices sheet).second =
        (bank.horizontal cell member false).matching.forward sheet ∧
      vertices.liftedSheet degree (bank.quadrilateral cell member vertices sheet).third =
        (bank.vertical cell member true).matching.forward ((bank.horizontal cell member false).matching.forward sheet) ∧
      vertices.liftedSheet degree (bank.quadrilateral cell member vertices sheet).fourth =
        (bank.horizontal cell member true).matching.backward
          ((bank.vertical cell member true).matching.forward
            ((bank.horizontal cell member false).matching.forward sheet)) := by
  unfold quadrilateral
  exact ⟨vertices.liftedSheet_index degree _ (cell.anchor_mem member) _,
    vertices.liftedSheet_index degree _ (cell.corner_mem member true false) _,
    vertices.liftedSheet_index degree _ (cell.corner_mem member true true) _,
    vertices.liftedSheet_index degree _ (cell.corner_mem member false true) _⟩

/-- Different original sheets retain different lifted vertices at all four corresponding cell corners. -/
theorem quadrilateral_distinct (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) {first last : Fin degree.value}
    (different : first ≠ last) :
    (bank.quadrilateral cell member vertices first).first ≠ (bank.quadrilateral cell member vertices last).first ∧
      (bank.quadrilateral cell member vertices first).second ≠ (bank.quadrilateral cell member vertices last).second ∧
      (bank.quadrilateral cell member vertices first).third ≠ (bank.quadrilateral cell member vertices last).third ∧
      (bank.quadrilateral cell member vertices first).fourth ≠
        (bank.quadrilateral cell member vertices last).fourth := by
  have firstLabels := bank.quadrilateral_sheets cell member vertices first
  have lastLabels := bank.quadrilateral_sheets cell member vertices last
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro same
    exact different (firstLabels.1.symm.trans ((congrArg (vertices.liftedSheet degree) same).trans lastLabels.1))
  · intro same
    apply different
    apply (bank.horizontal cell member false).matching.forward_injective
    exact firstLabels.2.1.symm.trans ((congrArg (vertices.liftedSheet degree) same).trans lastLabels.2.1)
  · intro same
    apply different
    apply (bank.horizontal cell member false).matching.forward_injective
    apply (bank.vertical cell member true).matching.forward_injective
    exact firstLabels.2.2.1.symm.trans ((congrArg (vertices.liftedSheet degree) same).trans lastLabels.2.2.1)
  · intro same
    apply different
    apply (bank.horizontal cell member false).matching.forward_injective
    apply (bank.vertical cell member true).matching.forward_injective
    apply (bank.horizontal cell member true).matching.reverse.forward_injective
    exact firstLabels.2.2.2.symm.trans ((congrArg (vertices.liftedSheet degree) same).trans lastLabels.2.2.2)

/-- The first lifted triangle has half the exact content of its original grid cell. -/
theorem quadrilateral_firstTriangle_area (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    coordinateTriangleArea
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).first)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).second)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).third) =
        Rational.Box.Content.boxContent cell.box / 2 := by
  have coordinates := bank.quadrilateral_coordinates cell member vertices sheet
  rewrite [coordinates.1, coordinates.2.1, coordinates.2.2.1]
  exact PreparedBoxTriangulation.lowerTriangle_area cell.box

/-- The second lifted triangle has half the exact content of its original grid cell. -/
theorem quadrilateral_secondTriangle_area (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    coordinateTriangleArea
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).first)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).third)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).fourth) =
        Rational.Box.Content.boxContent cell.box / 2 := by
  have coordinates := bank.quadrilateral_coordinates cell member vertices sheet
  rewrite [coordinates.1, coordinates.2.2.1, coordinates.2.2.2]
  exact PreparedBoxTriangulation.upperTriangle_area cell.box

/-- Both actual lifted triangles have strictly positive coordinate area. -/
theorem quadrilateral_triangles_positive (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    0 < coordinateTriangleArea
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).first)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).second)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).third) ∧
    0 < coordinateTriangleArea
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).first)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).third)
      (vertices.liftedCoordinate degree (bank.quadrilateral cell member vertices sheet).fourth) := by
  have positive := Fraction.Order.Field.div_pos_direct
    (Rational.Box.Content.boxContent_pos_of_proper cell.box_proper) (by decide : (0 : Fraction.Rational) < 2)
  exact ⟨(bank.quadrilateral_firstTriangle_area cell member vertices sheet).symm ▸ positive,
    (bank.quadrilateral_secondTriangle_area cell member vertices sheet).symm ▸ positive⟩

/-- Sew the actual lifted grid quadrilateral's original two triangles along their same opposite diagonal.

The finite cut patch retains both original face indices, the exact selected
diagonal occurrences and all four indexed exterior sides. Its vertices
belong to the original shared grid bank.
-/
@[expose] def quadrilateralPatch (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    SewingTree.SewnPatch (bank.quadrilateral cell member vertices sheet).face :=
  SewingTree.SewnPatch.quadrilateral (bank.quadrilateral cell member vertices sheet) 0 1 rfl rfl

/-- The lifted cell patch keeps its exact original indexed quadrilateral perimeter. -/
theorem quadrilateralPatch_boundary (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    (bank.quadrilateralPatch cell member vertices sheet).boundary =
      (bank.quadrilateral cell member vertices sheet).boundary := rfl

/-- Vertically adjoining grid quadrilaterals retain opposite indexed edges on their same cached side.

The upper cell starts at the lower cell's transported upper-left label.
Exact side lookup retains the same original endpoint bijection, whose
inverse law identifies both original lifted corner indices.
-/
theorem top_bottom_opposite (bank : EdgeBank frames) (lowerCell upperCell : ClearGrid.Cell polynomial ambient)
    (lowerMember : lowerCell ∈ grid.cells) (upperMember : upperCell ∈ grid.cells)
    (left : lowerCell.box.xLower = upperCell.box.xLower)
    (right : lowerCell.box.xUpper = upperCell.box.xUpper)
    (height : lowerCell.box.yUpper = upperCell.box.yLower) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    let lowerQuad := bank.quadrilateral lowerCell lowerMember vertices sheet
    let upperQuad := bank.quadrilateral upperCell upperMember vertices
      ((bank.horizontal lowerCell lowerMember true).matching.backward
        ((bank.vertical lowerCell lowerMember true).matching.forward
          ((bank.horizontal lowerCell lowerMember false).matching.forward sheet)))
    (⟨upperQuad.first, upperQuad.second⟩ : OrientedEdge (vertices.liftedCount degree)) =
      (⟨lowerQuad.third, lowerQuad.fourth⟩ : OrientedEdge (vertices.liftedCount degree)).reverse := by
  have shared := bank.horizontal_matching_eq lowerCell upperCell lowerMember upperMember true false left right height
  dsimp only
  unfold quadrilateral
  apply EdgeCancellation.edge_eq_of_endpoints
  · exact vertices.liftedIndex_congr degree
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) left.symm height.symm)
      (upperCell.anchor_mem upperMember) (lowerCell.corner_mem lowerMember false true) rfl
  · apply vertices.liftedIndex_congr degree
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) right.symm height.symm)
      (upperCell.corner_mem upperMember true false) (lowerCell.corner_mem lowerMember true true)
    rewrite [← shared]
    exact (bank.horizontal lowerCell lowerMember true).matching.forward_backward _

/-- Sew vertically adjoining lifted grid quadrilaterals along their original shared side.

The upper lift starts at the lower lift's actual upper-left label. The
same cached side supplies the opposite indexed edge identity internally;
the checked cut assembly retains four faces, three seams and six exterior sides.
-/
@[expose] def sewAbove (bank : EdgeBank frames) (lowerCell upperCell : ClearGrid.Cell polynomial ambient)
    (lowerMember : lowerCell ∈ grid.cells) (upperMember : upperCell ∈ grid.cells)
    (left : lowerCell.box.xLower = upperCell.box.xLower)
    (right : lowerCell.box.xUpper = upperCell.box.xUpper)
    (height : lowerCell.box.yUpper = upperCell.box.yLower) (vertices : VertexBank grid) (sheet : Fin degree.value) :
    SewingTree.SewnPatch ((bank.quadrilateral lowerCell lowerMember vertices sheet).pairedFaces
      (bank.quadrilateral upperCell upperMember vertices
        ((bank.horizontal lowerCell lowerMember true).matching.backward
          ((bank.vertical lowerCell lowerMember true).matching.forward
            ((bank.horizontal lowerCell lowerMember false).matching.forward sheet))))) :=
  let lowerQuad := bank.quadrilateral lowerCell lowerMember vertices sheet
  let upperQuad := bank.quadrilateral upperCell upperMember vertices
    ((bank.horizontal lowerCell lowerMember true).matching.backward
      ((bank.vertical lowerCell lowerMember true).matching.forward
        ((bank.horizontal lowerCell lowerMember false).matching.forward sheet)))
  let lowerSplit : BoundarySplit lowerQuad.boundary :=
    { before := [⟨lowerQuad.first, lowerQuad.second⟩, ⟨lowerQuad.second, lowerQuad.third⟩]
      edge := ⟨lowerQuad.third, lowerQuad.fourth⟩
      after := [⟨lowerQuad.fourth, lowerQuad.first⟩]
      equation := rfl }
  let upperSplit : BoundarySplit upperQuad.boundary :=
    { before := []
      edge := ⟨upperQuad.first, upperQuad.second⟩
      after := [⟨upperQuad.second, upperQuad.third⟩, ⟨upperQuad.third, upperQuad.fourth⟩,
        ⟨upperQuad.fourth, upperQuad.first⟩]
      equation := rfl }
  SewingTree.SewnPatch.quadrilaterals lowerQuad upperQuad lowerSplit upperSplit
    (bank.top_bottom_opposite lowerCell upperCell lowerMember upperMember left right height vertices sheet)

section

variable {cell : ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}

/-- A comparison of the original grid frame and actual prepared cell frame at one selected original corner. -/
@[expose] def CornerComparison (frames : FrameBank grid degree) (member : cell ∈ grid.cells)
    {budget : Region.Budget cell clearance degree} (mesh : Mesh budget) (right top : Bool) : Type 1 :=
  Comparison (frames.rootFrame
    ⟨if right then cell.box.xUpper else cell.box.xLower, if top then cell.box.yUpper else cell.box.yLower⟩
    (cell.corner_mem member right top))
    (mesh.vertices.cachedAt
      ⟨if right then cell.box.xUpper else cell.box.xLower, if top then cell.box.yUpper else cell.box.yLower⟩
      (mesh.vertices.corner_mem right top)).2.frame

set_option genInjectivity false in
/-- One actual common-depth cell refinement and its four original grid-to-cell transport comparisons.

The original bank, cell budget and input mesh remain parameters. The
retained floor is computed from the four actual cached traces, and the
refined mesh preserves the original fibres. Four materialized corner
classifications compare every complete exterior side's actual action.
-/
structure CellComparison (bank : EdgeBank frames) (member : cell ∈ grid.cells)
    (budget : Region.Budget cell clearance degree) (original : Mesh budget) : Type 1 where
  /-- The common requested floor retained from the same four original cached grid traces. -/
  floor : Nat
  /-- The same actual cache-preserving refinement of the original lifted cell mesh. -/
  mesh : Mesh (budget.withDepthFloor floor)
  /-- The complete move bank of that same retained refined mesh. -/
  moves : Mesh.EdgeBank mesh
  /-- The four retained corner classifications and their floor, mesh and side comparison laws. -/
  cornersData : Subtype.{2} fun corners : ∀ right top, CornerComparison frames member mesh right top =>
    floor = max
      (max (bank.horizontal cell member false).entry.transport.binaryDepth
        (bank.horizontal cell member true).entry.transport.binaryDepth)
      (max (bank.vertical cell member false).entry.transport.binaryDepth
        (bank.vertical cell member true).entry.transport.binaryDepth) ∧
    mesh = original.withDepthFloor floor ∧
    (∀ (top : Bool) sheet,
      (Transport.horizontalSubdivision moves.horizontal (budget.withDepthFloor floor).depth
        cell.box.xLower cell.box.xUpper (if top then cell.box.yUpper else cell.box.yLower)).forward
          ((corners false top).target sheet) =
        (corners true top).target ((bank.horizontal cell member top).matching.forward sheet)) ∧
    (∀ (right : Bool) sheet,
      (Transport.verticalSubdivision moves.vertical (budget.withDepthFloor floor).depth
        (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward
          ((corners right false).target sheet) =
        (corners right true).target ((bank.vertical cell member right).matching.forward sheet))

namespace CellComparison

variable {bank : EdgeBank frames} {member : cell ∈ grid.cells}
  {budget : Region.Budget cell clearance degree} {original : Mesh budget}

/-- Read one of the four retained original corner classifications without another frame comparison. -/
@[expose] def corners (comparison : CellComparison bank member budget original) (right top : Bool) :
    CornerComparison frames member comparison.mesh right top := comparison.cornersData.val right top

/-- The retained floor is exactly the maximum of the same four actual cached trace depths. -/
theorem floor_eq (comparison : CellComparison bank member budget original) : comparison.floor = max
    (max (bank.horizontal cell member false).entry.transport.binaryDepth
      (bank.horizontal cell member true).entry.transport.binaryDepth)
    (max (bank.vertical cell member false).entry.transport.binaryDepth
      (bank.vertical cell member true).entry.transport.binaryDepth) := comparison.cornersData.property.1

/-- The retained refined mesh is the actual original mesh's cache-preserving refinement. -/
theorem mesh_eq (comparison : CellComparison bank member budget original) :
    comparison.mesh = original.withDepthFloor comparison.floor := comparison.cornersData.property.2.1

/-- Each complete retained positive horizontal side agrees with its same original cached grid transport. -/
theorem horizontal (comparison : CellComparison bank member budget original) (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision comparison.moves.horizontal (budget.withDepthFloor comparison.floor).depth
      cell.box.xLower cell.box.xUpper (if top then cell.box.yUpper else cell.box.yLower)).forward
        ((comparison.corners false top).target sheet) =
      (comparison.corners true top).target ((bank.horizontal cell member top).matching.forward sheet) :=
  comparison.cornersData.property.2.2.1 top sheet

/-- Each complete retained positive vertical side agrees with its same original cached grid transport. -/
theorem vertical (comparison : CellComparison bank member budget original) (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision comparison.moves.vertical (budget.withDepthFloor comparison.floor).depth
      (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward
        ((comparison.corners right false).target sheet) =
      (comparison.corners right true).target ((bank.vertical cell member right).matching.forward sheet) :=
  comparison.cornersData.property.2.2.2 right sheet

/-- The complete actual cell and original grid boundaries agree through their same retained anchor classification.

The four side laws transport the original labels through the same corner
maps. Inverse top and left comparisons follow from the original forward
laws and their actual retained inverse maps, preserving boundary order.
-/
theorem boundary_comparison (comparison : CellComparison bank member budget original) (sheet : Fin degree.value) :
    comparison.moves.boundary.forward ((comparison.corners false false).target sheet) =
      (comparison.corners false false).target ((bank.boundary cell member).forward sheet) := by
  let fineBottom := Transport.horizontalSubdivision comparison.moves.horizontal
    (budget.withDepthFloor comparison.floor).depth cell.box.xLower cell.box.xUpper cell.box.yLower
  let fineRight := Transport.verticalSubdivision comparison.moves.vertical
    (budget.withDepthFloor comparison.floor).depth cell.box.xUpper cell.box.yLower cell.box.yUpper
  let fineTop := Transport.horizontalSubdivision comparison.moves.horizontal
    (budget.withDepthFloor comparison.floor).depth cell.box.xLower cell.box.xUpper cell.box.yUpper
  let fineLeft := Transport.verticalSubdivision comparison.moves.vertical
    (budget.withDepthFloor comparison.floor).depth cell.box.xLower cell.box.yLower cell.box.yUpper
  let originalTop := (bank.horizontal cell member true).matching
  let originalLeft := (bank.vertical cell member false).matching
  have topInverse (index : Fin degree.value) :
      fineTop.backward ((comparison.corners true true).target index) =
        (comparison.corners false true).target (originalTop.backward index) := by
    have shifted := comparison.horizontal true (originalTop.backward index)
    change fineTop.forward ((comparison.corners false true).target (originalTop.backward index)) =
      (comparison.corners true true).target (originalTop.forward (originalTop.backward index)) at shifted
    rewrite [originalTop.forward_backward] at shifted
    have pulled := congrArg fineTop.backward shifted
    rewrite [fineTop.backward_forward] at pulled
    exact pulled.symm
  have leftInverse (index : Fin degree.value) :
      fineLeft.backward ((comparison.corners false true).target index) =
        (comparison.corners false false).target (originalLeft.backward index) := by
    have shifted := comparison.vertical false (originalLeft.backward index)
    change fineLeft.forward ((comparison.corners false false).target (originalLeft.backward index)) =
      (comparison.corners false true).target (originalLeft.forward (originalLeft.backward index)) at shifted
    rewrite [originalLeft.forward_backward] at shifted
    have pulled := congrArg fineLeft.backward shifted
    rewrite [fineLeft.backward_forward] at pulled
    exact pulled.symm
  have whole := comparison.moves.boundary_forward ((comparison.corners false false).target sheet)
  have bottom := comparison.horizontal false sheet
  have right := comparison.vertical true ((bank.horizontal cell member false).matching.forward sheet)
  change fineBottom.forward ((comparison.corners false false).target sheet) =
    (comparison.corners true false).target ((bank.horizontal cell member false).matching.forward sheet) at bottom
  change fineRight.forward
      ((comparison.corners true false).target ((bank.horizontal cell member false).matching.forward sheet)) =
    (comparison.corners true true).target
      ((bank.vertical cell member true).matching.forward ((bank.horizontal cell member false).matching.forward sheet))
    at right
  change comparison.moves.boundary.forward ((comparison.corners false false).target sheet) =
    fineLeft.backward (fineTop.backward (fineRight.forward
      (fineBottom.forward ((comparison.corners false false).target sheet)))) at whole
  have bottomStep := congrArg (fun label => fineLeft.backward (fineTop.backward (fineRight.forward label))) bottom
  have rightStep := congrArg (fun label => fineLeft.backward (fineTop.backward label)) right
  have topStep := congrArg fineLeft.backward (topInverse
    ((bank.vertical cell member true).matching.forward ((bank.horizontal cell member false).matching.forward sheet)))
  exact whole.trans (bottomStep.trans (rightStep.trans (topStep.trans (leftInverse _))))

/-- Every original grid sheet returns around the actual cached boundary of a compared cleared cell. -/
theorem boundary_closed (comparison : CellComparison bank member budget original) (sheet : Fin degree.value) :
    (bank.boundary cell member).forward sheet = sheet := by
  apply (comparison.corners false false).target_injective
  exact (comparison.boundary_comparison sheet).symm.trans
    (comparison.moves.boundary_closed ((comparison.corners false false).target sheet))

/-- Every original sheet returns along the same retained geometric grid-cell boundary walk. -/
theorem boundaryWalk_closed (comparison : CellComparison bank member budget original) (sheet : Fin degree.value) :
    (bank.along (CellBoundary.Cell.boundaryWalk cell member)).forward sheet = sheet :=
  (bank.boundary_along cell member sheet).trans (comparison.boundary_closed sheet)

/-- Each original grid-cell boundary lifts to an actual closed path on the same retained indexed vertex bank. -/
theorem indexedBoundary_closed (comparison : CellComparison bank member budget original)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (bank.indexedEdges vertices (CellBoundary.Cell.boundaryWalk cell member) sheet)
      (vertices.liftedIndex degree cell.box.anchor (cell.anchor_mem member) sheet)
      (vertices.liftedIndex degree cell.box.anchor (cell.anchor_mem member) sheet) :=
  Eq.ndrec (motive := fun last => PathEndpoints OrientedEdge.start OrientedEdge.finish
      (bank.indexedEdges vertices (CellBoundary.Cell.boundaryWalk cell member) sheet)
      (vertices.liftedIndex degree cell.box.anchor (cell.anchor_mem member) sheet)
      (vertices.liftedIndex degree cell.box.anchor (cell.anchor_mem member) last))
    (bank.indexedEdges_endpoints vertices (CellBoundary.Cell.boundaryWalk cell member)
      (cell.anchor_mem member) (cell.anchor_mem member) sheet) (comparison.boundaryWalk_closed sheet)

/-- The lifted quadrilateral's exact perimeter is the original grid boundary's same indexed lift. -/
theorem quadrilateral_boundary (comparison : CellComparison bank member budget original)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    (bank.quadrilateral cell member vertices sheet).boundary =
      bank.indexedEdges vertices (CellBoundary.Cell.boundaryWalk cell member) sheet := by
  have closed := comparison.boundary_closed sheet
  change (bank.vertical cell member false).matching.backward
    ((bank.horizontal cell member true).matching.backward
      ((bank.vertical cell member true).matching.forward
        ((bank.horizontal cell member false).matching.forward sheet))) = sheet at closed
  unfold quadrilateral IndexedQuadrilateral.boundary
  rewrite [cell.boundaryWalk_sides member]
  unfold indexedEdges Connection.indexedEdge
  change ([_, _, _, _] : List (OrientedEdge (vertices.liftedCount degree))) = [_, _, _,
    ⟨_, vertices.liftedIndex degree cell.box.anchor _
      ((bank.vertical cell member false).matching.backward
        ((bank.horizontal cell member true).matching.backward
          ((bank.vertical cell member true).matching.forward
            ((bank.horizontal cell member false).matching.forward sheet))))⟩]
  rewrite [closed]
  rfl

/-- The sewn lifted cell patch has the same original bank's actual indexed boundary walk. -/
theorem quadrilateralPatch_boundary (comparison : CellComparison bank member budget original)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    (bank.quadrilateralPatch cell member vertices sheet).boundary =
      bank.indexedEdges vertices (CellBoundary.Cell.boundaryWalk cell member) sheet :=
  comparison.quadrilateral_boundary vertices sheet

/-- Horizontally adjoining grid quadrilaterals retain opposite indexed edges on their same cached side.

The right cell starts at the left cell's actual lower-right label. Its
constructed closing law and the shared cached vertical bijection identify
the upper-left label, preserving both original lifted corner indices.
-/
theorem right_left_opposite (comparison : CellComparison bank member budget original)
    (leftCell : ClearGrid.Cell polynomial ambient) (leftMember : leftCell ∈ grid.cells)
    (width : leftCell.box.xUpper = cell.box.xLower)
    (lower : leftCell.box.yLower = cell.box.yLower) (upper : leftCell.box.yUpper = cell.box.yUpper)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    let leftQuad := bank.quadrilateral leftCell leftMember vertices sheet
    let rightQuad := bank.quadrilateral cell member vertices
      ((bank.horizontal leftCell leftMember false).matching.forward sheet)
    (⟨rightQuad.fourth, rightQuad.first⟩ : OrientedEdge (vertices.liftedCount degree)) =
      (⟨leftQuad.second, leftQuad.third⟩ : OrientedEdge (vertices.liftedCount degree)).reverse := by
  have shared := bank.vertical_matching_eq leftCell cell leftMember member true false width lower upper
  have returned := comparison.boundary_closed ((bank.horizontal leftCell leftMember false).matching.forward sheet)
  change (bank.vertical cell member false).matching.backward
    ((bank.horizontal cell member true).matching.backward
      ((bank.vertical cell member true).matching.forward
        ((bank.horizontal cell member false).matching.forward
          ((bank.horizontal leftCell leftMember false).matching.forward sheet)))) =
    (bank.horizontal leftCell leftMember false).matching.forward sheet at returned
  rewrite [← shared] at returned
  dsimp only
  unfold quadrilateral
  apply EdgeCancellation.edge_eq_of_endpoints
  · apply vertices.liftedIndex_congr degree
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) width.symm upper.symm)
      (cell.corner_mem member false true) (leftCell.corner_mem leftMember true true)
    apply (bank.vertical leftCell leftMember true).matching.reverse.forward_injective
    exact returned.trans ((bank.vertical leftCell leftMember true).matching.backward_forward _).symm
  · exact vertices.liftedIndex_congr degree
      (congrArg₂ (fun x y => (⟨x, y⟩ : Basic.Canonical)) width.symm lower.symm)
      (cell.anchor_mem member) (leftCell.corner_mem leftMember true false) rfl

/-- Sew a retained cell's lift to its left neighbor along their original shared side.

The retained comparison supplies the right cell's actual closing law.
Shared side lookup then constructs the opposite indexed edge identity;
the checked cut assembly keeps four faces, three seams and six exterior sides.
-/
@[expose] def sewLeft (comparison : CellComparison bank member budget original)
    (leftCell : ClearGrid.Cell polynomial ambient) (leftMember : leftCell ∈ grid.cells)
    (width : leftCell.box.xUpper = cell.box.xLower)
    (lower : leftCell.box.yLower = cell.box.yLower) (upper : leftCell.box.yUpper = cell.box.yUpper)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    SewingTree.SewnPatch ((bank.quadrilateral leftCell leftMember vertices sheet).pairedFaces
      (bank.quadrilateral cell member vertices ((bank.horizontal leftCell leftMember false).matching.forward sheet))) :=
  let leftQuad := bank.quadrilateral leftCell leftMember vertices sheet
  let rightQuad := bank.quadrilateral cell member vertices
    ((bank.horizontal leftCell leftMember false).matching.forward sheet)
  let leftSplit : BoundarySplit leftQuad.boundary :=
    { before := [⟨leftQuad.first, leftQuad.second⟩]
      edge := ⟨leftQuad.second, leftQuad.third⟩
      after := [⟨leftQuad.third, leftQuad.fourth⟩, ⟨leftQuad.fourth, leftQuad.first⟩]
      equation := rfl }
  let rightSplit : BoundarySplit rightQuad.boundary :=
    { before := [⟨rightQuad.first, rightQuad.second⟩, ⟨rightQuad.second, rightQuad.third⟩,
        ⟨rightQuad.third, rightQuad.fourth⟩]
      edge := ⟨rightQuad.fourth, rightQuad.first⟩
      after := []
      equation := rfl }
  SewingTree.SewnPatch.quadrilaterals leftQuad rightQuad leftSplit rightSplit
    (comparison.right_left_opposite leftCell leftMember width lower upper vertices sheet)

/-- The actual two-triangle incidence cancels their opposite diagonal and retains the indexed perimeter. -/
theorem quadrilateral_incidence (comparison : CellComparison bank member budget original)
    (vertices : VertexBank grid) (sheet : Fin degree.value) :
    Stokes.EdgeReordering
      ((bank.quadrilateral cell member vertices sheet).triangles.flatMap Stokes.OrientedTriangle.boundary)
      (bank.indexedEdges vertices (CellBoundary.Cell.boundaryWalk cell member) sheet ++
        Stokes.pairedEdgeOccurrences [(bank.quadrilateral cell member vertices sheet).diagonal]) :=
  (comparison.quadrilateral_boundary vertices sheet) ▸ (bank.quadrilateral cell member vertices sheet).incidence

/-- Refine one retained original cell mesh and construct all four actual side comparisons automatically.

The four original grid traces supply the common floor. The original mesh
is refined once, its complete move bank is retained once, and each corner
classification is computed once outside the selecting function. No depth,
support or transport-agreement certificate accompanies the request.
-/
def ofMesh (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value) (bank : EdgeBank frames)
    (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (clearance : Clearance.Box.Region.RegionClearance polynomial cell.box)
    (budget : Region.Budget cell clearance degree) (original : Mesh budget) :
    CellComparison bank member budget original := by
  let bottom := (bank.horizontal cell member false).entry.transport.binaryDepth
  let top := (bank.horizontal cell member true).entry.transport.binaryDepth
  let left := (bank.vertical cell member false).entry.transport.binaryDepth
  let right := (bank.vertical cell member true).entry.transport.binaryDepth
  let floor := max (max bottom top) (max left right)
  let refined := original.withDepthFloor floor
  let moves := Mesh.EdgeBank.ofMesh refined
  let make (right top : Bool) : CornerComparison frames member refined right top :=
    Comparison.ofFrames _ _
  let lowerLeft := make false false
  let lowerRight := make true false
  let upperRight := make true true
  let upperLeft := make false true
  let corners (right top : Bool) : CornerComparison frames member refined right top :=
    match right, top with
    | false, false => lowerLeft
    | false, true => upperLeft
    | true, false => lowerRight
    | true, true => upperRight
  have horizontalPaid (upper : Bool) :
      (bank.horizontal cell member upper).entry.transport.binaryDepth ≤ (budget.withDepthFloor floor).depth := by
    have outer : max bottom top ≤ (budget.withDepthFloor floor).depth :=
      Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_left _ _)
        (budget.floor_le_withDepthFloor floor)
    cases upper
    · exact Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_left _ _) outer
    · exact Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_right _ _) outer
  have verticalPaid (upper : Bool) :
      (bank.vertical cell member upper).entry.transport.binaryDepth ≤ (budget.withDepthFloor floor).depth := by
    have outer : max left right ≤ (budget.withDepthFloor floor).depth :=
      Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_right _ _)
        (budget.floor_le_withDepthFloor floor)
    cases upper
    · exact Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_left _ _) outer
    · exact Nat.le_trans (by rewrite [Nat.Order.max_eq_natMax]; exact Nat.Order.le_max_right _ _) outer
  refine ⟨floor, refined, moves, ⟨corners, rfl, rfl, ?_, ?_⟩⟩
  · intro upper sheet
    exact horizontal_comparison frames atLeastTwo bank same cell member (budget.withDepthFloor floor)
      refined moves upper (horizontalPaid upper) (refined.vertices.corner_mem false upper)
      (refined.vertices.corner_mem true upper) (corners false upper) (corners true upper) sheet
  · intro upper sheet
    exact vertical_comparison frames atLeastTwo bank same cell member (budget.withDepthFloor floor)
      refined moves upper (verticalPaid upper) (refined.vertices.corner_mem upper false)
      (refined.vertices.corner_mem upper true) (corners upper false) (corners upper true) sheet

/-- Construct a cleared cell's original budget, lifted mesh and complete original-grid boundary comparison.

The same retained grid-edge bank supplies every trace and matching. The
cell clearance constructs its numerical budget and original mesh once;
the common-depth refinement supplies all support and side comparisons.
-/
def ofCell (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value) (bank : EdgeBank frames)
    (same : bank = ofFrames frames atLeastTwo) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (clearance : Clearance.Box.Region.RegionClearance polynomial cell.box) :
    Sigma.{0, 1} fun budget : Region.Budget cell clearance degree =>
    Sigma.{1, 1} fun original : Mesh budget => CellComparison bank member budget original :=
  let budget := Region.Budget.ofCell cell clearance degree
  let original := Mesh.ofBudget budget atLeastTwo
  let comparison := ofMesh frames atLeastTwo bank same cell member clearance budget original
  ⟨budget, original, comparison⟩

end CellComparison

end

end Purelib.RootIsolation.Power.Grid.EdgeBank
