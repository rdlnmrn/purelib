module

import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Examples.Geometry.Sphere.ShellMesh
import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Arcs
import Purelib.Geometry.Space.Box.Partition.Segment.Unit
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CutSeam
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CutEndpoints
import Purelib.System.IO
import Purelib.Topology.Surface.Triangulation.Euler

namespace TestPurelib.Geometry.ImplicitSphereCut

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.Geometry.Sphere.ShellMesh (domain input activeRefinedInput)
open Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut
  (arcCorners arcCorners_onCut coordinate endpointBracket fanPoint_eq locateArc ray ray_cut sample sampleArc
    segmentLevel_eq tetrahedron)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentPiece)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh SectionVolume)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared (CutFan checkCutEndpoints checkCutFan)
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (FiberLocation)
open Purelib.System.IO (println)

/-- The original finite radial bracket depth for reading all three checked locations. -/
private def depth : Nat := 40

/-- The exact physical point of the retained lower sample of a radial bracket. -/
private def cutPoint (edge : Rational) (time : Rational) : Fin 3 → Rational :=
  Box.segmentPoint (ray edge 0) (ray edge 1) time

/-- A bracketed sample projects from the specified original tetrahedron, with any exact failed endpoint reported. -/
private def readCell {source : SectionInput domain} (saved : SectionInput.Prepared source equation)
    (cell : Index source.partition) (edge time : Rational) (within : 0 ≤ time ∧ time ≤ 1)
    (small : ratAbs (equation.eval (cutPoint edge time)) < saved.clearance.margin) :
    IO (FiberLocation saved.sections (cutPoint edge time)) := do
  match SegmentPiece.checkUnit source.partition (ray edge 0) (ray edge 1) cell with
  | .excluded _ endpoint _ =>
    throw (IO.userError s!"Cell {cell.val} excludes cut ray {edge.num}/{edge.den} at endpoint {endpoint}.")
  | .full piece _ =>
    let found := saved.sections.locateOnPiece saved.sectionsReady saved.proper saved.clearance piece time
      within.1 within.2 small
    unless found.val.leaf.val = (divNat cell).val ∧ found.val.tetrahedron.index.val = (modNat cell).val do
      throw (IO.userError s!"The sampled cut ray lost its original cell {cell.val}.")
    pure found.val

/-- Use the actual retained finite radial bracket, including its exact signs and its original unit clock. -/
private def withSample (edge : Rational) (inside : edge ≤ 1)
    (run : (time : Rational) → (0 ≤ time ∧ time ≤ 1) →
      (value : Rational) → value = equation.eval (cutPoint edge time) → IO Unit) : IO Unit := do
  let retained := sample edge inside depth
  let time := retained.val.interval.lower
  let value := retained.val.lowerValue
  have original : value = equation.eval (cutPoint edge time) :=
    retained.val.lower_eq.trans (segmentLevel_eq edge time).symm
  unless cutPoint edge time 0 = coordinate ∧ 0 < time do
    throw (IO.userError "The selected cut bracket lost its strictly interior apex clock or exact cut plane.")
  run time retained.property value original

/-- Use the typed two-sided cut certificate and verify the projected values at both original cell indices. -/
private def compareSeam {source : SectionInput domain} (saved : SectionInput.Prepared source equation)
    (first last : Index source.partition) (edge time : Rational) (within : 0 ≤ time ∧ time ≤ 1)
    (value : Rational) (original : value = equation.eval (cutPoint edge time)) : IO Unit := do
  match saved.checkCutSeam 0 coordinate (ray edge 0) (ray edge 1) (ray_cut edge 0) (ray_cut edge 1)
      first last time within value original with
  | .leftEndpoint _ lastEndpoint _ =>
    throw (IO.userError s!"Original left cell {first.val} excluded cut ray endpoint {lastEndpoint}.")
  | .rightEndpoint _ _ lastEndpoint _ =>
    throw (IO.userError s!"Original right cell {last.val} excluded cut ray endpoint {lastEndpoint}.")
  | .residual _ _ _ => throw (IO.userError "The retained cut bracket missed the computed partition clearance.")
  | .located paired =>
    let left := paired.first.val
    let right := paired.last.val
    unless left.leaf.val = (divNat first).val ∧ left.tetrahedron.index.val = (modNat first).val ∧
        right.leaf.val = (divNat last).val ∧ right.tetrahedron.index.val = (modNat last).val do
      throw (IO.userError "The cut projections lost the original incident tetrahedron indices.")
    let all := List.ofFn (fun axis : Fin 3 => axis)
    unless all.all (fun axis => decide (left.projectedCoordinate axis = right.projectedCoordinate axis)) do
      throw (IO.userError "The incident tetrahedra had different projected seam coordinates.")

/-- Read the original location and the two refined incident sides from the same original arc sample. -/
private def checkArc (original : Prepared input equation) (refined : Prepared activeRefinedInput equation)
    (adjacent : Bool) (source : Index input.partition)
    {left right : Index activeRefinedInput.partition}
    (fan : CutFan activeRefinedInput 0 coordinate (arcCorners adjacent) left right)
    (fits : ∀ corner, SegmentPiece.FanCornerFits input.partition source (arcCorners adjacent) corner)
    (parameter : Rational) (within : 0 ≤ parameter ∧ parameter ≤ 1) (expectedFace : Option Nat) :
    IO (Rational × (Fin 3 → Rational)) := do
  let margin := min original.clearance.margin refined.clearance.margin
  let retained := sampleArc adjacent parameter within margin
    (Basic.lt_min original.clearance.positive refined.clearance.positive)
  let time := retained.val.interval.lower
  let point := SegmentPiece.fanPoint (arcCorners adjacent) parameter time
  let paired := locateArc refined fan within retained (Basic.min_le_right _ _)
  let first := paired.first.val
  let last := paired.last.val
  let coordinates := List.ofFn (fun axis : Fin 3 => axis)
  unless first.leaf.val = (divNat left).val ∧ first.tetrahedron.index.val = (modNat left).val ∧
      last.leaf.val = (divNat right).val ∧ last.tetrahedron.index.val = (modNat right).val ∧
      coordinates.all (fun axis => decide (first.projectedCoordinate axis = last.projectedCoordinate axis)) do
    throw (IO.userError "One of the two refined original cells lost the selected common seam point.")
  if let some expected := expectedFace then
    match original.observeFace point with
    | .located _ _ _ _ observed _ =>
      unless observed.index.val = expected ∧ observed.original.leaf.val = (divNat source).val ∧
          observed.original.tetrahedron.index.val = (modNat source).val do
        throw (IO.userError s!"The original face observation left face {expected} in cell {source.val}.")
      println (s!"Original face {observed.index.val} in cell {source.val} crosses the cut; " ++
        s!"refined cells {left.val} and {right.val} agree.")
    | .outside axis _ => throw (IO.userError s!"The original arc sample excludes coordinate {axis}.")
    | .unresolved value _ _ =>
      throw (IO.userError s!"The original arc sample left the clearance by returning {value.num}/{value.den}.")
  let sourcePiece := SegmentPiece.fanPiece source (arcCorners adjacent) fits parameter within
  unless sourcePiece.val.cell.val = source.val do
    throw (IO.userError "The original enclosure lost its source tetrahedron.")
  pure (time, first.projectedCoordinate)

/-- Verify one whole adjacent fan against its actual original and refined tetrahedra. -/
private def withCheckedFan (original : Prepared input equation) (refined : Prepared activeRefinedInput equation)
    (adjacent : Bool) (source : Index input.partition) (left right : Index activeRefinedInput.partition)
    (expectedFace : Nat) :
    IO (Rational × (Fin 3 → Rational)) := do
  let corners := arcCorners adjacent
  match SegmentPiece.checkFan input.partition source corners with
  | .invalid corner _ => throw (IO.userError s!"Original cell {source.val} excludes fan corner {corner}.")
  | .valid fits =>
    match checkCutFan activeRefinedInput 0 coordinate corners (arcCorners_onCut adjacent) left right with
    | .leftCorner corner _ => throw (IO.userError s!"Refined first cell {left.val} excludes fan corner {corner}.")
    | .rightCorner _ corner _ => throw (IO.userError s!"Refined last cell {right.val} excludes fan corner {corner}.")
    | .enclosed fan =>
      let _ ← checkArc original refined adjacent source fan fits (1 / 2) (by decide +kernel) (some expectedFace)
      if adjacent then
        checkArc original refined adjacent source fan fits 0 (by decide +kernel) none
      else
        checkArc original refined adjacent source fan fits 1 (by decide +kernel) none

/-- Observe the original lifted triangle at a certified near-zero sample of one of its cut endpoints. -/
private def locateOriginalEnd (original : Prepared input equation) (cell : Index input.partition)
    (fits : ∀ corner, SegmentPiece.FanCornerFits input.partition cell (arcCorners false) corner)
    (parameter : Rational) (within : 0 ≤ parameter ∧ parameter ≤ 1) :
    (point : Fin 3 → Rational) × original.LocatedFace point := by
  let retained := sampleArc false parameter within original.clearance.margin original.clearance.positive
  let piece := SegmentPiece.fanPiece cell (arcCorners false) fits parameter within
  let time := retained.val.interval.lower
  let point := SegmentPiece.fanPoint (arcCorners false) parameter time
  have actual : equation.eval point = retained.val.lowerValue :=
    (equation.eval_congr _ _ (fanPoint_eq false parameter time)).trans retained.val.lower_eq.symm
  have covered := Eq.mp (congrArg (fun value => ratAbs value < original.clearance.margin) actual.symm)
    retained.property.2
  let located := original.sections.locateOnPiece original.sectionsReady original.proper original.clearance
    piece.val time retained.property.1.1 retained.property.1.2 covered
  exact ⟨point, original.locateFiberFace located.val⟩

/-- Use the actual original cut endpoints to construct a local mesh replacement. -/
private def checkReplacement (original : Prepared input equation) {proposal : MeshProposal original.flat.source}
    (mesh : SectionMesh proposal) (cell : Index input.partition) : IO Unit := do
  match SegmentPiece.checkFan input.partition cell (arcCorners false) with
  | .invalid corner _ => throw (IO.userError s!"The original cut face cell excludes fan corner {corner}.")
  | .valid fits =>
    let first := (locateOriginalEnd original cell fits 0 (by decide +kernel)).2
    let last := (locateOriginalEnd original cell fits 1 (by decide +kernel)).2
    unless first.index.val = 41 ∧ last.index.val = 41 do
      throw (IO.userError "The cut ends left their original face 41.")
    match checkCutEndpoints mesh first last 2 0 with
    | .differentFaces _ => throw (IO.userError "The original cut endpoints projected to different faces.")
    | .firstSupport _ => throw (IO.userError "The first cut endpoint missed its selected original edge interior.")
    | .lastSupport _ => throw (IO.userError "The last cut endpoint missed its selected original edge interior.")
    | .sameCell index _ _ _ _ => throw (IO.userError s!"Both cut endpoints selected original paired cell {index.val}.")
    | .ready ends =>
      unless ends.arc.entry.val = 61 ∧ ends.arc.exit.val = 68 do
        throw (IO.userError "The original cut endpoints lost their actual paired edge indices.")
      let saved := ends.arc.split
      let edge := saved.target.internalEdges.get saved.seam
      unless edge.start.val = proposal.vertexCount + 1 ∧ edge.finish.val = proposal.vertexCount ∧
          saved.target.eulerCharacteristic = mesh.euler do
        throw (IO.userError "The generated original cut move lost its arc endpoints or independent Euler count.")
      println s!"Cut face 41 joins original paired edges 61 and 68 through inserted arc {saved.seam.val}."

/-- Use the selected actual shell leaf, then follow one interior ray on both sides of the refined cut. -/
public def check (original : SectionInput.Prepared input equation)
    (refined : SectionInput.Prepared activeRefinedInput equation)
    {proposal : MeshProposal original.flat.source} (mesh : SectionMesh proposal) : IO Unit := do
  if bounds : 7 < input.partition.leaves.length ∧ 6 < input.partition.leaves.length ∧
      14 < activeRefinedInput.partition.leaves.length ∧ 15 < activeRefinedInput.partition.leaves.length then
    let leaf := (⟨7, bounds.1⟩ : Fin input.partition.leaves.length)
    let old := Fin.mkDivMod leaf tetrahedron
    let otherAfter := Fin.mkDivMod leaf (3 : Fin 6)
    let otherBefore := Fin.mkDivMod (⟨6, bounds.2.1⟩ : Fin input.partition.leaves.length) (2 : Fin 6)
    let below := Fin.mkDivMod (⟨14, bounds.2.2.1⟩ : Fin activeRefinedInput.partition.leaves.length) (5 : Fin 6)
    let above := Fin.mkDivMod (⟨15, bounds.2.2.2⟩ : Fin activeRefinedInput.partition.leaves.length) (1 : Fin 6)
    let sourceLeaf := input.partition.leaves.get leaf
    let reference := Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.leaf
    for axis in List.ofFn (fun axis : Fin 3 => axis) do
      unless (sourceLeaf.axis axis).lower = (reference.axis axis).lower ∧
          (sourceLeaf.axis axis).upper = (reference.axis axis).upper do
        throw (IO.userError "The selected original sphere leaf differs from the exact cut chart.")
    if single : (original.inventories.get old).faceCount = 1 then
      let localFace : Fin (original.inventories.get old).faceCount := ⟨0, single.symm ▸ Nat.zero_lt_succ 0⟩
      let originalFace := (original.flat.position old localFace).val
      withSample (1 / 2) (by decide +kernel) fun time within value originalValue => do
        let point := cutPoint (1 / 2) time
        let residual := ratAbs value
        if originalSmall : residual < original.clearance.margin then
          let source ← readCell original old (1 / 2) time within (originalValue ▸ originalSmall)
          compareSeam refined below above (1 / 2) time within value originalValue
          match original.observeFace point with
          | .located _ _ _ _ location _ =>
            unless location.index.val = originalFace.val ∧
                location.original.projectedCoordinate 0 = source.projectedCoordinate 0 do
              throw (IO.userError "The interior cut sample did not use its only original lifted triangle.")
            println (s!"The cut crosses original face {originalFace.val}; " ++
              s!"refined cells {below.val} and {above.val} agree.")
          | _ => throw (IO.userError "The original locator did not recover the interior cut sample.")
        else throw (IO.userError "The original cut sample missed its original partition's clearance.")
      for endpoint in List.ofFn (fun index : Fin 2 => index) do
        let edge : Rational := if endpoint.val = 0 then 0 else 1
        have inside : edge ≤ 1 := by
          dsimp only [edge]
          split
          · decide +kernel
          · exact le_rfl
        let adjacent := if endpoint.val = 0 then otherBefore else otherAfter
        withSample edge inside fun time within value originalValue => do
          compareSeam original old adjacent edge time within value originalValue
          println s!"Original end ray {endpoint.val} agrees in cells {old.val} and {adjacent.val}."
      let belowAdjacent := Fin.mkDivMod
        (⟨14, bounds.2.2.1⟩ : Fin activeRefinedInput.partition.leaves.length) (3 : Fin 6)
      let aboveAdjacent := Fin.mkDivMod
        (⟨15, bounds.2.2.2⟩ : Fin activeRefinedInput.partition.leaves.length) (0 : Fin 6)
      let first ← withCheckedFan original refined false old below above 41
      let last ← withCheckedFan original refined true otherAfter belowAdjacent aboveAdjacent 40
      let axes := List.ofFn (fun axis : Fin 3 => axis)
      unless first.1 = last.1 ∧ axes.all (fun axis => decide (first.2 axis = last.2 axis)) do
        throw (IO.userError "The adjacent arcs lost their common original bracket clock or refined seam point.")
      unless (endpointBracket 0).interval.upper < (endpointBracket 1).interval.lower ∧
          (endpointBracket 1).interval.upper < (endpointBracket 2).interval.lower do
        throw (IO.userError "The three rational original endpoint observations lost their strict radial order.")
      println "Both active sphere cut arcs have ordered original endpoints and an identical joined seam projection."
      checkReplacement original mesh old
    else throw (IO.userError "The selected original tetrahedron did not emit exactly one lifted triangle.")
  else throw (IO.userError "One of the original tetrahedron owners is missing.")

end TestPurelib.Geometry.ImplicitSphereCut
