module

import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
public import Purelib.Examples.Geometry.Sphere.ShellMesh
public import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceClipBankPieces
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceClipBankSlab
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Clip.Pieces
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.AxisSlab
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Cell
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellAxial
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellZeroFacet
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellZeroSupport
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshComponentsChanged
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshChainOriginal
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopySegmentBounds
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Projection
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Topology.Mesh.CornerIndex
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Incidence.Endpoints

namespace TestPurelib.Geometry.ImplicitSphereTriangleTransfer

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin (Check divNat)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.Geometry.Sphere.ShellMesh (domain input activeRefinedInput)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index Location TriangleLocation locate trianglePoint)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh spatialCoordinate)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared (AxisFaceCover FaceSupport TargetFace axisTag)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover
open Purelib.Geometry.Surfaces.Implicit.SectionVolume
open Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
open Purelib.Topology.Mesh (CornerIndex EdgeCancellation)
open Samples.AtTime (EventWindow MeshCheck NoOtherEvent checkChangedReplacement checkComponentReplacement
  checkReplacement)
open Purelib.Topology.Surface.Triangulation (BoundaryComponents Manifold)

/-- The fixed transverse corners have distinct heights and lie in the same original planar coordinate order. -/
private def cornerPoint (corner : Fin 3) (first : Rational) (axis : Fin 3) : Rational :=
  if axis = 0 then first
  else if axis = 1 then (if corner = 1 then -(1 / 8) else -(1 / 5))
  else if corner = 2 then 1 / 4 else 1 / 5

/-- The local directed cut begins at the edge of the central original box slab. -/
private def rayStart (corner : Fin 3) : Fin 3 → Rational := cornerPoint corner (-(1 / 2))

/-- The directed cut ends beyond the two checked affine zero sections. -/
private def rayFinish (corner : Fin 3) : Fin 3 → Rational := cornerPoint corner (-(5 / 4))

/-- The common negative first-coordinate direction is independent of all three corner clocks. -/
private def axisDirection (axis : Fin 3) : Rational := if axis = 0 then -1 else 0

set_option genInjectivity false in
/-- The actual located affine zero of one original sphere ray. -/
private structure RayRoot {proposal : SectionInput domain} (prepared : SectionInput.Prepared proposal equation)
    (corner : Fin 3) where
  /-- The exact original zero clock. -/
  clock : Rational
  /-- The exact sampled root in its original tetrahedron. -/
  location : Location proposal.partition (Box.segmentPoint (rayStart corner) (rayFinish corner) clock)
  /-- The actual original sampled affine value is zero. -/
  zero : prepared.sections.affineValue location = 0

/-- Read the same ray in the actual original or active-refined sphere preparation. -/
private def readRoot {proposal : SectionInput domain} (prepared : SectionInput.Prepared proposal equation)
    (corner : Fin 3) : IO (RayRoot prepared corner) := do
  let first := rayStart corner
  let last := rayFinish corner
  letI (point : Fin 3 → Rational) : Decidable (domain.Contains point) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((domain.axis axis).lower ≤ point axis ∧ point axis ≤ (domain.axis axis).upper)))
  if inside : domain.Contains first ∧ domain.Contains last then do
    let clock : Interval := ⟨0, 1, by decide +kernel⟩
    let split := proposal.partition.splitSegment prepared.proper first last inside.1 inside.2 clock
      (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩
    let left := locate proposal.partition prepared.proper first inside.1
    let right := locate proposal.partition prepared.proper last inside.2
    let start := left.ofEqualCoordinates (fun axis => by
      change first axis = first axis + (last axis - first axis) * 0
      ring1)
    let finish := right.ofEqualCoordinates (fun axis => by
      change last axis = first axis + (last axis - first axis) * 1
      ring1)
    if negative : prepared.sections.affineValue start < 0 then
      if positive : 0 < prepared.sections.affineValue finish then
        let found := prepared.sections.segmentZero split prepared.proper prepared.checkedFaces start finish
          negative positive
        pure ⟨found.clock, found.location, found.zero⟩
      else
        throw (IO.userError "The triangle ray did not end beyond the sampled section.")
    else
      throw (IO.userError "The triangle ray did not start below the sampled section.")
  else
    throw (IO.userError "The triangle ray left the original sphere box.")

/-- Read each named corner ray once and preserve its original finite index. -/
private def readRoots {proposal : SectionInput domain} (prepared : SectionInput.Prepared proposal equation) :
    IO ((corner : Fin 3) → RayRoot prepared corner) := do
  let first ← readRoot prepared 0
  let second ← readRoot prepared 1
  let third ← readRoot prepared 2
  pure (Fin.cases first (fun tail =>
    Fin.cases second (fun rest => Fin.cases third (fun impossible => nomatch impossible) rest) tail))

/-- The actual spatial coordinate of each once-computed ray zero. -/
private def rayPoints {proposal : SectionInput domain} {prepared : SectionInput.Prepared proposal equation}
    (rays : (corner : Fin 3) → RayRoot prepared corner) (corner : Fin 3) : Fin 3 → Rational :=
  Box.segmentPoint (rayStart corner) (rayFinish corner) (rays corner).clock

/-- Reindex an actual original location by the same checked leaf identity. -/
private def inLeaf {proposal : SectionInput domain} {point : Fin 3 → Rational}
    (saved : Location proposal.partition point) {leaf : Fin proposal.partition.leaves.length}
    (same : saved.1 = leaf) : (proposal.partition.leaves.get leaf).TetrahedronLocation point :=
  same ▸ saved.2

/-- Reindexing the leaf preserves the complete original location. -/
private theorem inLeaf_eq {proposal : SectionInput domain} {point : Fin 3 → Rational}
    (saved : Location proposal.partition point) {leaf : Fin proposal.partition.leaves.length}
    (same : saved.1 = leaf) : (⟨leaf, inLeaf saved same⟩ : Location proposal.partition point) = saved := by
  cases saved
  cases same
  rfl

set_option genInjectivity false in
/-- The three actual sampled roots agree on an original containing tetrahedron. -/
private structure CornerBank {proposal : SectionInput domain} (prepared : SectionInput.Prepared proposal equation)
    (rays : (corner : Fin 3) → RayRoot prepared corner) where
  /-- The shared original leaf selected by the initial root. -/
  leaf : Fin proposal.partition.leaves.length
  /-- Its original tetrahedron index. -/
  index : Fin 6
  /-- The actual three zero corners read in the shared occurrence. -/
  locations : ∀ corner, {located : (proposal.partition.leaves.get leaf).TetrahedronLocation (rayPoints rays corner) //
    located.index = index}
  /-- Each relocated corner retains the actual zero of the original reading. -/
  zero : ∀ corner, prepared.sections.affineValue ⟨leaf, (locations corner).val⟩ = 0

/-- Check same occurrence on the three original actual root locations. -/
private def ownCorners {proposal : SectionInput domain} (prepared : SectionInput.Prepared proposal equation)
    (rays : (corner : Fin 3) → RayRoot prepared corner) : IO (CornerBank prepared rays) := do
  let leaf := (rays 0).location.1
  let index := (rays 0).location.2.index
  if sameLeaf : ∀ corner : Fin 3, (rays corner).location.1 = leaf then
    let found := fun corner => inLeaf (rays corner).location (sameLeaf corner)
    if sameIndex : ∀ corner : Fin 3, (found corner).index = index then
      pure ⟨leaf, index, fun corner => ⟨found corner, sameIndex corner⟩, fun corner => by
        change prepared.sections.affineValue ⟨leaf, found corner⟩ = 0
        exact (congrArg prepared.sections.affineValue (inLeaf_eq (rays corner).location (sameLeaf corner))).trans
          (rays corner).zero⟩
    else
      throw (IO.userError "The three sampled zeros selected different original tetrahedra.")
  else
    throw (IO.userError "The three sampled zeros selected different original leaves.")

/-- Each corner is transferred along the same direction, using the difference of its two actual line clocks. -/
private theorem rays_displacement {firstInput lastInput : SectionInput domain}
    {first : SectionInput.Prepared firstInput equation} {last : SectionInput.Prepared lastInput equation}
    (source : (corner : Fin 3) → RayRoot first corner) (target : (corner : Fin 3) → RayRoot last corner)
    (corner axis : Fin 3) :
    rayPoints target corner axis = rayPoints source corner axis +
      ((3 / 4) * ((target corner).clock - (source corner).clock)) * axisDirection axis := by
  unfold rayPoints rayStart rayFinish axisDirection
  by_cases along : axis = 0
  · subst axis
    change -(1 / 2 : Rational) + (-(5 / 4) - -(1 / 2)) * (target corner).clock =
      -(1 / 2) + (-(5 / 4) - -(1 / 2)) * (source corner).clock +
        (3 / 4 * ((target corner).clock - (source corner).clock)) * -1
    rw [show -(5 / 4 : Rational) - -(1 / 2) = -(3 / 4) by decide +kernel]
    ring1
  · simp only [cornerPoint, Box.segmentPoint, ite_eq_right along]
    ring1

/-- Nonuniform convex weights test the whole transfer outside the corners and midpoint. -/
private def interiorWeights (corner : Fin 3) : Rational :=
  if corner = 0 then 1 / 2 else if corner = 1 then 1 / 3 else 1 / 6

/-- A small source triangle crosses the target quadrilateral's actual retained diagonal. -/
private def quadrilateralPoints (x : Rational) (corner axis : Fin 3) : Rational :=
  if axis = 0 then x
  else if axis = 1 then (if corner = 1 then 499 / 1000 else 489 / 1000)
  else if corner = 2 then 2 / 5 else -(2 / 5)

/-- Clip one original affine transfer that straddles a selected right face's actual interior edge. -/
private def checkQuadrilateralClip (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation) : IO Unit := do
  let points := quadrilateralPoints (-(4 / 7))
  let direct (axis : Fin 3) : Rational := quadrilateralPoints (-(19 / 29)) 0 axis
  letI (point : Fin 3 → Rational) : Decidable (domain.Contains point) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((domain.axis axis).lower ≤ point axis ∧ point axis ≤ (domain.axis axis).upper)))
  if inside : domain.Contains (points 0) ∧ domain.Contains direct then do
    let seed := locate input.partition first.proper (points 0) inside.1
    let target := locate activeRefinedInput.partition last.proper direct inside.2
    let leaf := input.partition.leaves.get seed.1
    let childProper := input.partition.leaf_proper first.proper (List.get_mem input.partition.leaves seed.1)
    if fits : ∀ (corner : Fin 3) (slot : Fin 4), 0 ≤ leaf.tetrahedronWeights seed.2.index (points corner) slot then do
      let corners := fun corner => leaf.locateTetrahedronAt childProper seed.2.index (points corner) (fits corner)
      let triangle := TriangleLocation.ofCorners first.proper seed.2.index corners
      if zero : ∀ corner : Fin 3,
          first.sections.affineValue ⟨seed.1, (triangle.atCorner first.proper corner).val⟩ = 0 then do
        let checked := TriangleTransfer.inspect first.sections last.sections
          first.proper triangle target.1 target.2.index axisDirection zero
        let .transferred transfer leafRead indexRead transverse := checked
          | throw (IO.userError "The original parallel quadrilateral transfer refused one of its three corners.")
        have slope := congrArg₂ (fun leaf index => last.sections.affineDirectionalSlope leaf index axisDirection)
          leafRead indexRead
        have ready :
            last.sections.affineDirectionalSlope transfer.targetLeaf transfer.target.val.index axisDirection ≠ 0 :=
          fun impossible => transverse (slope.symm.trans impossible)
        let face := TargetFace.choose transfer.targetImage
        let .invalid _ _ := face.inspect.admission
          | throw (IO.userError "The original transfer no longer straddles the selected target triangle.")
        let .clipped clipped := face.clip ready
          | throw (IO.userError "The original target triangle clip refused the exact parallel transfer.")
        let mut count := 0
        let mut boundary := 0
        for child in List.ofFn (fun child : Fin clipped.cells.work.leaves.length => child) do
          match clipped.readPiece child with
          | .outsideSource .. =>
            throw (IO.userError "The clipped sphere triangle reported an outside original source coefficient.")
          | .lowerDimensional .. => boundary := boundary + 1
          | .accepted _ projected rows =>
            unless projected.val.targetLeaf = target.1 ∧ projected.val.target.val.index = target.2.index ∧
                TriangleTransfer.determinantAlong projected.val.targetPoints axisDirection ≠ 0 ∧
                (∀ slot : Fin 3, ∀ weight : Fin 3, 0 ≤ (rows slot).val.val weight) do
              throw (IO.userError "A clipped piece lost its checked full target image or original target tetrahedron.")
            count := count + 1
        unless 0 < count ∧ 0 < boundary ∧ 1 < clipped.cells.work.leaves.length do
          throw (IO.userError "The actual target facet did not divide the original source triangle.")
      else
        throw (IO.userError "The quadrilateral source coordinates did not read three original affine zeros.")
    else
      throw (IO.userError "The quadrilateral source triangle no longer fits the same original tetrahedron.")
  else
    throw (IO.userError "The source or target seed left the original sphere box.")

/-- Cover the four actual coarse active faces by the twelve original independently refined faces along x. -/
private def checkAxisFaceCover (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation) : IO Unit := do
  let weights := interiorWeights
  have nonnegative : ∀ corner : Fin 3, 0 ≤ weights corner := by decide +kernel
  have total : sumFin weights = 1 := by decide +kernel
  if sourceCount : 42 ≤ first.flat.faceCount then
    if targetCount : 90 ≤ last.flat.faceCount then
      let candidates (face : Fin 12) : Fin last.flat.faceCount :=
        ⟨78 + face.val, (Nat.add_lt_add_left face.isLt 78).trans_le targetCount⟩
      let expected : List Nat := [79, 79, 85, 88]
      for localFace in List.ofFn (fun index : Fin 4 => index) do
        let source : Fin first.flat.faceCount := ⟨38 + localFace.val,
          (Nat.add_lt_add_left localFace.isLt 38).trans_le sourceCount⟩
        match AxisFaceCover.inspect first source last 0 candidates with
        | .unresolved scan child _ =>
          throw (IO.userError (s!"The original sphere face {source.val} left projected child " ++
            s!"{child.val} of {scan.work.leaves.length} uncovered."))
        | .covered ready =>
          let mut originalCorners := []
          for child in List.ofFn (fun index : Fin ready.scan.work.leaves.length => index) do
            let piece := ready.readPiece child
            for slot in ([0, 1, 2] : List (Fin 3)) do
              let hit := piece.hit slot
              let planar := ready.childCorner child slot
              unless axisTag 0 hit.position = planar ∧ hit.face.val = (candidates piece.target.val).val do
                throw (IO.userError "A covered sphere atom lost its original target occurrence or projected corner.")
              originalCorners := (hit.face.val, planar, spatialCoordinate hit.position 0) :: originalCorners
          unless originalCorners.any (fun first => originalCorners.any fun second =>
              first.1 != second.1 && first.2.1 == second.2.1 && first.2.2 == second.2.2) do
            throw (IO.userError "The covered sphere atom bank contains no coincident corner across target faces.")
          let hit := ready.locate weights nonnegative total
          let sourceX := spatialCoordinate (first.linearPosition source weights) 0
          let targetX := spatialCoordinate hit.position 0
          unless hit.face.val = expected.get localFace ∧ sourceX ≠ targetX do
            throw (IO.userError "The retained sphere coverage changed its actual refined face or axial movement.")
    else
      throw (IO.userError "The independently refined sphere lost the twelve original target faces.")
  else
    throw (IO.userError "The coarse sphere lost the four original source faces.")

/-- The two actual simultaneous zero facets form one disk and keep its transverse boundary in both phases. -/
private def checkInterpolantDisk (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    {shared : CommonRefinement input.partition activeRefinedInput.partition}
    (saved : Samples first.sections last.sections shared) : IO Unit := do
  let eventTime : Rational := 12 / 19
  let earlyTime : Rational := 1 / 2
  let lateTime : Rational := 3 / 4
  let enoughLeaves ← if enough : 9 < shared.partition.leaves.length then pure (PLift.up enough)
    else throw (IO.userError "The original common sphere leaf inventory was truncated.")
  let outer : Fin shared.partition.leaves.length := ⟨8, Nat.lt_trans (by decide +kernel) enoughLeaves.down⟩
  let inner : Fin shared.partition.leaves.length := ⟨9, enoughLeaves.down⟩
  let outerBox := shared.partition.leaves.get outer
  let innerBox := shared.partition.leaves.get inner
  let .affine outerRead := saved.inspectLeaf outer
    | throw (IO.userError "The original outer parent pair did not read one affine plane.")
  let .affine innerRead := saved.inspectLeaf inner
    | throw (IO.userError "The original inner parent pair did not read one affine plane.")
  let .section early := innerRead.inspectAxial earlyTime 0
    | throw (IO.userError "The early original section moved out of its inner leaf.")
  let .outside earlyOutside _ := outerRead.inspectAxial earlyTime 0
    | throw (IO.userError "The early original section acquired an outer branch.")
  let .section atOuter := outerRead.inspectAxial eventTime 0
    | throw (IO.userError "The outer event section moved.")
  let .section atInner := innerRead.inspectAxial eventTime 0
    | throw (IO.userError "The inner event section moved.")
  let .section late := outerRead.inspectAxial lateTime 0
    | throw (IO.userError "The late original section moved out of its outer leaf.")
  let .outside lateOutside _ := innerRead.inspectAxial lateTime 0
    | throw (IO.userError "The late original section acquired an inner branch.")
  unless early.height = -(45 / 74) ∧ earlyOutside.height = -(35 / 57) ∧ atOuter.height = -(5 / 8) ∧
      atInner.height = -(5 / 8) ∧ late.height = -(73 / 115) ∧ lateOutside.height = -(71 / 110) do
    throw (IO.userError "The exact three-phase axial placements changed.")
  for axis in [1, 2] do
    let outerInterval := outerBox.axis axis
    let innerInterval := innerBox.axis axis
    unless outerInterval.lower = -(1 / 2) ∧ outerInterval.upper = 1 / 2 ∧
        innerInterval.lower = -(1 / 2) ∧ innerInterval.upper = 1 / 2 do
      throw (IO.userError "The two original leaves no longer share the same transverse square.")
  let enoughCells ← if enough : 55 < shared.partition.leaves.length * 6 then pure (PLift.up enough)
    else throw (IO.userError "The original common sphere cell inventory was truncated.")
  let a : Index shared.partition := ⟨51, Nat.lt_trans (by decide +kernel) enoughCells.down⟩
  let b : Index shared.partition := ⟨53, Nat.lt_trans (by decide +kernel) enoughCells.down⟩
  let c : Index shared.partition := ⟨54, Nat.lt_trans (by decide +kernel) enoughCells.down⟩
  let d : Index shared.partition := ⟨55, enoughCells.down⟩
  let .facet aFacet := saved.inspectZeroFacet a eventTime
    | throw (IO.userError "The first original outer event facet moved.")
  let .facet bFacet := saved.inspectZeroFacet b eventTime
    | throw (IO.userError "The second original outer event facet moved.")
  let .facet cFacet := saved.inspectZeroFacet c eventTime
    | throw (IO.userError "The first original inner event facet moved.")
  let .facet dFacet := saved.inspectZeroFacet d eventTime
    | throw (IO.userError "The second original inner event facet moved.")
  let aKeys := List.ofFn (fun slot => (aFacet.vertex slot).val)
  let bKeys := List.ofFn (fun slot => (bFacet.vertex slot).val)
  unless aKeys = [3, 14, 31] ∧ bKeys = [3, 25, 31] ∧
      aKeys = List.ofFn (fun slot => (cFacet.vertex slot).val) ∧
      bKeys = List.ofFn (fun slot => (dFacet.vertex slot).val) do
    throw (IO.userError "The two physical event facets changed their original keys.")
  let reverse (slot : Fin 3) : Fin 3 := if slot.val = 0 then 0 else if slot.val = 1 then 2 else 1
  let vertex (face : Fin 2) (slot : Fin 3) :=
    if face.val = 0 then aFacet.vertex slot else bFacet.vertex (reverse slot)
  let indexed := CornerIndex.build fun face slot => (vertex face slot).val
  let owner := EdgeCancellation.triangulateFaces indexed.triangles.get
  let .links _ _ _ _ (.surface manifold) := Manifold.prepareTriangulation owner
    | throw (IO.userError "The exact two original event triangles did not sew as a manifold.")
  let boundary := BoundaryComponents.ofManifold manifold
  unless indexed.keys.length = 4 ∧ owner.boundary.length = 4 ∧ owner.internalEdges.length = 1 ∧
      boundary.decomposition.components.length = 1 ∧ owner.eulerCharacteristic = 1 do
    throw (IO.userError "The sewn original event triangles no longer have one disk boundary.")
  for face in List.ofFn (fun index : Fin 2 => index) do
    for slot in List.ofFn (fun index : Fin 3 => index) do
      let k := vertex face slot
      let p := saved.ambient.proposal.positions k
      let base (axis : Fin 3) := spatialCoordinate p axis
      let y := if (k.val = 3 ∨ k.val = 14) then -(1 / 2 : Rational) else 1 / 2
      let z := if (k.val = 3 ∨ k.val = 25) then -(1 / 2 : Rational) else 1 / 2
      unless base 0 = -(5 / 8) ∧ base 1 = y ∧ base 2 = z ∧
          atOuter.lift base 0 = base 0 ∧ atInner.lift base 0 = base 0 ∧
          early.lift base 1 = base 1 ∧ early.lift base 2 = base 2 ∧
          late.lift base 1 = base 1 ∧ late.lift base 2 = base 2 do
        throw (IO.userError "An original cyclic event corner changed its transverse coordinates.")

/-- Check an exact test condition and retain it for the proof-producing read. -/
private def confirm (condition : Prop) [Decidable condition] (failure : String) : IO (PLift condition) :=
  if accepted : condition then pure ⟨accepted⟩ else throw (IO.userError failure)

/-- The exact root on a transverse sphere ray passes through the four-vertex event face. -/
private def checkBlendEventOnRay (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation) : IO Unit := do
  let start : Fin 3 → Rational := fun axis => if axis = 0 then -(51 / 100) else 0
  let finish : Fin 3 → Rational := fun axis => if axis = 0 then -(3 / 4) else 0
  letI (point : Fin 3 → Rational) : Decidable (domain.Contains point) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((domain.axis axis).lower ≤ point axis ∧ point axis ≤ (domain.axis axis).upper)))
  if inBox : domain.Contains start ∧ domain.Contains finish then do
    let clock : Interval := ⟨0, 1, by decide +kernel⟩
    let within : 0 ≤ clock.lower ∧ clock.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
    let source := input.partition.splitSegment first.proper start finish inBox.1 inBox.2 clock
      (by decide +kernel) within
    let target := activeRefinedInput.partition.splitSegment first.proper start finish inBox.1 inBox.2 clock
      (by decide +kernel) within
    let common := SegmentSplit.Common.build source target
    let sourceSlopes := SegmentSlopes.build first.sections source first.proper
    let targetSlopes := SegmentSlopes.build last.sections target first.proper
    let .valid sourcePositive := sourceSlopes.inspect
      | throw (IO.userError "The original coarse sphere ray lost strict sampled increase.")
    let .valid targetPositive := targetSlopes.inspect
      | throw (IO.userError "The original refined sphere ray lost strict sampled increase.")
    let eventTime : Rational := 12 / 19
    let eventClock : Rational := 23 / 48
    unless !(source.clocks.coordinates.contains eventClock) && target.clocks.coordinates.contains eventClock &&
        common.clocks.coordinates.contains eventClock do
      throw (IO.userError "The shared sphere ray failed to retain the target-only clock cut.")
    let lowerInside : clock.Contains clock.lower := ⟨Basic.le_refl _, clock.valid⟩
    let upperInside : clock.Contains clock.upper := ⟨clock.valid, Basic.le_refl _⟩
    let firstLow ← confirm (first.sections.affineValue (source.locateClock first.proper clock.lower lowerInside) < 0)
      "The original coarse sphere ray lost its negative wall."
    let lastLow ← confirm (last.sections.affineValue (target.locateClock first.proper clock.lower lowerInside) < 0)
      "The original refined sphere ray lost its negative wall."
    let firstHigh ← confirm (0 ≤ first.sections.affineValue (source.locateClock first.proper clock.upper upperInside))
      "The original coarse sphere ray lost its nonnegative wall."
    let lastHigh ← confirm (0 ≤ last.sections.affineValue (target.locateClock first.proper clock.upper upperInside))
      "The original refined sphere ray lost its nonnegative wall."
    for time in ([1 / 2, eventTime, 3 / 4] : List Rational) do
      let reading := segmentValue first.sections last.sections source target first.proper time
      let timeBounds ← confirm (0 ≤ time ∧ time ≤ 1)
        "A requested original sphere time left its unit interval."
      let root := segmentRootOfWalls common first.checkedFaces last.checkedFaces time timeBounds.down
        firstLow.down lastLow.down firstHigh.down lastHigh.down
      let original := value (first.sections.affineValue root.initialLocation)
        (last.sections.affineValue root.terminalLocation) time
      if wrong : original ≠ 0 then
        (wrong (root.zero_atLocations first.checkedFaces last.checkedFaces)).elim
      if time = eventTime then
        let eventInside : clock.Contains eventClock := by decide +kernel
        let exactZero ← confirm (reading eventClock eventInside = 0)
          "The two independently located sphere fields did not blend to zero on the event face."
        have same := root.unique sourceSlopes targetSlopes first.checkedFaces last.checkedFaces
          sourcePositive targetPositive timeBounds.down eventInside exactZero.down
        if wrong : root.clock ≠ eventClock then
          (wrong same.symm).elim
        let point := Box.segmentPoint start finish root.clock
        unless point 0 = -(5 / 8) ∧ point 1 = 0 ∧ point 2 = 0 do
          throw (IO.userError "The exact event root no longer lies at the center of the original event face.")
      else
        let before := time < eventTime
        unless (if before then root.clock < eventClock else eventClock < root.clock) do
          throw (IO.userError "The exact sphere root did not pass through the retained target cut.")
  else throw (IO.userError "The original sphere event ray left the original box.")

/-- One true event tetrahedron contains an original zero edge and a strict opposite edge root. -/
private def checkMixedEventSupport (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    {shared : CommonRefinement input.partition activeRefinedInput.partition}
    (saved : Samples first.sections last.sections shared) : IO Unit :=
  do
  let enoughCells ← if enough : 19 < shared.partition.leaves.length * 6 then pure (PLift.up enough)
    else throw (IO.userError "The original common sphere cell inventory was truncated.")
  let cell : Index shared.partition := ⟨19, enoughCells.down⟩
  let .affine parents := saved.inspectLeaf (divNat cell)
    | throw (IO.userError "The original mixed event cell did not read both affine parent planes.")
  let time : Rational := 12 / 19
  let values := saved.cornerValue cell time
  unless List.ofFn values = [35 / 4, 0, 0, -(1 / 4)] do
    throw (IO.userError "The exact mixed original event readings changed.")
  let weights (index : Fin 4) : Rational :=
    if index.val = 0 then 1 / 72 else if index.val = 1 then 1 / 3 else if index.val = 2 then 1 / 6 else 35 / 72
  let point : Barycentric := ⟨weights, fun index => by
    rcases (by decide +kernel : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3) index with
      rfl | rfl | rfl | rfl <;> decide +kernel, by decide +kernel⟩
  if zero : point.affine values = 0 then
    let actual := (parents.value_at cell first.proper first.checkedFaces last.checkedFaces point time).trans zero
    let support := parents.zeroSupport first.proper first.checkedFaces last.checkedFaces point time actual
    let corners := List.ofFn fun index => (support.corners index).coefficient
    let strict := List.ofFn fun first => List.ofFn fun last => (support.edges first last).coefficient
    unless corners = [0, 1 / 3, 1 / 6, 0] ∧
        strict = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [1 / 2, 0, 0, 0]] ∧
        List.ofFn (support.edges 3 0).point.weight = [1 / 36, 0, 0, 35 / 36] do
      throw (IO.userError "The original corners or opposite strict event edge root changed.")
  else throw (IO.userError "The known mixed event point is no longer zero at its exact original clock.")

/-- The two actual sampled phase meshes share their full directed seam and unchanged exterior. -/
private def checkPhaseExcision (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    {shared : CommonRefinement input.partition activeRefinedInput.partition}
    (saved : Samples first.sections last.sections shared)
    (before : MeshCheck (saved.atTime (1 / 2)) first.proper)
    (after : MeshCheck (saved.atTime (3 / 4)) first.proper) : IO Unit := do
  for leaf in List.ofFn (fun leaf : Fin shared.partition.leaves.length => leaf) do
    match saved.inspectLeaf leaf with
    | .affine _ => pure ()
    | .firstDifferent _ _ | .lastDifferent _ _ _ =>
      throw (IO.userError s!"Actual common leaf {leaf.val} has no exact paired affine parent reading.")
  let .ready region := saved.inspectEventRegion (12 / 19) 0
    | throw (IO.userError "The actual event anchor did not select a valid original region.")
  unless region.candidate.anchor.val = 3 ∧ region.candidate.extent.lower = -3 ∧
      region.candidate.extent.upper = -(1 / 2) do
    throw (IO.userError "The actual nominated region lost its retained original parent extent.")
  let .noEvent _ := saved.inspectEventRegion (1 / 2) 0
    | throw (IO.userError "A time inside the first phase was mistaken for an original event.")
  let .clockOrder _ := checkReplacement region after before
    | throw (IO.userError "The original reversed clocks were accepted.")
  match checkReplacement region before after with
  | .compared initial final attempt (.accepted certified) =>
    let initialExterior := attempt.firstCut.exterior.induce initial.mesh.manifold.incidence
    let finalExterior := attempt.lastCut.exterior.induce final.mesh.manifold.incidence
    let .surface initialSurface := initialExterior.occurrenceGluing.prepare.2
      | throw (IO.userError "The first complementary phase did not form a manifold.")
    let .surface finalSurface := finalExterior.occurrenceGluing.prepare.2
      | throw (IO.userError "The last complementary phase did not form a manifold.")
    let initialBoundary := BoundaryComponents.ofManifold initialSurface
    let finalBoundary := BoundaryComponents.ofManifold finalSurface
    unless initialBoundary.decomposition.components.length = 1 ∧ finalBoundary.decomposition.components.length = 1 do
      throw (IO.userError "The complementary phase regions lost their single directed boundary.")
    unless attempt.firstCut.region.faceCount = 44 ∧ attempt.lastCut.region.faceCount = 100 ∧
        attempt.firstReadings.seam.length = 14 ∧ attempt.firstReadings.exterior.length = 100 ∧
        attempt.firstCut.region.accepted.triangulation.eulerCharacteristic = 1 ∧
        attempt.firstCut.exterior.accepted.triangulation.eulerCharacteristic = 1 do
      throw (IO.userError "The actual region, exterior or directed seam changed its original count.")
    if different : final.mesh.owner.eulerCharacteristic ≠ initial.mesh.owner.eulerCharacteristic then
      (different certified.euler_eq).elim
    else pure ()
  | .compared _ _ _ (.exterior _) =>
    throw (IO.userError "The original exterior tetrahedral, local-face or cyclic positions differ.")
  | .compared _ _ _ (.seam _) =>
    throw (IO.userError "The actual phase seams have no matching cyclic position.")
  | .compared _ _ _ (.regionEuler _) =>
    throw (IO.userError "The checked original selected region Euler counts differ.")
  | .compared _ _ _ (.exteriorEuler _) =>
    throw (IO.userError "The checked original complementary region Euler counts differ.")
  | .firstExcision _ _ _ _ | .lastExcision _ _ _ _ _ =>
    throw (IO.userError "An original induced phase region failed exact directed excision.")
  | .clockOrder _ | .otherEvent _ _ | .firstMesh _ | .lastMesh _ _ =>
    throw (IO.userError "An original phase mesh or phase clock changed.")

/-- The union of the actual two outer slabs retains two directed seams across the same original event. -/
private def checkPhaseComponents (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    {shared : CommonRefinement input.partition activeRefinedInput.partition}
    (saved : Samples first.sections last.sections shared)
    (beforeAttempt : MeshCheck (saved.atTime (1 / 2)) first.proper)
    (afterAttempt : MeshCheck (saved.atTime (3 / 4)) first.proper) : IO Unit := do
  let time : Rational := 12 / 19
  let early : Rational := 1 / 2
  let late : Rational := 3 / 4
  let mask (cell : Index shared.partition) : Bool :=
    let interval := (shared.partition.leaves.get (divNat cell)).axis 0
    decide (interval.upper ≤ -(1 / 2) ∨ 1 / 2 ≤ interval.lower)
  let .ready cells _ := saved.inspectEventCells time mask
    | throw (IO.userError "The union of the actual original slabs omitted event support.")
  let .ready _ _ := saved.originalEventCells time
    | throw (IO.userError "The automatic original incident cell selection failed.")
  let .omitted omitted _ _ := saved.inspectEventCells time (fun _ => false)
    | throw (IO.userError "An empty original selection did not report a missing event cell.")
  unless omitted.val = 0 do
    throw (IO.userError "The empty mask lost its first original omitted incidence.")
  let .valid unique := Check.check (NoOtherEvent saved early time late)
    | throw (IO.userError "The actual named sphere event is no longer the only intervening clock.")
  let some before := beforeAttempt.retain
    | throw (IO.userError "The actual first phase mesh was not retained.")
  let some after := afterAttempt.retain
    | throw (IO.userError "The actual last phase mesh was not retained.")
  let window : EventWindow saved early time late := ⟨by decide +kernel, unique⟩
  let changed := checkChangedReplacement window before after
  let .some agreement := changed.eulerAgreement
    | throw (IO.userError "The original changing-cell mask did not yield an Euler comparison.")
  if unequal : before.mesh.owner.eulerCharacteristic ≠ after.mesh.owner.eulerCharacteristic then
    (unequal agreement.down).elim
  match changed with
  | .inspected cells _ (.single firstCut lastCut (.aligned accepted)) =>
    unless cells.anchor.val = 3 ∧ firstCut.extra + 1 = 14 ∧ firstCut.region.faceCount = 44 ∧
        lastCut.region.faceCount = 100 ∧ firstCut.exterior.faceCount = 100 ∧ lastCut.exterior.faceCount = 100 do
      throw (IO.userError "The automatic changing-cell cap changed its original directed seam or exterior.")
    if unequal : firstCut.exteriorPoints before.vertexPosition ≠ lastCut.exteriorPoints after.vertexPosition then
      (unequal accepted.exterior).elim
  | _ => throw (IO.userError "The automatic changing-cell mask lost its original single cut.")
  match checkComponentReplacement window cells before after with
  | .compared firstCut lastCut (.accepted ready) =>
    unless firstCut.boundary.decomposition.components.length = 2 ∧
        lastCut.boundary.decomposition.components.length = 2 do
      throw (IO.userError "The actual cap union no longer has two separate directed contours.")
    for index in List.ofFn (fun index : Fin (firstCut.seams.extra + 1) => index) do
      if wrong : after.componentSide lastCut (ready.seams.slots.forward index) ≠
          before.componentSide firstCut index then
        (wrong (ready.seams.reads index)).elim
      if wrong : ready.seams.slots.forward (firstCut.seams.nextIndex index) ≠
          lastCut.seams.nextIndex (ready.seams.slots.forward index) then
        (wrong (ready.seams.next index)).elim
    if wrong : after.mesh.owner.eulerCharacteristic ≠ before.mesh.owner.eulerCharacteristic then
      (wrong ready.euler_eq).elim
    unless firstCut.seams.extra + 1 = 28 ∧ firstCut.region.faceCount = 88 ∧
        lastCut.region.faceCount = 144 ∧ firstCut.exterior.faceCount = 56 ∧ lastCut.exterior.faceCount = 56 ∧
        firstCut.region.accepted.triangulation.eulerCharacteristic = 2 ∧
        firstCut.exterior.accepted.triangulation.eulerCharacteristic = 0 do
      throw (IO.userError "The original two-cap interface or regional counts changed.")
  | .compared _ _ (.firstSide index _) =>
    throw (IO.userError s!"First actual seam occurrence {index.val} could not be matched.")
  | .compared _ _ (.lastSide index _) =>
    throw (IO.userError s!"Last actual seam occurrence {index.val} could not be matched.")
  | .compared _ _ (.exterior _ _) =>
    throw (IO.userError "The actual central exterior belt moved.")
  | .compared _ _ (.regionEuler _ _) | .compared _ _ (.exteriorEuler _ _) =>
    throw (IO.userError "An actual compact regional count changed.")
  | _ => throw (IO.userError "An original phase did not admit the multiple-component excision.")

/-- The original active sphere refinement has one actual clock with four simultaneous vertex events. -/
private def checkInterpolantEvents (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    (firstMesh : SectionMesh (MeshProposal.ofSource first.flat.source))
    (lastMesh : SectionMesh (MeshProposal.ofSource last.flat.source)) :
    IO (PLift (firstMesh.euler = lastMesh.euler)) := do
  let comparison := SectionInput.Prepared.compareHomotopy firstMesh lastMesh
  let shared := comparison.refinement.value
  let saved := comparison.samples.value
  let phases := comparison.phases.value
  let clocks := phases.clocks
  let grouped := saved.eventsAt (12 / 19)
  let .prepared _ _ earlyBuilt earlyFlat (.ready earlyMesh) := (saved.atTime (1 / 4)).checkMesh first.proper
    | throw (IO.userError "The first original off-event sphere mesh did not prepare.")
  let before := (saved.atTime (1 / 2)).checkMesh first.proper
  let .prepared _ _ beforeBuilt beforeFlat (.ready beforeMesh) := before
    | throw (IO.userError "The second original off-event sphere mesh did not prepare.")
  let after := (saved.atTime (3 / 4)).checkMesh first.proper
  let .prepared _ _ _ afterFlat (.ready afterMesh) := after
    | throw (IO.userError "The original sphere mesh after the event did not prepare.")
  let .matched faces aligned := earlyMesh.checkKeyIncidence beforeMesh
    | throw (IO.userError "The original same-phase sphere meshes disagree in keyed incidence.")
  let keys := fun corner => (earlyMesh.keyIncidence_at beforeMesh faces aligned corner).1
  let vertices := (earlyMesh.keyedVertices beforeMesh faces keys).val
  unless (List.ofFn fun vertex => decide ((vertices.forward vertex).val = vertex.val)).all id do
    throw (IO.userError "The original keyed vertex retained a different index within the same phase.")
  let .faceCount _ := beforeMesh.checkKeyIncidence afterMesh
    | throw (IO.userError "The original sphere face inventory did not change across the event.")
  unless (MeshProposal.ofSource earlyFlat.source).vertexCount = 74 ∧
      earlyMesh.owner.internalEdges.length = 216 ∧ earlyFlat.faceCount = 144 ∧ earlyMesh.euler = 2 ∧
      beforeFlat.faceCount = 144 ∧ beforeMesh.euler = 2 ∧
      (MeshProposal.ofSource afterFlat.source).vertexCount = 102 ∧ afterMesh.owner.internalEdges.length = 300 ∧
      afterFlat.faceCount = 200 ∧ afterMesh.euler = 2 do
    throw (IO.userError "The independently counted original sphere mesh incidences or Euler values changed.")
  match (saved.atTime (12 / 19)).checkMesh first.proper with
  | .zero vertex _ =>
    unless vertex.val = 3 do
      throw (IO.userError "The off-event generator failed to retain the first original event vertex.")
  | .prepared _ _ _ _ _ =>
    throw (IO.userError "The off-event generator accepted a whole original zero face.")
  unless saved.ambient.proposal.count = 80 ∧ clocks.intervals.length = 2 ∧ saved.events.length = 4 ∧
      grouped.map Fin.val = [3, 14, 25, 31] do
    throw (IO.userError "The actual four simultaneous original sphere vertex events changed.")
  let phase := clocks.locate (1 / 4) (by decide +kernel)
  if openPhase : phase.interval.lower < 1 / 4 ∧ 1 / 2 < phase.interval.upper then
    have member := phases.clocks_eq ▸ phase.member
    have stable := saved.signAt_eq_on member (early := 1 / 4) (late := 1 / 2)
      (by decide +kernel) openPhase.1 openPhase.2
    have _sameEuler := Samples.AtTime.meshEuler_eq earlyBuilt beforeBuilt stable earlyMesh beforeMesh
    have _sameKeys := Samples.AtTime.meshKeys_eq (leftFlat := earlyFlat) (rightFlat := beforeFlat)
      earlyBuilt beforeBuilt stable
    for vertex in grouped do
      let reading := saved.readings.get vertex
      if changed : saved.signAt (1 / 4) vertex ≠ saved.signAt (1 / 2) vertex then
        (changed (stable vertex)).elim
      else pure ()
      unless reading.firstValue = 3 / 16 ∧ reading.lastValue = -(7 / 64) ∧
          saved.signAt (1 / 2) vertex = 1 ∧ saved.signAt (3 / 4) vertex = -1 do
        throw (IO.userError "An original sphere event lost its endpoint samples or its signed crossing.")
  else throw (IO.userError "The two reference times no longer share the first exact open interval.")
  let weights : Barycentric := ⟨fun _ => 1 / 4, fun _ => by decide +kernel, by decide +kernel⟩
  let mut incident := 0
  let mut placed := 0
  let mut leafAffine := 0
  for cell in List.ofFn (fun cell : Index shared.partition => cell) do
    unless (saved.eventSlots cell (12 / 19)).isEmpty do
      incident := incident + 1
      match saved.inspectLeaf (divNat cell) with
      | .firstDifferent _ _ | .lastDifferent _ _ _ =>
        throw (IO.userError "An actual incident sphere parent stopped reading as one original affine box plane.")
      | .affine parents =>
        let point := Homotopy.Parent.pointAt (saved.cellCorners cell) weights
        let inside := saved.pointAt_inside cell weights
        let initial := parents.firstAt first.proper point inside
        let final := parents.lastAt last.proper point inside
        let actual := value (first.sections.affineValue initial) (last.sections.affineValue final) (12 / 19)
        let cached := weights.affine (saved.cornerValue cell (12 / 19))
        if wrong : actual ≠ cached then
          (wrong (parents.value_at cell first.proper first.checkedFaces last.checkedFaces weights (12 / 19))).elim
        else leafAffine := leafAffine + 1
      if let .placed parents := saved.inspectCell cell then
        let firstLeaf := (shared.firstParents (divNat cell)).val
        let lastLeaf := (shared.lastParents (divNat cell)).val
        let firstProper := input.partition.leaf_proper first.proper (List.getElem_mem firstLeaf.isLt)
        let lastProper := activeRefinedInput.partition.leaf_proper last.proper (List.getElem_mem lastLeaf.isLt)
        let initial := parents.firstLocation.atWeights firstProper weights
        let final := parents.lastLocation.atWeights lastProper weights
        let actual := value (first.sections.affineValue ⟨firstLeaf, initial.val⟩)
          (last.sections.affineValue ⟨lastLeaf, final.val⟩) (12 / 19)
        let cached := weights.affine (fun slot =>
          let row := saved.readings.get (saved.ambient.proposal.corner cell slot)
          value row.firstValue row.lastValue (12 / 19))
        if wrong : actual ≠ cached then
          (wrong (parents.value_at first.proper first.checkedFaces last.checkedFaces weights (12 / 19))).elim
        else pure ()
        placed := placed + 1
  unless incident = 72 ∧ placed = 16 ∧ leafAffine = 72 do
    throw (IO.userError "The simultaneous sphere event changed its exact incident tetrahedra or parent readings.")
  checkInterpolantDisk first last saved
  checkMixedEventSupport first last saved
  checkPhaseExcision first last saved before after
  checkPhaseComponents first last saved before after
  let chain := comparison.chain.value
  let .agrees accepted := comparison.phaseCheck.value
    | throw (IO.userError "An original midpoint mesh or event replacement was unresolved.")
  if count : phases.clocks.intervals.length = 2 then
    let earliest : Fin phases.clocks.intervals.length := ⟨0, by omega0⟩
    let latest : Fin phases.clocks.intervals.length := ⟨1, by omega0⟩
    let pair : Fin (phases.clocks.intervals.length - 1) := ⟨0, by omega0⟩
    let prior := accepted.meshAt earliest
    let later := accepted.meshAt latest
    have same := accepted.euler_eq earliest latest
    let .some axis := chain.acceptedAxis pair
      | throw (IO.userError "The original event lost its checked axis.")
    unless phases.eventTime pair = 12 / 19 ∧ axis.val.val = 0 ∧
        prior.flat.faceCount = 144 ∧ later.flat.faceCount = 200 ∧ prior.mesh.euler = 2 do
      throw (IO.userError "The original event clock, checked axis, or midpoint Euler inventory changed.")
    if changed : later.mesh.euler ≠ prior.mesh.euler then
      (changed same.symm).elim
    unless chain.unresolvedPhases.isEmpty && chain.unresolvedEvents.isEmpty do
      throw (IO.userError "The proven chain retained unresolved original cases.")
  else throw (IO.userError "The original sphere does not retain its two original phases.")
  let start := comparison.initial.value
  let finish := comparison.terminal.value
  let .some startMesh := Samples.AtTime.MeshCheck.retain start
    | throw (IO.userError "The original common start did not prepare.")
  let .some finishMesh := Samples.AtTime.MeshCheck.retain finish
    | throw (IO.userError "The original common finish did not prepare.")
  have same := accepted.endpointEuler_eq startMesh finishMesh (by decide +kernel) (by decide +kernel)
  unless startMesh.flat.faceCount = 144 ∧ finishMesh.flat.faceCount = 200 ∧ startMesh.mesh.euler = 2 do
    throw (IO.userError "An actual original unit endpoint mesh changed its face inventory or Euler count.")
  if changed : finishMesh.mesh.euler ≠ startMesh.mesh.euler then (changed same.symm).elim
  let .some paid := comparison.euler?
    | throw (IO.userError "The automatic original triangulation comparison did not finish.")
  let .checked start (.cuts (.vertex _ mismatch _) search) _ := comparison.initialCheck.value
    | throw (IO.userError "The automatic check did not retain the original coarse cap and direct failure.")
  let .some ⟨plane, .compared coarse common (.aligned _)⟩ := search.acceptedCut?
    | throw (IO.userError "The automatic check did not retain the paid original cap.")
  unless mismatch.val = 0 ∧ plane.1.val = 0 ∧ plane.2 = -(1 / 2) ∧
      coarse.cut.extra + 1 = 14 ∧ common.cut.extra + 1 = 14 do
    throw (IO.userError "The coarse direct failure or actual checked original cut changed.")
  let .checked _ (.exact _) _ := comparison.terminalCheck.value
    | throw (IO.userError "The original refined triangulation did not match the final common mesh.")
  let .cuts _ limited := start.attachOriginal first firstMesh 0
    | throw (IO.userError "A zero plane allowance did not retain the original direct failure.")
  unless !limited.untried.isEmpty do
    throw (IO.userError "A zero plane allowance did not retain the original unresolved cuts.")
  if changed : firstMesh.euler ≠ lastMesh.euler then (changed paid.down).elim
  unless firstMesh.euler = 2 ∧ first.flat.faceCount = 144 ∧ last.flat.faceCount = 200 do
    throw (IO.userError "The two original triangulations changed their Euler or face counts.")
  pure paid

/-- The exact original and refined sphere triangles have distinct coordinates on their common rays. -/
public def check (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    (firstMesh : SectionMesh (MeshProposal.ofSource first.flat.source))
    (lastMesh : SectionMesh (MeshProposal.ofSource last.flat.source)) :
    IO (PLift (firstMesh.euler = lastMesh.euler)) := do
  let source ← readRoots first
  let targetRays ← readRoots last
  let original ← ownCorners first source
  let refined ← ownCorners last targetRays
  unless (∀ corner : Fin 3, (source corner).clock = 2 / 21 ∧ (targetRays corner).clock = 6 / 29) do
    throw (IO.userError "The independent original triangle rays changed their exact sampled root clocks.")
  let triangle := TriangleLocation.ofCorners first.proper original.index original.locations
  have sourceZero (corner : Fin 3) : first.sections.affineValue
      ⟨original.leaf, (triangle.atCorner first.proper corner).val⟩ = 0 :=
    (first.sections.affineValue_agrees first.checkedFaces first.proper
      ⟨original.leaf, (triangle.atCorner first.proper corner).val⟩
      ⟨original.leaf, (original.locations corner).val⟩).trans (original.zero corner)
  let step := fun corner => (3 / 4) * ((targetRays corner).clock - (source corner).clock)
  let transferred := TriangleTransfer.ofCorners first.sections last.sections first.proper triangle axisDirection
    step (rays_displacement source targetRays) refined.index refined.locations sourceZero refined.zero
  let weights := interiorWeights
  have nonnegative : ∀ corner : Fin 3, 0 ≤ weights corner := by decide +kernel
  have total : sumFin weights = 1 := by decide +kernel
  let projected := transferred.projectAt weights nonnegative total
  unless projected.val.index = refined.index ∧ transferred.stepAt weights = 17 / 203 ∧
      last.sections.affineValue ⟨transferred.targetLeaf, projected.val⟩ = 0 ∧
      last.sections.affineDirectionalSlope transferred.targetLeaf projected.val.index axisDirection = 29 / 8 ∧
      TriangleTransfer.determinantAlong transferred.targetPoints axisDirection = -(3 / 800) ∧
      TriangleTransfer.determinantAlong (rayPoints source) axisDirection = -(3 / 800) do
    throw (IO.userError "The interior target zero lost its retained signed shift, orientation, or tetrahedron.")
  for corner in ([0, 1, 2] : List (Fin 3)) do
    let point := rayPoints source corner
    match last.sections.projectAffineLine last.proper refined.leaf refined.index point axisDirection with
    | .projected step located _ _ =>
      unless step.val = 17 / 203 ∧
          last.sections.affineValue ⟨refined.leaf, located⟩ = 0 do
        throw (IO.userError "Direct projection disagreed with the independent target line root.")
    | _ => throw (IO.userError "Direct projection missed the checked actual target line root.")
  let point := rayPoints source 0
  let tangent : Fin 3 → Rational := fun axis => if axis = 1 then 1 else 0
  match last.sections.projectAffineLine last.proper refined.leaf refined.index point tangent with
  | .parallel reading _ =>
    unless reading.val = -(17 / 56) do
      throw (IO.userError "The original affine slope vanished at an unexpected reading.")
  | _ => throw (IO.userError "The line tangent to the sampled affine zero was accepted as transverse.")
  let outside : Fin 3 → Rational := fun axis => if axis = 1 then 4 else point axis
  match last.sections.projectAffineLine last.proper refined.leaf refined.index outside axisDirection with
  | .outside step _ failed _ =>
    unless step.val = 17 / 203 ∧ failed.val < 0 do
      throw (IO.userError "The rejected tetrahedron projection lost its actual step or negative weight.")
  | _ => throw (IO.userError "The projection from the remote parallel line did not retain a facet failure.")

  match TriangleTransfer.inspect first.sections last.sections first.proper triangle
      refined.leaf refined.index axisDirection sourceZero with
  | .transferred checked _ _ _ =>
    let target := checked.projectAt weights nonnegative total
    unless checked.stepAt weights = 17 / 203 ∧ target.val.index = refined.index ∧
        last.sections.affineValue ⟨checked.targetLeaf, target.val⟩ = 0 ∧
        (∀ corner : Fin 3, ∀ axis : Fin 3, checked.targetPoints corner axis = rayPoints targetRays corner axis) do
      throw (IO.userError "The checked whole transfer disagreed with the independent sphere line roots.")
  | .obstructed .. =>
    throw (IO.userError "The whole transfer refused a checked sphere triangle.")
  match TriangleTransfer.inspect first.sections last.sections first.proper triangle
      refined.leaf refined.index tangent sourceZero with
  | .obstructed corner (.parallel reading _) _ =>
    unless corner = 0 ∧ reading.val = -(17 / 56) do
      throw (IO.userError "The whole transfer lost its first parallel corner.")
  | _ => throw (IO.userError "The whole transfer accepted a parallel sphere direction.")
  let tilted : Fin 3 → Rational := fun axis => if axis = 2 then 203 / 68 else axisDirection axis
  match TriangleTransfer.inspect first.sections last.sections first.proper triangle
      refined.leaf refined.index tilted sourceZero with
  | .obstructed corner (.outside step slot failed _) _ =>
    unless corner = 2 ∧ step.val = 17 / 203 ∧ slot = 1 ∧ failed.val = -(7 / 551) do
      throw (IO.userError "The whole transfer lost the third corner's exact original facet obstruction.")
  | _ => throw (IO.userError "The whole transfer accepted a direction that leaves the target tetrahedron.")

  checkQuadrilateralClip first last
  checkAxisFaceCover first last
  let paid ← checkInterpolantEvents first last firstMesh lastMesh
  checkBlendEventOnRay first last
  pure paid

/-- A negative-first-axis slab inside the original sphere box and away from its central fold. -/
private def seamSlab : Box := domain.withAxis 0 ⟨-(5 / 4), -(51 / 100), by decide +kernel⟩

/-- Certify a genuine crossed target edge in the checked original negative-x slab.

The exact two hits come from different arrangement triangles of source
face 38. They land on the opposite original slots (79,2) and (80,0) of
the independently refined mesh. The transverse point also seeds a
nonconstant retained segment whose actual sampled pieces use the slab.
-/
public def checkAxisSlabSeam (first : SectionInput.Prepared input equation)
    (last : SectionInput.Prepared activeRefinedInput equation)
    {proposal : MeshProposal last.flat.source} (mesh : SectionMesh proposal) : IO Unit := do
  letI (point : Fin 3 → Rational) : Decidable (seamSlab.Contains point) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((seamSlab.axis axis).lower ≤ point axis ∧ point axis ≤ (seamSlab.axis axis).upper)))
  letI : Decidable (seamSlab.Refines domain) :=
    @Nat.decidableForallFin 3 _ (fun axis => inferInstanceAs
      (Decidable ((domain.axis axis).lower ≤ (seamSlab.axis axis).lower ∧
        (seamSlab.axis axis).upper ≤ (domain.axis axis).upper)))
  if subbox : seamSlab.Refines domain then do
    let saved : PLift (∀ cell, AxisSlab.CellReady last.sections seamSlab 0 false cell) ←
      match AxisSlab.inspect last.sections seamSlab 0 false with
      | .valid ready => pure ⟨ready⟩
      | .invalid cell _ =>
        throw (IO.userError s!"The negative-x sphere slab refused original cell {cell.val}.")
    let ready := saved.down
    match AxisSlab.inspect last.sections seamSlab 0 true with
    | .invalid _ _ => pure ()
    | .valid _ => throw (IO.userError "The wrong axial orientation passed the same sphere slab.")
    if sourceBound : 38 < first.flat.faceCount then
      if targetBound : 90 ≤ last.flat.faceCount then do
        let source : Fin first.flat.faceCount := ⟨38, sourceBound⟩
        let candidate (face : Fin 12) : Fin last.flat.faceCount :=
          ⟨78 + face.val, (Nat.add_lt_add_left face.isLt 78).trans_le targetBound⟩
        let .covered cover := AxisFaceCover.inspect first source last 0 candidate
          | throw (IO.userError "The sphere seam lost its original source-face coverage.")
        if childBound : 11 < cover.scan.work.leaves.length then
          let firstPiece := cover.readPiece ⟨11, childBound⟩
          let lastPiece := cover.readPiece ⟨7, (by decide +kernel : 7 ≤ 11).trans_lt childBound⟩
          let a := firstPiece.hit 2
          let b := lastPiece.hit 0
          let aSource := first.linearPosition source (firstPiece.sourceRows.get 2).val
          let bSource := first.linearPosition source (lastPiece.sourceRows.get 0).val
          if same : axisTag 0 aSource = axisTag 0 bSource then
            if inside : seamSlab.Contains (spatialCoordinate a.position) ∧
                seamSlab.Contains (spatialCoordinate b.position) then
              if different : a.face.val ≠ b.face.val then
                let sa := FaceSupport.inspect a.coordinates.val.val a.coordinates.val.property.1
                  a.coordinates.val.property.2
                let sb := FaceSupport.inspect b.coordinates.val.val b.coordinates.val.property.1
                  b.coordinates.val.property.2
                have exactMate := a.compatibleIn mesh b (fun equal => different (congrArg Fin.val equal))
                  sa sb ready subbox inside.1 inside.2 same
                match sa, sb with
                | .edge firstSlot _ _ _, .edge lastSlot _ _ _ =>
                  unless a.face.val = 79 ∧ b.face.val = 80 ∧ firstSlot.val = 2 ∧ lastSlot.val = 0 do
                    throw (IO.userError "The exact sphere hits changed their original opposite target slots.")
                  match FaceSupport.check mesh a.face b.face sa sb with
                  | .isFalse mismatch => (mismatch exactMate).elim
                  | .isTrue _ => pure ()
                | _, _ => throw (IO.userError "The retained sphere seam sample did not lie inside an original edge.")
                let coordinate := spatialCoordinate a.position
                let start : Fin 3 → Rational := fun axis => if axis = 0 then -(51 / 100) else coordinate axis
                let finish : Fin 3 → Rational := fun axis => if axis = 0 then -(5 / 4) else coordinate axis
                if endpoints : seamSlab.Contains start ∧ seamSlab.Contains finish then
                  let clock : Interval := ⟨0, 1, by decide +kernel⟩
                  let within : 0 ≤ clock.lower ∧ clock.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
                  let split := activeRefinedInput.partition.splitSegment last.proper start finish
                    (subbox.contains endpoints.1) (subbox.contains endpoints.2) clock (by decide +kernel) within
                  let slopes := SegmentSlopes.build last.sections split last.proper
                  have fixed (axis : Fin 3) (off : axis ≠ 0) : start axis = finish axis := by
                    unfold start finish
                    rw [ite_eq_right off, ite_eq_right off]
                  have ordered : AxisSlab.Ordered false (start 0) (finish 0) := by
                    change -(5 / 4 : Rational) < -(51 / 100)
                    decide +kernel
                  have positive := AxisSlab.positiveOn last.proper ready slopes endpoints.1 endpoints.2
                    within fixed ordered
                  match slopes.inspect with
                  | .invalid occurrence failed => (failed (positive occurrence)).elim
                  | .valid _ =>
                    unless 1 < split.clocks.intervals.length do
                      throw (IO.userError "The actual sphere slab segment no longer crosses several original cells.")
                else throw (IO.userError "The actual shared transverse point left the sphere slab.")
              else throw (IO.userError "The two retained hits collapsed to one target face.")
            else throw (IO.userError "The two genuine sphere target hits left the checked slab.")
          else throw (IO.userError "The two retained source rows lost their common transverse point.")
        else throw (IO.userError "The sphere arrangement lost its two original child triangles.")
      else throw (IO.userError "The independently refined sphere lost its original target occurrences.")
    else throw (IO.userError "The coarse sphere lost its original source occurrence.")
  else throw (IO.userError "The negative-x slab left the original sphere box.")

end TestPurelib.Geometry.ImplicitSphereTriangleTransfer
