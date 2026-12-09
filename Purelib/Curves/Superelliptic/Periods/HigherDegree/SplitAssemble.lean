module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Assemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bundle
public import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bilinear
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClosedLinearity
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SpanEnergy

/-! # Split source-wedge and period assembly from `RegionContactProofs` and `RegionEnergyProofs` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes
  (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint Triangulation triangleEdgeOccurrences
    triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure (chartBasisCornerValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank SourceContact SourceEdge)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)

/-- The source-wedge smallness condition at `stage` for basis pair `(first, last)` and target `target`. -/
@[expose] public def SourceWedgeSmallAt
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (first last : Fin g) (target : Rational) (stage : Nat) : Prop :=
  normSq (sumFin fun face => triangleWedgeArea
    ⟨chartBasisCornerValues finite closed ordSources capSources diskSources stage first face 0,
     chartBasisCornerValues finite closed ordSources capSources diskSources stage last face 0⟩
    ⟨chartBasisCornerValues finite closed ordSources capSources diskSources stage first face 1,
     chartBasisCornerValues finite closed ordSources capSources diskSources stage last face 1⟩
    ⟨chartBasisCornerValues finite closed ordSources capSources diskSources stage first face 2,
     chartBasisCornerValues finite closed ordSources capSources diskSources stage last face 2⟩) <
    (target / 4) / 4

section

variable {vertices finiteVertices sourceCount capCount diskCount : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  (closed : DiskClosure finite.attachment.indexed.triangulation words)

/-- Pure-geometry `Prop` bundle required by `sourceWedge_lt_of_valid` (independent of clocks, cuts, and sources). -/
public structure ClosedSurfaceWedgeProofs
    (fanN2 : Fin capCount → Nat) (fanN3 : (r : Fin capCount) → Fin (fanN2 r) → Nat)
    (fanOrdAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge sourceCount)
    (fanCapAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge (triangles r).length)
    (rimN2 : Fin diskCount → Nat)
    (rimOrdAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge sourceCount)
    (rimDiskAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge (closed.1.get c).1.length) : Prop where
  /-- Vertex embedding into the cap-attached surface is injective. -/
  embedInj : Function.Injective embed
  /-- No residual frame edge appears in reverse in the cap-attached finite surface. -/
  noRev : ∀ edge ∈ finite.attachment.indexed.triangulation.boundary,
    edge.reverse ∉ triangleEdgeOccurrences finite.attachment.indexed.triangulation.faces
  /-- Every directed edge occurrence in the closed surface is unique. -/
  unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup
  /-- Every mixed ordinary–cap contact arises from an indexed outer-fan pair. -/
  hFanLoc : ∀ (c : SourceContact finite.attachment.indexed.faces),
    c.left.source.val < sourceCount → sourceCount ≤ c.right.source.val →
    c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first →
    ∃ (r : Fin capCount) (i : Fin (fanN2 r)) (k : Fin (fanN3 r i)),
      c.left = finite.attachSource (fanOrdAt r i k) ∧
      c.right = finite.embedSource (.inr ⟨r, fanCapAt r i k⟩)
  /-- Every mixed finite–disk contact arises from an indexed infinity-rim pair. -/
  hRimLoc : ∀ (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces),
    contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first →
    ∀ (finSide diskSide : SourceEdge closed.2.val.attachment.triangles.length),
      (finSide = contact.left ∧ diskSide = contact.right) ∨
        (finSide = contact.right ∧ diskSide = contact.left) →
      finSide.source.val < finite.attachment.triangles.length →
      finite.attachment.triangles.length ≤ diskSide.source.val →
      ∃ (c : Fin diskCount) (p : Fin (rimN2 c)),
        finSide = closed.2.val.attachSource (finite.attachSource (rimOrdAt c p)) ∧
        diskSide = closed.2.val.embedSource (.inr ⟨c, rimDiskAt c p⟩)

end

set_option cleanup.letToHave false in
/-- Pure topological source-wedge smallness theorem from `FiniteWedgeValid`, `DiskWedgeValid`, and `RimWedgeValid`. -/
public theorem sourceWedge_lt_of_valid
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    (capIndexed : (row : Fin capCount) → Indexed (triangles row))
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (frameReord : EdgeReordering finite.attachment.indexed.triangulation.boundary (List.ofFn words).flatten)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    {fanN2 : Fin capCount → Nat} {fanN3 : (r : Fin capCount) → Fin (fanN2 r) → Nat}
    {fanOrdAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge sourceCount}
    {fanCapAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge (triangles r).length}
    {rimN2 : Fin diskCount → Nat}
    {rimOrdAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge sourceCount}
    {rimDiskAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge (closed.1.get c).1.length}
    {first last : Fin g} {target t : Rational} {stage : Nat}
    (hBudget : 2 * ((closed.2.val.attachment.triangles.length : Rational) ^ 2 * t) +
      4 * ((bank.entries.length : Rational) ^ 2 * t) +
      4 * ((pairing.pairs.length : Rational) ^ 2 * t) < (target / 4) / 4)
    {ordRead : Fin sourceCount → Canonical → PrimitivePoint}
    {capRead : (row : Fin capCount) → Fin (triangles row).length → Canonical → PrimitivePoint}
    {diskRead : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Canonical → PrimitivePoint}
    {ordPt : Fin sourceCount → Fin 3 → Canonical}
    {capPt : (row : Fin capCount) → Fin (triangles row).length → Fin 3 → Canonical}
    {diskPt : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Fin 3 → Canonical}
    {dOrd dCap dDisk : Nat}
    (hGeom : ClosedSurfaceWedgeProofs finite closed fanN2 fanN3 fanOrdAt fanCapAt rimN2 rimOrdAt rimDiskAt)
    (hFin : FiniteWedgeValid finite
      (fun st j => (ordSources j).1 st) (fun st j r => (capSources j r).1 st)
      fanN2 fanN3 fanOrdAt fanCapAt first last t stage
      ordRead capRead ordPt capPt dOrd dCap)
    (hDisk : DiskWedgeValid (fun row => closed.1.get row) (fun st j c => (diskSources j c).1 st)
      first last t stage diskRead diskPt dDisk)
    (hRim : RimWedgeValid (fun row => closed.1.get row) rimN2 rimOrdAt rimDiskAt t
      ordRead diskRead ordPt diskPt) :
    SourceWedgeSmallAt finite closed ordSources capSources diskSources first last target stage :=
  closedSurface_exists_depth_lt hGeom.embedInj finite capIndexed closed frameReord hGeom.noRev polygon hGeom.unique
    bank pairing emptyBoundary contacts originalContacts
    ((ordSources first).1 stage) ((ordSources last).1 stage)
    (fun r => (capSources first r).1 stage) (fun r => (capSources last r).1 stage)
    (fun c => (diskSources first c).1 stage) (fun c => (diskSources last c).1 stage)
    ordRead capRead diskRead ordPt capPt diskPt
    target t hBudget dOrd dCap dDisk
    hFin.1 hFin.2.1 hDisk.1 hFin.2.2.1 hFin.2.2.2.1
    fanN2 fanN3 fanOrdAt fanCapAt hGeom.hFanLoc hFin.2.2.2.2 hDisk.2
    rimN2 rimOrdAt rimDiskAt hGeom.hRimLoc hRim

set_option cleanup.letToHave false in
/-- Assemble `PurePeriods g` directly from contact/energy bundles and a pre-built source-wedge witness. -/
private def preparePeriodsFromSourceWedge
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    {ordSources : Fin g → ChartSourceFamily sourceCount}
    {capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length}
    {diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length}
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    (ordComb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3)
    (capComb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskComb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (capLoss : Fin capCount → Rational)
    (diskLoss : Nat → GaussianVector g → Fin diskCount → Rational)
    (contactProofs : RegionContactProofs finite closed polygon ordSources capSources diskSources bank contacts)
    (energyProofs : RegionEnergyProofs finite closed ordSources capSources diskSources
      ordFloor ordComb capComb diskComb capLoss diskLoss)
    (sourceWedgeSmall : ∀ (first last : Fin g) (target : Rational), 0 < target → ∀ floor : Nat,
      { stage : Nat // floor ≤ stage ∧
        SourceWedgeSmallAt finite closed ordSources capSources diskSources first last target stage }) :
    PurePeriods g :=
  let basisSpan := closedBasisSpan finite closed ordSources capSources diskSources
  let basisSpanPaid := closedBasisSpan_paid finite closed ordSources capSources diskSources
  let uniformSpan := normalizedCombinationSpan g basisSpan
  let combValues (stage : Nat) (c : GaussianVector g) :=
    closed.2.val.cornerValues (finite.cornerValues (ordComb stage c) (capComb stage c)) (diskComb stage c)
  let combLinear (stage : Nat) (c : GaussianVector g) (face : Fin closed.2.val.attachment.triangles.length)
      (first last : Fin 3) :=
    closedCorner_increment_linear finite closed c (ordComb stage c) (capComb stage c) (diskComb stage c)
      (fun j => (ordSources j).1 stage)
      (fun j r => (capSources j r).1 stage)
      (fun j r => (diskSources j r).1 stage)
      (energyProofs.ordLinear stage c) (energyProofs.capLinear stage c) (energyProofs.diskLinear stage c)
      face first last
  let combSpanPaid (stage : Nat) (c : GaussianVector g) (hUnit : ∀ j, normSq (c j) ≤ 2)
      (face : Fin closed.2.val.attachment.triangles.length) (first last : Fin 3) :=
    normalizedCombinationSpan_paid (basisSpanPaid stage) hUnit (combValues stage c) (combLinear stage c)
      face first last
  let energy := prepareHigherDegreeEnergy finite closed polygon cycles count
    ordSources capSources diskSources bank contacts contactProofs.basisMismatch contactProofs.basisExposed
    ordFloor ordFloorPos uniformSpan combValues combLinear combSpanPaid
    (fun stage c nz unit normGe area evaluated hBk hExp =>
      closedHandleEnergy_of_regionBounds finite closed polygon
        (ordComb stage c) (capComb stage c) (diskComb stage c)
        ordFloor ordFloorPos capLoss (diskLoss stage c)
        (energyProofs.hOrdPaid stage c nz unit normGe)
        (energyProofs.hCapPaid stage c unit)
        (energyProofs.hDiskPaid stage c unit)
        energyProofs.hCapSum (energyProofs.hDiskSum stage c unit) (combSpanPaid stage c unit)
        cycles.2.1 area evaluated contacts bank hBk hExp)
  let periodRelation := higherDegree_periodRelation polygon cycles count
    (chartBasisCornerValues finite closed ordSources capSources diskSources)
    energy bank contacts contactProofs.basisMismatch contactProofs.basisExposed
    basisSpan basisSpanPaid sourceWedgeSmall
  let symmetry := higherDegree_omega_symmetric polygon cycles count
    (chartBasisCornerValues finite closed ordSources capSources diskSources)
    energy periodRelation
  {
    aMatrix := energy.aMatrix
    bMatrix := energy.bMatrix
    rawEnergy := energy.rawEnergy
    aBound := energy.aBound
    bBound := energy.bBound
    scalarFloor := energy.scalarFloor
    normalized :=
      { aInverse := energy.aInverse
        omega := energy.omega
        omega_eq := energy.omega_eq
        synchronized := energy.synchronized
        periodRelation := periodRelation
        symmetry := symmetry }
  }

section

variable {vertices finiteVertices sourceCount capCount diskCount g : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  (closed : DiskClosure finite.attachment.indexed.triangulation words)
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SinglePolygon forest)
  {pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}

/-- Combined contact, energy, and source-wedge `Prop` bundle for closed-surface period assembly. -/
public structure ClosedSurfacePeriodProofs
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (ordFloor : Rational)
    (ordComb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3)
    (capComb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskComb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (capLoss : Fin capCount → Rational)
    (diskLoss : Nat → GaussianVector g → Fin diskCount → Rational)
    (wedgeStage : Fin g → Fin g → (target : Rational) → 0 < target → Nat → Nat) : Prop where
  /-- Contact-mismatch bounds on internal and exposed seams. -/
  contact : RegionContactProofs finite closed polygon ordSources capSources diskSources bank contacts
  /-- Linearity and energy-reserve bounds across ordinary, cap, and disk regions. -/
  energy : RegionEnergyProofs finite closed ordSources capSources diskSources
    ordFloor ordComb capComb diskComb capLoss diskLoss
  /-- The selected source-wedge stage is at least the requested floor. -/
  wedgeFloor : ∀ first last target (ht : 0 < target) floor, floor ≤ wedgeStage first last target ht floor
  /-- Source-wedge smallness at `wedgeStage`. -/
  wedgeSmall : ∀ first last target (ht : 0 < target) floor,
    SourceWedgeSmallAt finite closed ordSources capSources diskSources first last target
      (wedgeStage first last target ht floor)

end

set_option cleanup.letToHave false in
/-- Assemble `PurePeriods g` from a single `ClosedSurfacePeriodProofs` bundle. -/
public def preparePeriodsFromAllProofs
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    {ordSources : Fin g → ChartSourceFamily sourceCount}
    {capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length}
    {diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length}
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    {ordComb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3}
    {capComb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3}
    {diskComb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3}
    {capLoss : Fin capCount → Rational}
    {diskLoss : Nat → GaussianVector g → Fin diskCount → Rational}
    {wedgeStage : Fin g → Fin g → (target : Rational) → 0 < target → Nat → Nat}
    (allProofs : ClosedSurfacePeriodProofs finite closed polygon ordSources capSources diskSources bank contacts
      ordFloor ordComb capComb diskComb capLoss diskLoss wedgeStage) :
    PurePeriods g :=
  preparePeriodsFromSourceWedge finite closed polygon cycles count bank contacts ordFloor ordFloorPos
    ordComb capComb diskComb capLoss diskLoss allProofs.contact allProofs.energy
    (fun first last target targetPos floor =>
      ⟨wedgeStage first last target targetPos floor,
       allProofs.wedgeFloor first last target targetPos floor,
       allProofs.wedgeSmall first last target targetPos floor⟩)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
