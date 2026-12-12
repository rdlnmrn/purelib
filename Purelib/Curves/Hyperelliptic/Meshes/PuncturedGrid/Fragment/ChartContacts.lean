module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Clearance.Box.Region

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.EndpointSheets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshFaceEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Curves.Hyperelliptic.Integration.PreparedQueryNegation
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.Continuation.ClearBoxPaths
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.EdgeSides
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedEdgeFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots
open Purelib.Roots.Continuation

open Purelib

open Purelib.Approximation

open Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.EndpointSheets

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries

open Purelib.Geometry

open Purelib.Polynomial.Clearance.Box

open Purelib.Polynomial.Geometry

open Purelib.Polynomial.Geometry.ClearPath

open Purelib.Curves.Hyperelliptic.Integration.PreparedQueryNegation

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Roots.Continuation.ClearBoxPaths

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Topology

public section

/-!
# One retained path for matching original chart transitions

Two transitions of the same actual chart pair lie in the intersection of
those two clear rectangles. Prepare one finite path in that intersection,
starting with the original first transition's query owner. Both face entries
reuse that owner and the same parent cache; their sheets are inherited.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.ChartContacts.Route

open Purelib.Roots.Continuation.ClearBoxPaths (Route)

/-- The coordinate connector also stays in any other rectangle containing both endpoints. Its original clearance and
preparation remain unchanged. -/
theorem build_inBox {polynomial : GaussianPolynomial} {box other : Rational.Box}
    (clearance : Region.RegionClearance polynomial box)
    (start finish : Data.Gaussian.Basic.Canonical) (first : box.Contains start) (last : box.Contains finish)
    (otherFirst : other.Contains start) (otherLast : other.Contains finish) :
    (Route.build clearance start finish first last).path.InBox other := by
  unfold Route.build
  split
  · rename_i equal
    subst finish
    exact otherFirst
  · dsimp only
    split
    · exact ⟨otherFirst, otherLast⟩
    · split
      · exact ⟨otherFirst, otherLast⟩
      · exact ⟨otherFirst, ⟨otherLast.1, otherLast.2.1, otherFirst.2.2⟩, otherLast⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.ChartContacts.Route

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.ChartContacts.LiftedFragment

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes (Reached)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords (LiftedFragment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings (chart)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames base.bank.grid} {vertices :
    Roots.SquareRoot.Grid.LiftedVertices.VertexBank base.bank.grid} {edges :
    Roots.SquareRoot.Grid.RootEdgeBank frames}
  {source : Differential genus} {axes :
    PrimitiveAxes base.bank.grid}
  {domains : FaceDomainBank frames
    base.faces.regulars} {mesh : LiftedMesh vertices edges base.faces}
  {count : Nat} {target : Data.Rat.Fraction.Rational}

/-- The actual original prepared query owner at the retained fragment's last point. -/
@[expose] def finishOwner (piece : RootedWords.LiftedFragment axes domains mesh source count target) :
  Owner (curve.polynomial.eval piece.last) :=
  PreparedEdge.ownerAtPoint piece.parent.edge piece.interval.upper piece.occurrence.finishInside piece.last
    piece.fragment.located.last_eq.symm

/-- The last-point query owner has exactly the original retained fragment's final root name. -/
theorem finishOwner_name (piece : RootedWords.LiftedFragment axes domains mesh source count target) :
    OwnerTraceReadings.ownerName
      (LiftedFragment.finishOwner piece) =
      piece.lastName := PreparedEdge.ownerAtPoint_name ..

/-- The retained fragment's last point lies in its actual located regular face box. -/
public theorem last_inside (piece : RootedWords.LiftedFragment axes domains mesh source count target) :
    piece.fragment.face.located.face.cell.box.Contains piece.last := by
  rw [piece.fragment.face.located.cell_eq]
  exact piece.fragment.last_inside

/-- The retained fragment's first point lies in its actual located regular face box. -/
public theorem first_inside (piece : RootedWords.LiftedFragment axes domains mesh source count target) :
    piece.fragment.face.located.face.cell.box.Contains piece.first := by
  rw [piece.fragment.face.located.cell_eq]
  exact piece.fragment.first_inside

/-- Equality of the retained chart identities gives equality of their original located regular faces. -/
theorem face_eq_of_chart {first last : RootedWords.LiftedFragment axes domains mesh source count target}
    (equal : SeamReadings.chart first = SeamReadings.chart last) : first.fragment.face.located.face =
      last.fragment.face.located.face :=
  first.fragment.face.located.indexed.symm.trans
    ((congrArg (fun index : Fin base.faces.regulars.length => base.faces.regulars[index.val])
      (congrArg Prod.fst equal)).trans last.fragment.face.located.indexed)

/-- Shared-cache, sheet, domain, and chart-identity laws for one side of a `ChartContact`. -/
structure ChartContactSideLaws
    {first : RootedWords.LiftedFragment axes domains mesh source count target}
    (last : RootedWords.LiftedFragment axes domains mesh source count target)
    {ambient : Rational.Box} {start finish : Gaussian}
    {path : Polynomial.Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    {prepared : CoveredTracedPath path owner}
    (cache : ParentCache prepared source 0)
    (entered : EnteredPath ((RegularPrimitiveFragment.domainCache first.fragment domains)).models
      prepared source 0) : Prop where
  /-- The entered path reuses the exact shared original parent cache. -/
  cache_eq : entered.cache = cache
  /-- The entered path retains the actual original fragment's assigned sheet. -/
  sheet_eq : entered.entry.sheet = first.assigned.entry.sheet
  /-- The entered path retains the original assigned numerical domain. -/
  domain_eq : HEq entered.domain first.assigned.domain
  /-- Both original transitions on this side have the same retained chart identity. -/
  same_chart : SeamReadings.chart first = SeamReadings.chart last

/-- Owner, left/right side-inheritance, and seam-endpoint coordinate laws for `ChartContact`. -/
structure ChartContactLaws
    {firstLeft firstRight : RootedWords.LiftedFragment axes domains mesh source count target}
    (lastLeft lastRight : RootedWords.LiftedFragment axes domains mesh source count target)
    {ambient : Rational.Box} {finish : Gaussian}
    {path : Polynomial.Geometry.ClearPath curve.polynomial ambient firstLeft.last finish}
    (owner : Owner (curve.polynomial.eval firstLeft.last))
    {prepared : CoveredTracedPath path owner}
    (cache : ParentCache prepared source 0)
    (left : EnteredPath ((RegularPrimitiveFragment.domainCache firstLeft.fragment domains)).models
      prepared source 0)
    (right : EnteredPath ((RegularPrimitiveFragment.domainCache firstRight.fragment domains)).models
      prepared source 0) : Prop where
  /-- The contact owner is exactly the original fragment's final prepared query owner. -/
  owner_eq : owner = LiftedFragment.finishOwner firstLeft
  /-- Cache, sheet, domain, and chart-identity laws for the left entered path. -/
  leftLaws : ChartContactSideLaws lastLeft cache left
  /-- Cache, sheet, domain, and chart-identity laws for the right entered path. -/
  rightLaws : ChartContactSideLaws lastRight cache right
  /-- The first original left endpoint equals the first right starting coordinate. -/
  first_coordinate : firstLeft.last = firstRight.first
  /-- The last original left endpoint equals the last right starting coordinate. -/
  last_coordinate : lastLeft.last = lastRight.first

/-- Shared preparation and both expensive entered-path meshes are cached. Domain and sheet certificates tie them to the
original numerical bank. -/
structure ChartContact
    (firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target) : Type 2 where
  /-- The retained original query owner at the first left transition's last point. -/
  owner : Owner (curve.polynomial.eval firstLeft.last)
  /-- The actual retained clear connector in the original left face rectangle. -/
  route : ClearBoxPaths.Route curve.polynomial
    firstLeft.fragment.face.located.face.cell.box firstLeft.last lastLeft.last
  /-- The shared covered connector preparation starting at the original retained query owner. -/
  prepared : CoveredTracedPath route.path owner
  /-- The single retained parent cache shared by both entered connector paths. -/
  cache : ParentCache prepared source 0
  /-- The cached entered connector path in the original left chart's models. -/
  left : EnteredPath ((RegularPrimitiveFragment.domainCache firstLeft.fragment domains)).models
    prepared source 0
  /-- The cached entered connector path in the original right chart's models. -/
  right : EnteredPath ((RegularPrimitiveFragment.domainCache firstRight.fragment domains)).models
    prepared source 0
  /-- Owner, cache, sheet, domain, chart-identity, and endpoint laws for this contact. -/
  laws : ChartContactLaws lastLeft lastRight owner cache left right

constructive_injectivity ChartContact

namespace ChartContact

/-- The contact owner is exactly the original fragment's final prepared query owner. -/
theorem owner_eq
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    contact.owner = LiftedFragment.finishOwner firstLeft :=
  contact.laws.owner_eq

/-- The left entered path reuses the exact shared original parent cache. -/
theorem left_cache
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    contact.left.cache = contact.cache :=
  contact.laws.leftLaws.cache_eq

/-- The right entered path reuses the exact shared original parent cache. -/
theorem right_cache
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    contact.right.cache = contact.cache :=
  contact.laws.rightLaws.cache_eq

/-- The left path retains the actual original fragment's assigned sheet. -/
theorem left_sheet
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    contact.left.entry.sheet = firstLeft.assigned.entry.sheet :=
  contact.laws.leftLaws.sheet_eq

/-- The right path retains the actual original fragment's assigned sheet. -/
theorem right_sheet
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    contact.right.entry.sheet = firstRight.assigned.entry.sheet :=
  contact.laws.rightLaws.sheet_eq

/-- The left path retains the original assigned numerical domain. -/
theorem left_domain
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    HEq contact.left.domain firstLeft.assigned.domain :=
  contact.laws.leftLaws.domain_eq

/-- The right path retains the original assigned numerical domain. -/
theorem right_domain
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    HEq contact.right.domain firstRight.assigned.domain :=
  contact.laws.rightLaws.domain_eq

/-- Both original left transitions have the same retained chart identity. -/
theorem same_left
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    SeamReadings.chart firstLeft = SeamReadings.chart lastLeft :=
  contact.laws.leftLaws.same_chart

/-- Both original right transitions have the same retained chart identity. -/
theorem same_right
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    SeamReadings.chart firstRight = SeamReadings.chart lastRight :=
  contact.laws.rightLaws.same_chart

/-- The first original left endpoint equals the first right starting coordinate. -/
theorem first_coordinate
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    firstLeft.last = firstRight.first :=
  contact.laws.first_coordinate

/-- The last original left endpoint equals the last right starting coordinate. -/
theorem last_coordinate
    {firstLeft firstRight lastLeft lastRight :
      RootedWords.LiftedFragment axes domains mesh source count target}
    (contact : ChartContact firstLeft firstRight lastLeft lastRight) :
    lastLeft.last = lastRight.first :=
  contact.laws.last_coordinate

/-- Prepare one connector in both original chart rectangles using the retained first query owner.

Both entered paths share its original preparation and parent cache; supplied root-name agreement transports the right
sheet without rebuilding its domain. -/
@[expose] def build (firstLeft firstRight lastLeft lastRight : RootedWords.LiftedFragment axes domains mesh source count
  target)
    (firstCoordinate : firstLeft.last = firstRight.first) (lastCoordinate : lastLeft.last = lastRight.first)
    (firstRoots : Nonempty (NamedEquivalent firstLeft.lastName firstRight.firstName))
    (sameLeft : SeamReadings.chart firstLeft = SeamReadings.chart lastLeft) (sameRight : SeamReadings.chart firstRight =
      SeamReadings.chart lastRight) :
    ChartContact firstLeft firstRight
      lastLeft lastRight := by
  let leftFace := firstLeft.fragment.face.located.face
  let rightFace := firstRight.fragment.face.located.face
  have leftStart : leftFace.cell.box.Contains firstLeft.last :=
    LiftedFragment.last_inside firstLeft
  have leftFinish : leftFace.cell.box.Contains lastLeft.last := by
    rw [show leftFace = lastLeft.fragment.face.located.face from
      LiftedFragment.face_eq_of_chart sameLeft]
    exact LiftedFragment.last_inside lastLeft
  have rightStart : rightFace.cell.box.Contains firstLeft.last := firstCoordinate.symm ▸
    LiftedFragment.first_inside firstRight
  have rightFinish : rightFace.cell.box.Contains lastLeft.last := by
    rw [show rightFace = lastRight.fragment.face.located.face from
      LiftedFragment.face_eq_of_chart sameRight,
      lastCoordinate]
    exact LiftedFragment.first_inside lastRight
  let owner := LiftedFragment.finishOwner firstLeft
  let route := Route.build leftFace.clearance firstLeft.last lastLeft.last leftStart leftFinish
  let prepared := CoveredTracedPath.build route.path route.within owner
  let cache := ParentCache.build prepared source 0
  let leftEntry : FaceModels.Entry ((RegularPrimitiveFragment.domainCache firstLeft.fragment domains)).models
    firstLeft.last owner :=
    ⟨firstLeft.assigned.entry.sheet, SheetEntry.finish_query_reached firstLeft.assigned
      firstLeft.occurrence.finishInside⟩
  let rightEntry : FaceModels.Entry ((RegularPrimitiveFragment.domainCache firstRight.fragment domains)).models
    firstLeft.last owner :=
    ⟨firstRight.assigned.entry.sheet, by
      have reached := SheetEntry.first_query_reached firstRight.assigned
      obtain ⟨roots⟩ := firstRoots
      have equivalent : NamedEquivalent
          (OwnerTraceReadings.ownerName (PreparedEdge.ownerAtPoint firstRight.parent.edge firstRight.interval.lower
            firstRight.assigned.fractionInside
            firstRight.first firstRight.fragment.located.first_eq.symm)) (OwnerTraceReadings.ownerName owner) := by
        have sourceName := PreparedEdge.ownerAtPoint_name firstRight.parent.edge firstRight.interval.lower
          firstRight.assigned.fractionInside firstRight.first firstRight.fragment.located.first_eq.symm
        have targetName := LiftedFragment.finishOwner_name firstLeft
        exact NamedEquivalent.transport sourceName.symm targetName.symm roots.symm
      exact reached.append (Reached.ofEquivalentAt firstCoordinate.symm equivalent)⟩
  let left := EnteredPath.ofEntry leftEntry firstLeft.assigned.domain prepared
    (InBox.ofWithin route.path route.within leftStart) source 0 cache
  let right := EnteredPath.ofEntry rightEntry firstRight.assigned.domain prepared
    (Route.build_inBox leftFace.clearance _ _ leftStart
      leftFinish rightStart rightFinish) source 0 cache
  exact ⟨owner, route, prepared, cache, left, right,
    ⟨rfl, ⟨rfl, rfl, HEq.rfl, sameLeft⟩, ⟨rfl, rfl, HEq.rfl, sameRight⟩,
      firstCoordinate, lastCoordinate⟩⟩

end ChartContact
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.ChartContacts.LiftedFragment
