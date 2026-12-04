module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Topology.Surface.Triangulation.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (BoundaryCache)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Jacobian.Boundary.PhysicalSources

/-- The original retained path keeps its actual boundary vertex and both checked link endpoints. -/
private abbrev Path (cell : Fin Quadrilateral.disk.boundary.length) :=
  Purelib.Topology.Surface.Triangulation.Incidence.Path Quadrilateral.surface.incidence
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).first
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).last

/-- The actual supplied transport keeps that same original path word, without a second matrix product. -/
private def Retained (cell : Fin Quadrilateral.disk.boundary.length) :=
  Seam.Transport Crossings.bank (Seam.Word.ofPath (BoundaryWord.paths.get cell))

/-- Only the exact saved word equation reindexes the complete original transport payload. -/
private def retained (cell : Fin Quadrilateral.disk.boundary.length) : Retained cell :=
  Eq.ndrec (motive := fun word => Seam.Transport Crossings.bank word)
    (BoundaryWord.transports.get cell) (BoundaryWord.word_original cell)

/-- The new original boundary-cache bank retains each same bounded open link and genuine surface vertex. -/
@[expose] public def Cache (cell : Fin Quadrilateral.disk.boundary.length) :=
  BoundaryCache Crossings.bank (Quadrilateral.surface.boundaryFinish cell).val
    (Quadrilateral.surface.boundaryFinish cell).property

/-- Build only absent corner, reversal and face-half caches around the same retained paths and matrix transports. -/
public def caches : DependentVector Cache := .ofFn fun cell =>
  BoundaryCache.ofPath Crossings.bank (Quadrilateral.surface.boundaryFinish cell).val
    (Quadrilateral.surface.boundaryFinish cell).property (BoundaryWord.paths.get cell)
    (BoundaryWord.path_original cell) (retained cell)

/-- The exact supplied-path factory equation binds every newly computed cache and each retained original input. -/
private theorem cache_original (cell : Fin Quadrilateral.disk.boundary.length) : caches.get cell =
    BoundaryCache.ofPath Crossings.bank (Quadrilateral.surface.boundaryFinish cell).val
      (Quadrilateral.surface.boundaryFinish cell).property (BoundaryWord.paths.get cell)
      (BoundaryWord.path_original cell) (retained cell) :=
  DependentVector.ofFn_get _ cell

/-- Read the same complete retained cache through the original boundary-indexed operation family. -/
@[expose] public def cached (cell : Fin Quadrilateral.disk.boundary.length) : Cache cell := caches.get cell

/-- The supplied original path is retained literally by the completed boundary cache. -/
private theorem cached_path (cell : Fin Quadrilateral.disk.boundary.length) :
    BoundaryCache.path (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell) =
      BoundaryWord.paths.get cell :=
  (congrArg (fun actual : Cache cell => BoundaryCache.path
      (openLink := (Quadrilateral.surface.boundaryFinish cell).property) actual) (cache_original cell)).trans
    (BoundaryCache.ofPath_path Crossings.bank (Quadrilateral.surface.boundaryFinish cell).val
      (Quadrilateral.surface.boundaryFinish cell).property (BoundaryWord.paths.get cell)
      (BoundaryWord.path_original cell) (retained cell))

/-- Compute only the missing true outgoing-based geometric corner and half-turn payloads once. -/
@[expose] public def corners := BoundaryCache.physicalCorners cached

/-- Compute only the missing incoming-tangent seam coordinates using the same genuine original angular Arc bank. -/
@[expose] public def coordinates := BoundaryCache.seamCoordinates cached BoundaryWord.arcs

/-- The nominal rows retain the actual native reference rays, source link and independent seam/corner inventories. -/
@[expose] public def rows := BoundaryCache.rows cached rays ray_original corners coordinates

/-- The nominal component uses the same retained nonempty boundary traversal, cut and checked cyclic order. -/
@[expose] public def component := BoundaryCache.component common.positive rays ComponentSources.boundary
  ComponentSources.component ComponentSources.cut rows

/-- Every nominal row retains its independent seam lift and true original boundary-corner contribution. -/
private theorem component_turn : component.2.2.turn = Lifted.compose
    (Lifted.sum common.positive (fun target =>
      (coordinates.get (ComponentSources.boundary.traversal.backward target)).2.turn)
      (ComponentSources.component.orbit.nodesAfter ComponentSources.cut))
    (Lifted.sum common.positive (fun target =>
      (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (Quadrilateral.surface.boundaryFinish
          (ComponentSources.boundary.traversal.backward target)).val).evaluate common)
      (ComponentSources.component.orbit.nodesAfter ComponentSources.cut)) :=
  BoundaryCache.component_rows_turn cached rays ray_original corners coordinates ComponentSources.boundary
    ComponentSources.component ComponentSources.cut

/-- Erased word reindexing keeps the entire same original retained transport pointer. -/
private theorem retained_original (cell : Fin Quadrilateral.disk.boundary.length) :
    HEq (retained cell) (BoundaryWord.transports.get cell) := by
  have transported {first last : Fin 2} {left right : Seam.Word common first last}
      (same : left = right) (value : Seam.Transport Crossings.bank left) :
      HEq (Eq.ndrec (motive := fun word => Seam.Transport Crossings.bank word) value same) value := by
    cases same
    rfl
  exact transported (BoundaryWord.word_original cell) (BoundaryWord.transports.get cell)

/-- The opaque boundary producer retains the actual saved complete transport through its unchanged original path. -/
private theorem cached_transport (cell : Fin Quadrilateral.disk.boundary.length) :
    HEq (BoundaryCache.transport (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell))
      (retained cell) := by
  dsimp only [cached]
  rewrite [cache_original]
  exact BoundaryCache.ofPath_transport Crossings.bank (Quadrilateral.surface.boundaryFinish cell).val
    (Quadrilateral.surface.boundaryFinish cell).property (BoundaryWord.paths.get cell)
    (BoundaryWord.path_original cell) (retained cell)

/-- Each actual retained seam row is the original boundary-link constructor for the same nominal cache payloads. -/
public theorem row_original (cell : Fin Quadrilateral.disk.boundary.length) : BoundaryWord.rows.get cell =
    Seam.Transport.boundaryLink Crossings.bank cell
      (Seam.Word.ofPath (BoundaryCache.path
        (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell)))
      (BoundaryCache.transport (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell)) := by
  have word : BoundaryWord.words.get cell = Seam.Word.ofPath (BoundaryCache.path
      (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell)) :=
    (BoundaryWord.word_original cell).trans
      (congrArg (fun actual : Path cell => Seam.Word.ofPath actual) (cached_path cell)).symm
  have payload := (retained_original cell).symm.trans (cached_transport cell).symm
  have adopted {left right : Seam.Word common
      (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).first.face
      (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).last.face}
      (same : left = right) (first : Seam.Transport Crossings.bank left) (last : Seam.Transport Crossings.bank right)
      (samePayload : HEq first last) :
      Seam.Transport.boundaryLink Crossings.bank cell left first =
        Seam.Transport.boundaryLink Crossings.bank cell right last := by
    cases same
    cases samePayload
    rfl
  exact (BoundaryWord.row_original cell).trans
    (adopted word (BoundaryWord.transports.get cell)
      (BoundaryCache.transport
        (openLink := (Quadrilateral.surface.boundaryFinish cell).property) (cached cell)) payload)

/-- The nominal component's actual turn keeps the full original developed seam and all boundary-corner occurrences.

The seam row identification is the exact retained constructor equation.
No source output, Euler value, coordinate closure or winding balance is
supplied to this geometric composition.
-/
public theorem developed_turn : component.2.2.turn = Lifted.compose
    (BoundaryWord.component.2.1.displacement BoundaryWord.arcs)
    (Lifted.sum common.positive (fun target =>
      (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (Quadrilateral.surface.boundaryFinish
          (ComponentSources.boundary.traversal.backward target)).val).evaluate common)
      (ComponentSources.component.orbit.nodesAfter ComponentSources.cut)) :=
  BoundaryCache.component_rows_seam cached BoundaryWord.arcs rays ray_original corners
    BoundaryWord.rows row_original ComponentSources.boundary ComponentSources.component ComponentSources.cut

/-- The completed nominal component retains exactly its original row-point word in the actual checked boundary order. -/
private theorem component_points : component.2.1 =
    ((ComponentSources.component.orbit.nodesAfter ComponentSources.cut).map
      (fun target => (rows.get (ComponentSources.boundary.traversal.backward target)).1)).flatten :=
  BoundaryCache.component_points common.positive rays ComponentSources.boundary
    ComponentSources.component ComponentSources.cut rows

end Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
