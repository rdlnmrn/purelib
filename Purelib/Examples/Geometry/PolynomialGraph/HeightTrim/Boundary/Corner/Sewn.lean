module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Calibration
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Corner
-- Both the original oriented label table and the exact exterior positions are retained by the layout.
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Tactic.Ring

/-! # The actual exterior corner vertices of the sewn height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

attribute [local irreducible] sewnDiskLayout

/-- Address one of the six original oriented exterior occurrences. -/
@[expose] public def sewnDiskSlot (index : Fin 6) :
    Fin (saved.sewnDiskLayout proper).triangulation.boundary.length :=
  ⟨index.val, (saved.sewnDiskBoundary_size proper).symm ▸ index.isLt⟩

/-- The original checked nominal edge at one of the six actual exterior occurrences. -/
@[expose] public def sewnDiskSlotEdge (index : Fin 6) : OrientedEdge 6 :=
  diskFaces.boundary.get ⟨index.val, (show diskFaces.boundary.length = 6 by decide +kernel).symm ▸ index.isLt⟩

/-- The positive walk goes from one actual directed occurrence to the one with its same finish vertex. -/
@[expose] public def sewnDiskNext (index : Fin 6) : Fin 6 :=
  if index = 0 then 3
  else if index = 1 then 2
  else if index = 2 then 0
  else if index = 3 then 4
  else if index = 4 then 5
  else 1

/-- Read the retained nominal endpoints in the original checked layout. -/
private theorem sewnDiskSlot_edge (index : Fin 6) :
    (saved.sewnDiskLayout proper).triangulation.boundary.get (saved.sewnDiskSlot proper index) =
      sewnDiskSlotEdge index := by
  have select (bound : index.val < diskFaces.boundary.length) :
      diskFaces.boundary.get ⟨index.val, bound⟩ = sewnDiskSlotEdge index := by
    unfold sewnDiskSlotEdge
    rfl
  have original : (saved.sewnDiskSlot proper index).val = index.val := rfl
  exact saved.sewnDiskBoundary_edge proper index.val (saved.sewnDiskSlot proper index) original
    (sewnDiskSlotEdge index) select

/-- The retained exterior successor agrees with the actual six original directed slots. -/
public theorem sewnDiskSlot_next
    (jets : Sewing.BoundaryJets (saved.sewnDiskPreparation proper) (saved.sewnDiskRegion proper).accepted)
    (index : Fin 6) :
    jets.boundary.traversal.forward (saved.sewnDiskSlot proper index) =
      saved.sewnDiskSlot proper (sewnDiskNext index) := by
  let previous := saved.sewnDiskSlot proper index
  let next := jets.boundary.traversal.forward previous
  let size := saved.sewnDiskBoundary_size proper
  let following : Fin 6 := ⟨next.val, Eq.mp (congrArg (fun count => next.val < count) size) next.isLt⟩
  have same : saved.sewnDiskSlot proper following = next := Fin.ext rfl
  have endpoints := jets.boundary.traversal_endpoints previous
  let word := (saved.sewnDiskLayout proper).triangulation.boundary
  have original : (word.get next).start = (word.get previous).finish := by
    exact endpoints
  change ((saved.sewnDiskLayout proper).triangulation.boundary.get next).start =
    ((saved.sewnDiskLayout proper).triangulation.boundary.get previous).finish at original
  rw [← same, saved.sewnDiskSlot_edge proper following, saved.sewnDiskSlot_edge proper index] at original
  have follows : ∀ i : Fin 6, (sewnDiskSlotEdge (sewnDiskNext i)).start = (sewnDiskSlotEdge i).finish :=
    by decide +kernel
  have unique : ∀ i j : Fin 6, (sewnDiskSlotEdge i).start = (sewnDiskSlotEdge j).start → i = j :=
    by decide +kernel
  exact same.symm.trans (congrArg (saved.sewnDiskSlot proper) (unique _ _ (original.trans (follows index).symm)))

/-- The retained corner point is the original finish vertex of its actual incoming exterior occurrence. -/
public theorem sewnDiskSlot_cornerPoint
    (jets : Sewing.BoundaryJets (saved.sewnDiskPreparation proper) (saved.sewnDiskRegion proper).accepted)
    (index : Fin 6) :
    jets.cornerPoint (saved.sewnDiskSlot proper index) = saved.sewnDiskPoints (sewnDiskSlotEdge index).finish := by
  let slot := saved.sewnDiskSlot proper index
  let layout := saved.sewnDiskLayout proper
  let jet := jets.edges.get slot
  let unpack (point : Canonical) : Point Rational := ⟨point.re, point.im⟩
  have actual := Sewing.EdgeJet.point layout (layout.incidence.property.boundaryCorner slot)
    jet 1 (by decide +kernel) le_rfl
  change unpack (jet.curve.point 1) = saved.sewnDiskPoints (sewnDiskSlotEdge index).finish
  refine (congrArg unpack actual).trans ?_
  change layout.boundaryCurve slot 1 = _
  rw [saved.sewnDiskBoundary_eq proper slot 1 (by decide +kernel) le_rfl]
  dsimp only
  rw [saved.sewnDiskSlot_edge proper index]
  change truncationLift (affineCombination (1 - 1) (saved.sewnDiskParameter (sewnDiskSlotEdge index).start)
    1 (saved.sewnDiskParameter (sewnDiskSlotEdge index).finish)) =
      truncationLift (saved.sewnDiskParameter (sewnDiskSlotEdge index).finish)
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
