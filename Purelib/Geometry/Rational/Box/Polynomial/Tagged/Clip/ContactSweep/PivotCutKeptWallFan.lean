module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWall
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Gluing

/-! # Replay a kept wall through the original radial of two adjacent fan triangles -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Triangulation
open Insertion (oldVertex newVertex)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} (wall : cut.KeptWall)
variable {vertices faces : Nat} {owner : Triangulation vertices (faces + 1)}
variable {gluing : Gluing owner} (checked : Incidence gluing) (points : Fin vertices → Canonical)

/-- The old kept side and old contour side are consecutive across one actual original fan radial. -/
@[expose] public def FanFits (_wall : cut.KeptWall) (first second : Fin owner.boundary.length)
    (radial : Fin owner.internalEdges.length) (reversed : Bool) : Prop :=
  let earlier := checked.corner (.boundary first)
  let later := checked.corner (.boundary second)
  second ≠ first ∧
    checked.slot earlier.next = .interior radial reversed ∧
    checked.slot later.previous = .interior radial (!reversed) ∧
    points earlier.vertex = cut.parentVertex 0 ∧
    points earlier.next.vertex = cut.parentVertex 3 ∧
    points later.vertex = cut.parentVertex 3 ∧ points later.next.vertex = cut.parentVertex 1

/-- All fan attachment comparisons are exact checked occurrence or coordinate equalities. -/
private def decideFanFits (first second : Fin owner.boundary.length)
    (radial : Fin owner.internalEdges.length) (reversed : Bool) :
    Decidable (wall.FanFits checked points first second radial reversed) := by
  unfold FanFits
  dsimp only
  infer_instance

/-- The wall cuts the original physical radial at this exact rational parameter. -/
public def crossingTime (first : Fin owner.boundary.length) : Rational :=
  let corner := (checked.corner (.boundary first)).next
  let start := axis.read (points corner.vertex)
  let finish := axis.read (points corner.next.vertex)
  (axis.read cut.wallBase - start) / (finish - start)

/-- Keep the original directed radial and its actual affine wall intersection. -/
public def crossingPoint (first : Fin owner.boundary.length) (time : Rational) : Canonical :=
  let corner := (checked.corner (.boundary first)).next
  let start := points corner.vertex
  line start (points corner.next.vertex - start) time

set_option genInjectivity false in
/-- The same retained original wall intersects the actual old radial strictly inside both segments. -/
public structure Fan where
  /-- First original boundary slot of the attachment. -/
  first : Fin owner.boundary.length
  /-- Second original boundary slot of the attachment. -/
  second : Fin owner.boundary.length
  /-- The actual original internal paired radial slot. -/
  radial : Fin owner.internalEdges.length
  /-- The selected direction of the original radial in the first face. -/
  reversed : Bool
  /-- The actual adjacent corners and all three exterior points match the retained local cut. -/
  fit : wall.FanFits checked points first second radial reversed
  /-- The actual retained affine intersection point. -/
  crossing : Canonical
  /-- The intersection is evaluated on the literal original directed radial. -/
  crossing_eq : crossing = crossingPoint checked points first (crossingTime (cut := cut) checked points first)
  /-- The original parameter lies strictly between both original radial endpoints. -/
  time_inside : 0 < crossingTime (cut := cut) checked points first ∧
    crossingTime (cut := cut) checked points first < 1
  /-- The point lies on the kept wall. -/
  wall_coordinate : axis.read crossing = axis.read cut.wallBase
  /-- The exact radial intersection lies strictly within the retained kept span. -/
  wall_inside : cut.keptSpan.lower < axis.other.read crossing ∧ axis.other.read crossing < cut.keptSpan.upper

set_option genInjectivity false in
/-- A finite fan attachment retains the precise original geometric obstruction. -/
public inductive FanCheck (first second : Fin owner.boundary.length)
    (radial : Fin owner.internalEdges.length) (reversed : Bool)
  | ready (fan : wall.Fan checked points)
  | attachmentUnresolved (failed : ¬ wall.FanFits checked points first second radial reversed)
  | radialUnresolved (fit : wall.FanFits checked points first second radial reversed)
      (failed : ¬ (0 < crossingTime (cut := cut) checked points first ∧
        crossingTime (cut := cut) checked points first < 1))
  | wallUnresolved (fit : wall.FanFits checked points first second radial reversed)
      (tag : Canonical)
      (same : tag = crossingPoint checked points first (crossingTime (cut := cut) checked points first))
      (failed : ¬ (axis.read tag = axis.read cut.wallBase ∧
        cut.keptSpan.lower < axis.other.read tag ∧ axis.other.read tag < cut.keptSpan.upper))

/-- Check the original radial crossing and use its actual rational observation exactly once. -/
public def checkFan (first second : Fin owner.boundary.length)
    (radial : Fin owner.internalEdges.length) (reversed : Bool) :
    wall.FanCheck checked points first second radial reversed :=
  letI := wall.decideFanFits checked points first second radial reversed
  if fit : wall.FanFits checked points first second radial reversed then
    let time := crossingTime (cut := cut) checked points first
    if inside : 0 < time ∧ time < 1 then
      let tag := crossingPoint checked points first time
      if retained : axis.read tag = axis.read cut.wallBase ∧
          cut.keptSpan.lower < axis.other.read tag ∧ axis.other.read tag < cut.keptSpan.upper then
        .ready ⟨first, second, radial, reversed, fit, tag, rfl, inside, retained.1, retained.2⟩
      else .wallUnresolved fit tag rfl retained
    else .radialUnresolved fit inside
  else .attachmentUnresolved fit

namespace Fan

variable {wall checked points} (fan : wall.Fan checked points)

/-- Split the retained radial of both actual original incident triangles. -/
@[expose] public def radialMesh : Triangulation (vertices + 1) (faces + 3) :=
  EdgeSplit.Interior.ofEdge checked fan.radial

/-- Read the checked incidence of that same actual interior split. -/
public theorem radialChecked : Incidence (EdgeSplit.Interior.gluing checked fan.radial) :=
  EdgeSplit.Interior.incidence checked fan.radial

/-- The original first exterior occurrence survives the radial split. -/
@[expose] public def firstSlot : Fin fan.radialMesh.boundary.length :=
  EdgeSplit.Interior.oldBoundaryIndex checked fan.radial fan.first

/-- The original second exterior occurrence also survives the radial split. -/
@[expose] public def secondSlot : Fin fan.radialMesh.boundary.length :=
  EdgeSplit.Interior.oldBoundaryIndex checked fan.radial fan.second

/-- Insert the actual first wall endpoint on its own retained original boundary occurrence. -/
@[expose] public def middle : Triangulation (vertices + 2) (faces + 4) :=
  EdgeSplit.ofBoundary fan.radialChecked fan.firstSlot

/-- Read the actual enlarged shared incidence after the first exterior insertion. -/
public theorem middleChecked : Incidence (EdgeSplit.gluing fan.radialChecked fan.firstSlot) :=
  EdgeSplit.incidence fan.radialChecked fan.firstSlot

/-- The two actual exterior slots remain distinct under the original index extension. -/
public theorem different : fan.secondSlot ≠ fan.firstSlot :=
  fun equal => fan.fit.1 (EdgeSplit.Interior.oldBoundaryIndex_injective checked fan.radial fan.second fan.first equal)

/-- The final old exterior occurrence is transported through both previous subdivisions. -/
@[expose] public def finalSlot : Fin fan.middle.boundary.length :=
  EdgeSplit.oldBoundaryIndex fan.radialChecked fan.firstSlot fan.secondSlot fan.different

/-- The three actual incidence operations produce the enlarged original triangulation. -/
@[expose] public def triangulation : Triangulation (vertices + 3) (faces + 5) :=
  EdgeSplit.ofBoundary fan.middleChecked fan.finalSlot

/-- The same original incidence now includes the actual two new wall radials. -/
public theorem triangulationChecked : Incidence (EdgeSplit.gluing fan.middleChecked fan.finalSlot) :=
  EdgeSplit.incidence fan.middleChecked fan.finalSlot

/-- The actual bounded original triangulation is changed only by its verified subdivision operations. -/
public def subdivision : Subdivision owner fan.triangulation :=
  .splitBoundary
    (.splitBoundary (.splitInterior .retain checked fan.radial) fan.radialChecked fan.firstSlot)
    fan.middleChecked fan.finalSlot

/-- The whole original indexed mesh keeps its independently counted Euler characteristic. -/
public theorem euler_eq : fan.triangulation.eulerCharacteristic = owner.eulerCharacteristic :=
  fan.subdivision.euler_eq

/-- The point map retains all original vertices, the radial intersection and the real wall endpoints. -/
public def targetPoint (index : Fin (vertices + 3)) : Canonical :=
  if original : index.val < vertices then points ⟨index.val, original⟩
  else if index.val = vertices then fan.crossing
  else if index.val = vertices + 1 then cut.wallVertex 4
  else cut.wallVertex 5

/-- Each original point is read at the literal three-inclusion image of its original vertex. -/
public theorem original_point (index : Fin vertices) :
    fan.targetPoint (oldVertex (oldVertex (oldVertex index))) = points index := by
  unfold targetPoint
  change (if original : index.val < vertices then points ⟨index.val, original⟩ else _) = points index
  rw [dite_eq_left index.isLt]

/-- Read both actual paired wall slots created by the two exterior subdivisions. -/
public def wallSlots : Slot fan.triangulation × Slot fan.triangulation :=
  let first := EdgeSplit.radialSlot fan.radialChecked fan.firstSlot false
  (EdgeSplit.oldSlot fan.middleChecked fan.finalSlot first,
    EdgeSplit.radialSlot fan.middleChecked fan.finalSlot false)

/-- Both physical new radial edges use their original endpoints and the exact common intersection. -/
public def WallEdges : Prop :=
  let sides := fan.wallSlots
  fan.targetPoint sides.1.edge.start = cut.wallVertex 4 ∧
    fan.targetPoint sides.1.edge.finish = fan.crossing ∧
    fan.targetPoint sides.2.edge.start = cut.wallVertex 5 ∧
      fan.targetPoint sides.2.edge.finish = fan.crossing

/-- Check the two actual generated edge readbacks on the original wall samples. -/
public def checkWallEdges : Decidable fan.WallEdges := by
  unfold WallEdges
  dsimp only
  infer_instance

end Fan
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall
