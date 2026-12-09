module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Overlap
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
public import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.CapPayments
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Affine
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.List.Flatten
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation

/-!
# Branch-chart programs along the actual closed hole packets

The original closed indexed word supplies every retained boundary vertex.
Each source overlap consumes that common vertex's original root program.
The same bank retains the original hole inverse banks and a procedure for
whole-edge readings on the packet's cached incoming labels. Both endpoint
channels agree at every actual cyclic join through the same cached common
vertex value, including the original final-to-first join.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Data.Fin.Cyclic
open Framed (ChartDomains)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

/-- The original inward hole word's retained inverse bank at every same signed source occurrence. -/
abbrev Coordinates (boundary : exteriors.HoleBoundary neighbors hole) : Type 2 :=
  DependentVector fun position : Fin boundary.keys.length => (boundary.occurrence position).Coordinates

namespace Coordinates

/-- Materialize the original occurrence inverse banks once, sharing the supplied cell and refinement caches.

The actual hole word is retained before entry production. Each bounded
position consumes its stored signed occurrence and prepares that same
original source frame; no hole, continuation or root owner is selected again.
-/
def ofBoundary (cells : faces.CellMeshes edges) (refined : Refinement cells)
    {exteriors : Exteriors refined} (boundary : exteriors.HoleBoundary neighbors hole) : Coordinates boundary :=
  let word := boundary.keys
  DependentVector.ofFn (size := word.length) fun position =>
    Occurrence.Coordinates.ofOccurrence cells refined (boundary.occurrence position)

variable {boundary : exteriors.HoleBoundary neighbors hole}

/-- Read the original inverse bank retained at the same bounded inward-word position. -/
@[expose] def get (coordinates : Coordinates boundary) (position : Fin boundary.keys.length) :
    (boundary.occurrence position).Coordinates := DependentVector.get coordinates position

/-- Construct one whole-edge reading from the same original hole occurrence and its retained inverse bank. -/
def samples (cells : faces.CellMeshes edges) (refined : Refinement cells)
    {exteriors : Exteriors refined} (boundary : exteriors.HoleBoundary neighbors hole)
    (coordinates : Coordinates boundary) (position : Fin boundary.keys.length) (sheet : Fin sheets)
    (time : Rat.Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Occurrence.Samples (boundary.occurrence position) (coordinates.get position) sheet time inside :=
  Occurrence.samples cells refined (boundary.occurrence position) (coordinates.get position) sheet time inside

end Coordinates

/-- Every parameter of an original inward hole edge remains inside its same selected branch cell.

Both actual signed endpoints belong to the original hole perimeter. Closed
rectangle convexity supplies containment for the whole affine segment,
including its original corners and both traversal orientations.
-/
theorem point_inside (boundary : exteriors.HoleBoundary neighbors hole) (position : Fin boundary.keys.length)
    {time : Rat.Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains
      ((boundary.occurrence position).point time) := by
  have endpoints := PreparedBoxBoundary.boundaryEdges_contains cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (boundary.key_hole_member position)
  rw [Occurrence.point_eq, ← (faces.holes[hole.val]'hole.isLt).cell_eq]
  exact Geometry.Rational.Box.contains_line endpoints.2 endpoints.1 inside

/-- Every actual unit parameter of an original inward hole occurrence lies on its retained hole-cell perimeter. -/
theorem point_onBoundary (boundary : exteriors.HoleBoundary neighbors hole) (position : Fin boundary.keys.length)
    {time : Rat.Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Geometry.Rational.Box.Boundary.OnBoxBoundary (faces.holes[hole.val]'hole.isLt).cell.box
      ((boundary.occurrence position).point time) := by
  rw [Occurrence.point_eq]
  exact PreparedBoxBoundary.reverse_boundaryEdges_onBoundary cells.depth _
    (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.key_hole_member position) inside

/-- The original hole's boundary clearance, shared residual stage and retained positive parameter floor.

This exact view keeps the original polynomial boundary certificate. Its
finite stage pays one quarter of that same bound; the clipped quadrance
floor applies to every original sheet sample paying that residual.
-/
abbrev ParameterClearance (_boundary : exteriors.HoleBoundary neighbors hole) (start : Nat) : Type :=
  (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance curve.polynomial
    (faces.holes[hole.val]'hole.isLt).cell.box) ×
  (_paid : {floor : Nat // start ≤ floor ∧ quarterRadius 1 floor < clearance.bound / 4}) ×
    {lower : Rat.Fraction.Rational // lower = min 1 (clearance.bound / 4)}

namespace ParameterClearance

variable {start : Nat}

/-- Read the original promoted hole state's complete retained polynomial boundary-clearance certificate. -/
@[expose] def clearance (prepared : ParameterClearance boundary start) :
    Clearance.Box.Boundary.Basic.BoundaryClearance curve.polynomial (faces.holes[hole.val]'hole.isLt).cell.box :=
  prepared.1

/-- Read the common finite residual stage retained for the original hole boundary. -/
@[expose] def floor (prepared : ParameterClearance boundary start) : Nat := prepared.2.1.val

/-- The retained common residual stage respects its original starting request. -/
theorem floor_ge (prepared : ParameterClearance boundary start) : start ≤ prepared.floor := prepared.2.1.property.1

/-- The common original boundary residual floor pays one quarter of its same retained clearance. -/
theorem floor_paid (prepared : ParameterClearance boundary start) :
    quarterRadius 1 prepared.floor < prepared.clearance.bound / 4 := prepared.2.1.property.2

/-- The original hole clearance supplies a uniform derivative margin for its positive sheet-power map. -/
@[expose] def derivativeMargin (prepared : ParameterClearance boundary start) : Rat.Fraction.Rational :=
  min (1 / 8) (prepared.clearance.bound / 4)

/-- Every original hole's retained boundary clearance gives a positive power-derivative margin. -/
theorem derivativeMargin_positive (prepared : ParameterClearance boundary start) : 0 < prepared.derivativeMargin :=
  Order.Basic.lt_min (by decide)
    (Order.Field.div_pos_direct prepared.clearance.positive (by decide))

/-- Read the shared positive quadrance floor of the same original branch-parameter programs. -/
@[expose] def lower (prepared : ParameterClearance boundary start) : Rat.Fraction.Rational := prepared.2.2.val

/-- The cached parameter floor is exactly the clipped quarter of the original polynomial boundary bound. -/
theorem lower_eq (prepared : ParameterClearance boundary start) :
    prepared.lower = min 1 (prepared.clearance.bound / 4) := prepared.2.2.property

/-- The original positive boundary clearance gives the same retained parameter floor strict positivity. -/
theorem positive (prepared : ParameterClearance boundary start) : 0 < prepared.lower := by
  rw [prepared.lower_eq]
  exact Order.Basic.lt_min (by decide)
    (Order.Field.div_pos_direct prepared.clearance.positive (by decide))

/-- The stored parameter quadrance floor is capped at one. -/
theorem lower_le_one (prepared : ParameterClearance boundary start) : prepared.lower ≤ 1 :=
  prepared.lower_eq.trans_le (Order.Basic.min_le_left _ _)

section Preparation

variable (faces boundary)

/-- Prepare one shared residual stage and positive parameter floor from the original hole's cached clearance.

The original promoted state supplies its actual boundary certificate.
One finite quarter-radius search is retained outside all edge and point
procedures, and both later sampling and cap construction use its same data.
-/
def ofBoundary (start : Nat) : ParameterClearance boundary start :=
  let clearance := (faces.holes[hole.val]'hole.isLt).clearance
  let allowance := clearance.bound / 4
  let floor := Search.firstQuarterBelow 1 start allowance
  ⟨clearance, ⟨floor, Search.firstQuarterBelow_ge 1 start allowance,
    Search.firstQuarterBelow_accurate 1 (by decide) start allowance
      (Order.Field.div_pos_direct clearance.positive (by decide))⟩, min 1 allowance, rfl⟩

end Preparation

/-- An original boundary sample paying the shared residual floor has the retained positive parameter quadrance.

The original signed base point lies on the same hole perimeter. Its
polynomial clearance bounds the radicand below, while the actual sample's
power residual pays one quarter of that bound at the retained stage.
-/
theorem lower_of_residual (prepared : ParameterClearance boundary start) (position : Fin boundary.keys.length)
    {time : Rat.Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) {parameter : Gaussian.Basic.Canonical} {stage : Nat}
    (later : prepared.floor ≤ stage)
    (residual : Gaussian.Norm.Basic.normSq
      (parameter ^ sheets - curve.polynomial.eval ((boundary.occurrence position).point time)) ≤
        quarterRadius 1 stage) :
    prepared.lower ≤ Gaussian.Norm.Basic.normSq parameter := by
  have targetLower := (prepared.clearance.lower _ (boundary.point_onBoundary position inside)).trans_eq
    (Gaussian.Norm.Basic.normSq_eq_canonical _).symm
  have quarterLower : prepared.clearance.bound / 4 ≤
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval ((boundary.occurrence position).point time)) / 4 :=
    (Order.Field.div_le_iff_pos (show (0 : Rat.Fraction.Rational) < 4 by decide)).mpr
      (targetLower.trans_eq (Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm)
  have paid := residual.trans ((quarterRadius_antitone (show (0 : Rat.Fraction.Rational) ≤ 1 by decide)
    later).trans_lt prepared.2.1.property.2).le
  exact prepared.lower_eq.trans_le
    ((Order.Basic.min_le_min (Order.Basic.le_refl 1) quarterLower).trans
      (Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual neighborhoods.sheetsPositive
        (paid.trans quarterLower)))

/-- A paid original boundary reading has the uniform derivative margin of its sheet-power map. -/
theorem derivative_lower_of_residual (prepared : ParameterClearance boundary start)
    (position : Fin boundary.keys.length) {time : Rat.Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    {parameter : Gaussian.Basic.Canonical}
    (residual : Gaussian.Norm.Basic.normSq
      (parameter ^ sheets - curve.polynomial.eval ((boundary.occurrence position).point time)) ≤
        prepared.clearance.bound / 4) :
    prepared.derivativeMargin ≤ Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative
      (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩)).eval parameter) := by
  let point := (boundary.occurrence position).point time
  let degree : Nat.Positive.RootDegree := ⟨sheets, neighborhoods.sheetsPositive⟩
  have lower : prepared.clearance.bound ≤ Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) :=
    (prepared.clearance.lower _ (boundary.point_onBoundary position inside)).trans_eq
      (Gaussian.Norm.Basic.normSq_eq_canonical _).symm
  have paid : Gaussian.Norm.Basic.normSq
      ((Power.Gaussian.rootPolynomial (curve.polynomial.eval point) degree).eval parameter) ≤
        prepared.clearance.bound / 4 :=
    (congrArg Gaussian.Norm.Basic.normSq
      (Power.Gaussian.rootPolynomial_eval (curve.polynomial.eval point) parameter degree)).trans_le residual
  have bounded : min (1 / 8 : Rat.Fraction.Rational) (prepared.clearance.bound / 4) ≤
      Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative
        (Power.Gaussian.rootPolynomial (curve.polynomial.eval point) degree)).eval parameter) :=
    Power.Gaussian.DerivativeSeparation.normSq_derivative_lower_of_residual
      (parameter := curve.polynomial.eval point) (point := parameter)
      prepared.clearance.bound prepared.clearance.positive lower degree paid
  have same := Power.Gaussian.derivative_polynomial_eq (curve.polynomial.eval point) 0 degree
  exact bounded.trans_eq (congrArg (fun polynomial :
    Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial =>
      Gaussian.Norm.Basic.normSq (polynomial.eval parameter)) same)

end ParameterClearance

section Chart

variable (domains)

/-- Prepare the actual signed hole-edge overlap inside a supplied paid square.

The signed occurrence supplies its own two curve channels. Its one power
comparison uses the supplied allowance and certifies the same sample tail.
-/
private def branchOverlapWithin (boundary : exteriors.HoleBoundary neighbors hole) (position : Fin boundary.keys.length)
    {coordinates : (boundary.occurrence position).Coordinates} {sheet : Fin sheets}
    {time : Rat.Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : Occurrence.Samples (boundary.occurrence position) coordinates sheet time inside)
    (start : Nat) (square : Box) (allowance : Rational)
    (positive : 0 < allowance)
    (below : allowance ≤ domains.allowance (faces.holes[hole.val]'hole.isLt).index)
    (contains : ∀ parameter,
      Gaussian.Norm.Basic.normSq
          (parameter ^ sheets - curve.polynomial.eval ((boundary.occurrence position).point time)) ≤
        allowance → square.Contains parameter) :
    { overlap : ChartDomains.Overlap domains (faces.holes[hole.val]'hole.isLt).index
        ((boundary.occurrence position).point time) (boundary.point_inside position inside)
        retained.value retained.geometric start //
      ∀ stage, square.Contains (overlap.input.sample stage) } :=
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let point := (boundary.occurrence position).point time
  let pointInside := boundary.point_inside position inside
  let output := retained.geometric
  let power := output.power sheets
  let powerLaw := output.power_sample sheets
  ChartDomains.Overlap.ofGeometricWithin domains branch point pointInside retained.value output
    (NamedEquivalent.refl _) power powerLaw (retained.power_equation power powerLaw) start
    square allowance positive below contains

/-- Construct both branch-chart channels from an actual retained whole-edge program on the original hole word.

The cached signed occurrence supplies its own power equation and complete
geometric output. Whole-edge containment is proved from the original hole
geometry. The shared overlap constructor pays its sampling floor internally
and consumes that same output without resampling or selecting a root.
-/
def branchOverlap (boundary : exteriors.HoleBoundary neighbors hole) (position : Fin boundary.keys.length)
    {coordinates : (boundary.occurrence position).Coordinates} {sheet : Fin sheets}
    {time : Rat.Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : Occurrence.Samples (boundary.occurrence position) coordinates sheet time inside) (start : Nat) :
    ChartDomains.Overlap domains (faces.holes[hole.val]'hole.isLt).index
      ((boundary.occurrence position).point time) (boundary.point_inside position inside)
      retained.value retained.geometric start :=
  let branch := (faces.holes[hole.val]'hole.isLt).index
  (branchOverlapWithin domains boundary position retained start (neighborhoods.capBox branch)
    (domains.allowance branch) (domains.allowance_positive branch) (le_refl _)
    (fun _ residual => domains.cap_contains_of_residual_le branch (boundary.point_inside position inside)
      residual)).val

/-- Construct the actual signed hole-edge overlap in its selected paid cap.

The original occurrence supplies both curve channels exactly as in the
default preparation. The selected cap's whole-cell bound pays the same
power comparison at its tighter allowance; the resulting original
branch-coordinate tail is certified in that cap.
-/
def branchOverlapAtCap (boundary : exteriors.HoleBoundary neighbors hole) (position : Fin boundary.keys.length)
    {coordinates : (boundary.occurrence position).Coordinates} {sheet : Fin sheets}
    {time : Rat.Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : Occurrence.Samples (boundary.occurrence position) coordinates sheet time inside)
    (paid : domains.CapPayment (faces.holes[hole.val]'hole.isLt).index) (start : Nat) :
    { overlap : ChartDomains.Overlap domains (faces.holes[hole.val]'hole.isLt).index
        ((boundary.occurrence position).point time) (boundary.point_inside position inside)
        retained.value retained.geometric start //
      ∀ stage, paid.cap.box.Contains (overlap.input.sample stage) } :=
  branchOverlapWithin domains boundary position retained start paid.cap.box
    paid.allowance paid.allowance_positive paid.allowance_le
    (fun _ residual => paid.contains_of_residual_le (boundary.point_inside position inside) residual)

end Chart

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

/-- Every mapped source of the original inward hole word stays in its same selected branch cell.

The original signed key is the reverse of an actual dyadic boundary edge.
Its endpoint containment and the common vertex coordinate law identify the
same point in the original selected cell, without a new source search.
-/
private theorem occurrence_source_inside (position : Fin boundary.keys.length) (sheet : Fin sheets) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains
      (vertices.coordinate (identified.occurrenceEdge (boundary.occurrence position) sheet).start) := by
  have contained := PreparedBoxBoundary.boundaryEdges_contains cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (boundary.key_hole_member position)
  have same : vertices.coordinate (identified.occurrenceEdge (boundary.occurrence position) sheet).start =
      (boundary.occurrence position).key.1 :=
    congrArg Prod.fst (identified.occurrenceEdge_coordinates (boundary.occurrence position) sheet)
  rw [← (faces.holes[hole.val]'hole.isLt).cell_eq, same]
  exact contained.2

/-- Every edge of an original closed hole packet starts inside its same selected original branch cell.

The retained path and orbit readback laws recover its original bounded
word position and source sheet in the proof. The actual indexed edge and
its common-bank root program are retained without reconstructing the lift.
-/
private theorem source_inside_of_mem (cycle : lifted.Cycle base) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ cycle.edges) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains
      (vertices.coordinate edge.start) := by
  rcases List.Flatten.mem_flatMap.mp (cycle.edges_eq ▸ member) with ⟨sheet, _, included⟩
  rw [lifted.paths_eq sheet] at included
  obtain ⟨position, _, source, same⟩ := continuations.liftWord_origin lifted.positions sheet edge included
  rw [← same]
  exact occurrence_source_inside position source

/-- Every bounded source vertex in the actual closed packet belongs to its same original selected branch cell. -/
theorem source_inside (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains
      (vertices.coordinate (cycle.edges[index.val]'index.isLt).start) :=
  source_inside_of_mem cycle _ (List.getElem_mem index.isLt)

/-- Advance one retained closed-packet position, including its original final-to-first return. -/
@[expose] def next (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) : Fin cycle.edges.length :=
  Successor.cyclicSuccessor (Nat.lt_of_lt_of_le (by decide : 0 < 4) (length_ge_four cycle)) index

/-- The original target vertex is literally the next retained source vertex in the same closed packet. -/
theorem adjacent (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) :
    (cycle.edges[index.val]'index.isLt).finish =
      (cycle.edges[(next cycle index).val]'(next cycle index).isLt).start :=
  cycle.closed.cyclic_get _ index

/-- The retained signed occurrence parameterizes the same actual indexed packet edge's ordered base coordinates. -/
theorem source_point (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) (time : Rat.Fraction.Rational) :
    (boundary.occurrence (cycle.source index).position).point time =
      Affine.line (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
        (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish -
          vertices.coordinate (cycle.edges[index.val]'index.isLt).start) time :=
  ((boundary.occurrence (cycle.source index).position).point_eq time).trans
    (congrArg₂ (fun first last => Affine.line first (last - first) time)
      (congrArg Prod.fst (cycle.source_coordinates index)).symm
      (congrArg Prod.snd (cycle.source_coordinates index)).symm)

/-- One actual packet edge's retained curve program and branch-chart overlap at a rational unit parameter.

The packet index selects its cached original word position and incoming
sheet. Its inverse bank is the same original hole bank; the branch overlap
retains the complete computed samples and their actual geometric output.
-/
abbrev EdgeReading (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (index : Fin cycle.edges.length) (time : Rat.Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (start : Nat) : Type 1 :=
  (retained : Occurrence.Samples (boundary.occurrence (cycle.source index).position)
    (coordinates.get (cycle.source index).position) (cycle.source index).sheet time inside) ×
    ChartDomains.Overlap domains (faces.holes[hole.val]'hole.isLt).index
      ((boundary.occurrence (cycle.source index).position).point time)
      (boundary.point_inside (cycle.source index).position inside) retained.value retained.geometric start

namespace BranchOverlaps

set_option genInjectivity false in
/-- A closed packet's original vertex overlaps and whole-edge readings at a retained cap square.

The original packet remains the parent, with its word length cached for
cyclic requests. Source entries retain their original common-bank root
programs. The point procedure consumes the same original inverse banks and
cached occurrence labels, and returns both curve and branch-coordinate
caches at every rational unit parameter.
-/
structure ForSquare (cycle : lifted.Cycle base) (start : Nat) (square : Box) : Type 2 where
  /-- The retained word length with its equality to the cycle edge count. -/
  countData : { count : Nat // count = cycle.edges.length }
  /-- The retained original hole inverse banks. -/
  coordinates : HoleBoundary.Coordinates boundary
  /-- The retained geometric cap with its equality to the chosen square. -/
  capData : { cap : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index // cap.box = square }
  /-- The retained whole-hole parameter clearance and floor. -/
  parameters : HoleBoundary.ParameterClearance boundary start
  /-- The retained source vertex overlaps along the closed cycle. -/
  vertices : DependentVector fun index : Fin cycle.edges.length =>
    VertexBank.BranchOverlap domains vertices (faces.holes[hole.val]'hole.isLt).index
      (cycle.edges[index.val]'index.isLt).start (source_inside cycle index) start
  /-- The retained whole-edge reading procedure at every rational unit parameter. -/
  readings : (time : Rat.Fraction.Rational) → (inside : 0 ≤ time ∧ time ≤ 1) →
    DependentVector fun index : Fin cycle.edges.length =>
      EdgeReading cycle coordinates index time inside parameters.floor

namespace ForSquare

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}

/-- Read the cap whose retained square indexes the entire packet. -/
@[expose] def cap (overlaps : ForSquare cycle start square) :
    Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index := overlaps.capData.val

/-- The stored geometric cap has the packet's chosen square. -/
theorem cap_box (overlaps : ForSquare cycle start square) : overlaps.cap.box = square := overlaps.capData.property

/-- Read the paid whole-hole floor retained by the same packet. -/
@[expose] def floor (overlaps : ForSquare cycle start square) : Nat := overlaps.parameters.floor

/-- Read the same bounded original vertex overlap stored in the closed packet. -/
@[expose] def get (overlaps : ForSquare cycle start square) (index : Fin cycle.edges.length) :
    VertexBank.BranchOverlap domains vertices (faces.holes[hole.val]'hole.isLt).index
      (cycle.edges[index.val]'index.isLt).start (source_inside cycle index) start :=
  overlaps.vertices.get index

/-- Read all original signed edges at a unit parameter using the stored reading procedure. -/
def atParameter (overlaps : ForSquare cycle start square) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    DependentVector fun index : Fin cycle.edges.length =>
      EdgeReading cycle overlaps.coordinates index time inside overlaps.floor :=
  overlaps.readings time inside

end ForSquare

/-- An entire original closed overlap packet whose retained samples lie in its chosen square.

Both the cached vertex overlaps and the original signed whole-edge
procedure pay the same square at every stage.
-/
abbrev InSquare (cycle : lifted.Cycle base) (start : Nat) (square : Box) : Type 2 :=
  { packet : ForSquare cycle start square //
    (∀ index stage, square.Contains ((packet.get index).val.input.sample stage)) ∧
      ∀ time (inside : 0 ≤ time ∧ time ≤ 1) index stage,
        square.Contains ((((packet.atParameter time inside).get index).2).input.sample stage) }

namespace InSquare

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}

/-- Every cached source vertex sample is inside this packet's retained cap. -/
theorem vertex_inside (packet : InSquare cycle start square) (index : Fin cycle.edges.length) (stage : Nat) :
    packet.val.cap.box.Contains ((packet.val.get index).val.input.sample stage) := by
  rw [packet.val.cap_box]
  exact packet.property.1 index stage

/-- Every sample of the packet's actual signed whole-edge reading is inside the same retained cap. -/
theorem edge_inside (packet : InSquare cycle start square) {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (index : Fin cycle.edges.length) (stage : Nat) :
    packet.val.cap.box.Contains (((packet.val.atParameter time inside).get index).2.input.sample stage) := by
  rw [packet.val.cap_box]
  exact packet.property.2 time inside index stage

end InSquare

end BranchOverlaps

/-- The original closed overlap packet with every reading in its retained cap square.

The default square is the original branch cap. A selected smaller
square retains the same actual ordered edge and vertex programs.
-/
abbrev BranchOverlaps (cycle : lifted.Cycle base) (start : Nat)
    (square : Box := neighborhoods.capBox (faces.holes[hole.val]'hole.isLt).index) : Type 2 :=
  BranchOverlaps.InSquare cycle start square

namespace BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}

/-- Read the same original hole inverse banks retained for all packet edges and point requests. -/
@[expose] def coordinates (overlaps : BranchOverlaps cycle start square) : HoleBoundary.Coordinates boundary :=
  ForSquare.coordinates overlaps.val

/-- Read the same geometric branch cap retained once by the actual closed hole packet. -/
@[expose] def cap (overlaps : BranchOverlaps cycle start square) :
    Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index := ForSquare.cap overlaps.val

/-- The retained packet cap has exactly the parameter square paid by its original chart domains. -/
theorem cap_box (overlaps : BranchOverlaps cycle start) :
    overlaps.cap.box = neighborhoods.capBox (faces.holes[hole.val]'hole.isLt).index :=
  ForSquare.cap_box overlaps.val

/-- The actual retained cap has the chosen square of the packet. -/
theorem cap_square (overlaps : BranchOverlaps cycle start square) : overlaps.cap.box = square :=
  ForSquare.cap_box overlaps.val

/-- Read the same shared original-hole clearance and parameter-sampling preparation retained by the packet. -/
@[expose] def parameters (overlaps : BranchOverlaps cycle start square) :
    HoleBoundary.ParameterClearance boundary start :=
  ForSquare.parameters overlaps.val

/-- The actual packet point procedures start at the same stored common residual floor. -/
@[expose] def floor (overlaps : BranchOverlaps cycle start square) : Nat := overlaps.parameters.floor

/-- The shared packet residual floor respects the original caller's starting request. -/
theorem floor_ge (overlaps : BranchOverlaps cycle start square) : start ≤ overlaps.floor := overlaps.parameters.floor_ge

/-- A strictly interior cap retaining the original center and coefficient below one quarter of the parameter floor.

The actual smaller cap keeps the same original branch owner. Its complete
closed square has quadrance strictly below every prepared packet sample.
Every such sample therefore lies outside the entire smaller parameter square.
-/
abbrev InnerCap (overlaps : BranchOverlaps cycle start square) : Type 2 :=
  { inner : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index //
    inner.box.StrictInterior overlaps.cap.box ∧ inner.coefficient = overlaps.cap.coefficient ∧
      HEq inner.center overlaps.cap.center ∧ 2 * inner.radius ^ 2 < overlaps.parameters.lower / 4 }

/-- Construct a smaller original branch cap separated from the same packet's actual parameter programs.

The retained positive cap radius and clipped parameter floor compute its
radius internally. Refinement reuses the original complete center cache
and power coefficient; only the four new corner coordinates are prepared.
-/
def innerCap (overlaps : BranchOverlaps cycle start square) : InnerCap overlaps := by
  have half_lt {value : Rat.Fraction.Rational} (positive : 0 < value) : value / 2 < value :=
    (Order.Field.div_lt_iff_pos (show (0 : Rat.Fraction.Rational) < 2 by decide)).mpr
      ((Rat.Fraction.Field.mul_one_direct value).symm.trans_lt
        (Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide)))
  let lower := overlaps.parameters.lower
  let radius := min (overlaps.cap.radius / 2) (lower / 4)
  have positive : 0 < radius := Order.Basic.lt_min
    (Order.Field.div_pos_direct overlaps.cap.radius_positive (by decide))
    (Order.Field.div_pos_direct overlaps.parameters.positive (by decide))
  have small : radius < overlaps.cap.radius :=
    (Order.Basic.min_le_left _ _).trans_lt (half_lt overlaps.cap.radius_positive)
  let retained := overlaps.cap.refine radius positive small
  have atMostQuarter : radius ≤ 1 / 4 :=
    (Order.Basic.min_le_right _ _).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct overlaps.parameters.lower_le_one
        (show (0 : Rat.Fraction.Rational) ≤ (4 : Rat.Fraction.Rational)⁻¹ by decide))
  have atMostHalf : radius < 1 / 2 := atMostQuarter.trans_lt (by decide)
  have squared : radius ^ 2 < radius / 2 := by
    rewrite [pow_two]
    exact (Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive atMostHalf).trans_eq (by
      rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct radius 2, Rat.Fraction.Field.div_eq_mul_inv_direct 1 2,
        Rat.Fraction.Field.one_mul]
      rfl)
  have halfIdentity : 2 * (radius / 2) = radius :=
    (Rat.Fraction.Field.mul_comm _ _).trans (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide))
  have normSmall : 2 * radius ^ 2 < lower / 4 :=
    ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct
      (show (0 : Rat.Fraction.Rational) < 2 by decide) squared).trans_eq halfIdentity).trans_le
        (Order.Basic.min_le_right _ _)
  exact ⟨retained.val, retained.property.2.2.2, retained.property.2.1, retained.property.2.2.1,
    (congrArg (fun radius : Rat.Fraction.Rational => 2 * radius ^ 2) retained.property.1).trans_lt normSmall⟩

namespace InnerCap

/-- Every point paying one quarter of the packet floor lies outside the entire same retained smaller cap square. -/
theorem outside_of_quarter {overlaps : BranchOverlaps cycle start square} (inner : InnerCap overlaps)
    {point : Gaussian.Basic.Canonical} (lower : overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq point) :
    ¬inner.val.box.Contains point := by
  intro inside
  exact ((inner.val.parameter_upper inside).trans_lt inner.property.2.2.2).not_ge lower

/-- Every point paying the packet's retained parameter floor lies outside the entire smaller cap square. -/
theorem outside {overlaps : BranchOverlaps cycle start square} (inner : InnerCap overlaps)
    {point : Gaussian.Basic.Canonical} (lower : overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq point) :
    ¬inner.val.box.Contains point :=
  inner.outside_of_quarter
    (((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (show (4 : Rat.Fraction.Rational)⁻¹ ≤ 1 by decide) overlaps.parameters.positive.le).trans_eq
        (Rat.Fraction.Field.mul_one_direct _)).trans lower)

end InnerCap

section Preparation

variable (domains cells refined boundary)

/-- Prepare the complete closed overlap packet with the retained cap and the same cell's tighter budget.

Both the actual common vertex banks and the original signed edge
occurrences consume that budget. The same cached geometric programs
supply the ordinary and branch names and the exact square containment.
-/
private def ofCycleWithin (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (start : Nat) (square : Box)
    (cap : { cap : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index // cap.box = square })
    (allowance : Rational) (positive : 0 < allowance)
    (below : allowance ≤ domains.allowance (faces.holes[hole.val]'hole.isLt).index)
    (contains : ∀ point parameter,
      (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains point →
      Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤ allowance →
        square.Contains parameter) :
    { packet : InSquare cycle start square //
      packet.val.coordinates = coordinates ∧ packet.val.cap = cap.val } := by
  let word := cycle.edges
  let count := word.length
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let parameters := HoleBoundary.ParameterClearance.ofBoundary (faces := faces) (boundary := boundary) start
  let vertexAt := fun index : Fin count =>
    let vertex := (word[index.val]'index.isLt).start
    let point := vertices.coordinate vertex
    let inside := source_inside cycle index
    ChartDomains.Overlap.ofValueWithin domains branch point inside
      (vertices.nonzero vertex) (vertices.occurrence vertex) (vertices.value vertex)
      (vertices.value_eq_occurrence vertex) start square allowance positive below (fun parameter residual =>
        contains point parameter inside residual)
  let entries := DependentVector.ofFn (size := count) fun index => (vertexAt index).val
  let edgeAt := fun (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (index : Fin count) =>
    let source := cycle.source index
    let retained := HoleBoundary.Coordinates.samples cells refined boundary coordinates
      source.position source.sheet time inside
    let point := (boundary.occurrence source.position).point time
    let pointInside := boundary.point_inside source.position inside
    let overlap := boundary.branchOverlapWithin domains source.position retained parameters.floor
      square allowance positive below (fun parameter residual => contains point parameter pointInside residual)
    (⟨⟨retained, overlap.val⟩, overlap.property⟩ :
      { reading : EdgeReading cycle coordinates index time inside parameters.floor //
        ∀ stage, square.Contains (reading.2.input.sample stage) })
  let readings := fun (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) =>
    DependentVector.ofFn (size := count) fun index => (edgeAt time inside index).val
  let packet : ForSquare cycle start square :=
    ⟨⟨count, rfl⟩, coordinates, cap, parameters, entries, readings⟩
  refine ⟨⟨packet, ?_, ?_⟩, rfl, rfl⟩
  · intro index stage
    change square.Contains (((entries.get index).val.input).sample stage)
    rw [DependentVector.ofFn_get]
    exact (vertexAt index).property stage
  · intro time inside index stage
    change square.Contains (((readings time inside).get index).2.input.sample stage)
    rw [DependentVector.ofFn_get]
    exact (edgeAt time inside index).property stage

/-- Prepare the complete original closed packet at its selected paid cap.

The same signed occurrences and cached vertex overlaps are retained,
with their original coordinates and full sampled tails wholly inside
the supplied cap square.
-/
def ofCycleAtCap (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (start : Nat) (paid : domains.CapPayment (faces.holes[hole.val]'hole.isLt).index) :
    { packet : BranchOverlaps cycle start paid.cap.box //
      packet.coordinates = coordinates ∧ packet.cap = paid.cap } :=
  ofCycleWithin domains cells refined boundary cycle coordinates start paid.cap.box ⟨paid.cap, rfl⟩
    paid.allowance paid.allowance_positive paid.allowance_le
    (fun _ _ inside residual => paid.contains_of_residual_le inside residual)

/-- Prepare an actual closed packet's vertex overlaps, original inverse banks and whole-edge reading procedure.

The supplied cell, refinement, boundary and inverse-bank values are retained
outside point production. Every point consumes those same original inverse
banks, and the source-vertex overlaps retain their same cached root values.
The reading procedure consumes the packet's stored occurrence labels and
these same inverse banks without rebuilding paths, returns or matchings.
-/
def ofCycle (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (start : Nat) : {overlaps : BranchOverlaps cycle start // overlaps.coordinates = coordinates} :=
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let result := ofCycleWithin domains cells refined boundary cycle coordinates start
    (neighborhoods.capBox branch) (domains.cap branch)
    (domains.allowance branch) (domains.allowance_positive branch) (le_refl _)
    (fun _ _ inside residual => domains.cap_contains_of_residual_le branch inside residual)
  ⟨result.val, result.property.1⟩

/-- Packet preparation retains the literal supplied original hole inverse-bank value. -/
theorem ofCycle_coordinates (cycle : lifted.Cycle base) (coordinates : HoleBoundary.Coordinates boundary)
    (start : Nat) :
    (ofCycle (domains := domains) (cells := cells) (refined := refined) (boundary := boundary)
      cycle coordinates start).val.coordinates = coordinates :=
  (ofCycle (domains := domains) (cells := cells) (refined := refined) (boundary := boundary)
    cycle coordinates start).property

end Preparation

/-- Read the original word length retained by the same overlap bank. -/
@[expose] def count (overlaps : BranchOverlaps cycle start square) : Nat := overlaps.val.countData.val

/-- The retained overlap count is the complete original closed-word length. -/
theorem count_eq (overlaps : BranchOverlaps cycle start square) :
    overlaps.count = cycle.edges.length := overlaps.val.countData.property

/-- All actual edge readings at one rational unit parameter in the retained square. -/
abbrev At (overlaps : BranchOverlaps cycle start square) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : Type 2 :=
  { readings : DependentVector fun index : Fin cycle.edges.length =>
      EdgeReading cycle overlaps.coordinates index time inside overlaps.floor //
    ∀ index stage, overlaps.cap.box.Contains ((readings.get index).2.input.sample stage) }

/-- Materialize every edge reading with the same stored procedure and cap containment. -/
def atParameter (overlaps : BranchOverlaps cycle start square) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : overlaps.At time inside := by
  let readings := overlaps.val.atParameter time inside
  refine ⟨readings, ?_⟩
  intro index stage
  exact overlaps.edge_inside inside index stage

namespace At

variable {overlaps : BranchOverlaps cycle start square} {time : Rat.Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}

/-- Read one same retained whole-edge curve program and its actual branch-chart overlap. -/
@[expose] def get (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    EdgeReading cycle overlaps.coordinates index time inside overlaps.floor := DependentVector.get readings.val index

/-- Read the original point samples retained for an actual edge, word position and transported incoming sheet. -/
@[expose] def samples (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    Occurrence.Samples (boundary.occurrence (cycle.source index).position)
      (overlaps.coordinates.get (cycle.source index).position) (cycle.source index).sheet time inside :=
  (readings.get index).1

/-- Read the original branch-chart overlap stored with the same actual point program. -/
@[expose] def overlap (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    ChartDomains.Overlap domains (faces.holes[hole.val]'hole.isLt).index
      ((boundary.occurrence (cycle.source index).position).point time)
      (boundary.point_inside (cycle.source index).position inside)
      (readings.samples index).value (readings.samples index).geometric overlaps.floor :=
  (readings.get index).2

/-- Every actual parameter sample pays its original curve equation at the same retained clamped residual stage.

The overlap reads the same cofinal signed output. Its retained sample's
power residual and quarter-radius monotonicity preserve the original
affine point without another point or inverse preparation.
-/
theorem parameter_residual_clamped (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage ^ sheets -
      curve.polynomial.eval ((boundary.occurrence (cycle.source index).position).point time)) ≤
        quarterRadius 1 (max (readings.overlap index).floor stage) := by
  let originalStage := max (readings.overlap index).floor stage
  let target := curve.polynomial.eval ((boundary.occurrence (cycle.source index).position).point time)
  have residual := (readings.samples index).curve_residual originalStage
  have same : (readings.overlap index).input.sample stage =
      (readings.samples index).geometric.sample originalStage :=
    ((readings.overlap index).input_sample stage).trans
      (congrArg (fun source : GeometricApproximation => source.sample originalStage)
        (readings.overlap index).source_eq)
  exact (congrArg (fun point => Gaussian.Norm.Basic.normSq (point ^ sheets - target)) same).trans_le
    residual

/-- Every actual parameter sample pays its original signed curve equation at the displayed residual stage.

The overlap reads the same cofinal signed output. Its retained sample's
power residual and quarter-radius monotonicity preserve the original
affine point without another point or inverse preparation.
-/
theorem parameter_residual (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage ^ sheets -
      curve.polynomial.eval ((boundary.occurrence (cycle.source index).position).point time)) ≤
        quarterRadius 1 stage :=
  (readings.parameter_residual_clamped index stage).trans
    (quarterRadius_antitone (show (0 : Rat.Fraction.Rational) ≤ 1 by decide) (Data.Nat.Order.le_max_right _ _))

/-- Every actual retained parameter sample has the same original packet's uniform positive quadrance floor. -/
theorem parameter_lower (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage) := by
  let originalStage := max (readings.overlap index).floor stage
  have later : overlaps.parameters.floor ≤ originalStage :=
    (readings.overlap index).floor_ge.trans (Data.Nat.Order.le_max_left _ _)
  have residual := (readings.samples index).curve_residual originalStage
  have lower := overlaps.parameters.lower_of_residual (cycle.source index).position inside later residual
  have same : (readings.overlap index).input.sample stage =
      (readings.samples index).geometric.sample originalStage :=
    ((readings.overlap index).input_sample stage).trans
      (congrArg (fun source : GeometricApproximation => source.sample originalStage)
        (readings.overlap index).source_eq)
  exact lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq same).symm

/-- The actual retained cap-parameter process has candidate apartness from its same stored packet floor. -/
@[expose] def possibleApart (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    Purelib.Approximation.Gaussian.Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (readings.overlap index).input.toApproximation).name.process :=
  (readings.overlap index).input.possibleApart overlaps.parameters.lower overlaps.parameters.positive
    (readings.parameter_lower index)

/-- Every actual cap-parameter sample stays nonzero after the packet's shared finite preparation. -/
theorem parameter_nonzero (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    (readings.overlap index).input.sample stage ≠ 0 :=
  (readings.overlap index).input.sample_nonzero (readings.possibleApart index) stage

/-- Every prepared actual packet parameter lies outside the same retained smaller cap's complete closed square. -/
theorem innerCap_outside (readings : overlaps.At time inside) (inner : InnerCap overlaps)
    (index : Fin cycle.edges.length) (stage : Nat) :
    ¬inner.val.box.Contains ((readings.overlap index).input.sample stage) :=
  inner.outside (readings.parameter_lower index stage)

/-- Every actual packet reading's retained parameter tail belongs to the same stored geometric cap. -/
theorem cap_inside (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.cap.box.Contains ((readings.overlap index).input.sample stage) :=
  readings.property index stage

/-- Every retained parameter sample pays the same original boundary's quarter-clearance residual request. -/
theorem parameter_residual_paid (readings : overlaps.At time inside) (index : Fin cycle.edges.length) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage ^ sheets -
      curve.polynomial.eval ((boundary.occurrence (cycle.source index).position).point time)) <
        overlaps.parameters.clearance.bound / 4 := by
  have later : overlaps.floor ≤ max (readings.overlap index).floor stage :=
    (readings.overlap index).floor_ge.trans (Data.Nat.Order.le_max_left _ _)
  exact (readings.parameter_residual_clamped index stage).trans_lt
    ((quarterRadius_antitone (show (0 : Rat.Fraction.Rational) ≤ 1 by decide) later).trans_lt
      overlaps.parameters.floor_paid)

/-- Actual original parameter samples have a uniform positive sheet-power derivative margin.

The same original affine boundary clearance and clamped residual floor
supply the power-family certificate. Changing its constant radicand leaves
the formal derivative unchanged, so the bound uses the zero-target power
polynomial retained by the parameter sampling plan.
-/
theorem parameter_derivative_lower (readings : overlaps.At time inside) (index : Fin cycle.edges.length)
    (stage : Nat) : overlaps.parameters.derivativeMargin ≤
      Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative
        (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩)).eval
          ((readings.overlap index).input.sample stage)) :=
  overlaps.parameters.derivative_lower_of_residual (cycle.source index).position inside
    (readings.parameter_residual_paid index stage).le

/-- Reuse the original packet inverse caches in the same actual cap's retained neighborhood family.

The cap square supplies parameter containment internally. Its stored
family identity transports the supplied complete inverse program; no
coordinate, power stream or branch occurrence is prepared again.
-/
@[expose] def capCoordinate (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    Progressive overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index (readings.overlap index).input
      (fun stage => overlaps.cap.parameter_inside (readings.cap_inside index stage)) :=
  (readings.overlap index).coordinate.castNeighborhoods overlaps.cap.neighborhoods_eq.symm
    (fun stage => overlaps.cap.parameter_inside (readings.cap_inside index stage))

/-- The actual cap reading preserves both complete original packet branch-image programs. -/
theorem capCoordinate_image (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    (readings.capCoordinate index).image = (readings.overlap index).coordinate.image :=
  (readings.overlap index).coordinate.castNeighborhoods_image overlaps.cap.neighborhoods_eq.symm _

/-- The chart's x channel recovers the actual indexed packet edge's original signed affine base point. -/
@[expose] def base_equivalent (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.1.name
      (Named.exact (Affine.line
        (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
        (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish -
          vertices.coordinate (cycle.edges[index.val]'index.isLt).start) time)) :=
  (readings.overlap index).base.transport rfl (congrArg Named.exact (source_point cycle index time))

/-- The actual cap's x channel recovers the same original signed affine packet point. -/
def cap_base (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.capCoordinate index).image.1.name
      (Named.exact (Affine.line
        (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
        (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish -
          vertices.coordinate (cycle.edges[index.val]'index.isLt).start) time)) :=
  (readings.base_equivalent index).transport
    (congrArg (fun image => image.1.name) (readings.capCoordinate_image index)).symm rfl

/-- The chart's actual y program agrees with the same retained point-coordinate output. -/
def parameter (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.2.name (readings.samples index).value.name :=
  (readings.overlap index).parameter.transport rfl
    (congrArg CoherentNamed.name (readings.overlap index).originalValue_eq)

/-- The actual cap's y channel compares with the same original retained packet point program. -/
def cap_parameter (readings : overlaps.At time inside) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.capCoordinate index).image.2.name (readings.samples index).value.name :=
  (readings.parameter index).transport
    (congrArg (fun image => image.2.name) (readings.capCoordinate_image index)).symm rfl

/-- The actual source-endpoint chart x program recovers the same indexed packet source coordinate. -/
def source_base (readings : overlaps.At 0 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.1.name
      (Named.exact (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)) :=
  (readings.base_equivalent index).transport rfl (congrArg Named.exact (Affine.line_zero _ _))

/-- The actual target-endpoint chart x program recovers the same indexed packet target coordinate. -/
def target_base (readings : overlaps.At 1 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.1.name
      (Named.exact (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish)) :=
  (readings.base_equivalent index).transport rfl (congrArg Named.exact (Affine.line_one _ _))

section Endpoints

variable (cells refined boundary cycle vertices identified overlaps)
  (ambient : Geometry.Rational.Box)
  (ambient_eq : ambient = domains.val.bank.ambient)

/-- The actual source point program compares with its same original indexed packet vertex's cached root value.

The supplied mesh parents provide the original endpoint comparison. The
stored local edge supplies its actual index, and the original common-bank
identification transports that same root program to the cached packet edge.
-/
def source_root (readings : overlaps.At 0 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.samples index).value.name
      (vertices.value (cycle.edges[index.val]'index.isLt).start).name := by
  let source := cycle.source index
  let occurrence := boundary.occurrence source.position
  let original := cells.get occurrence.face
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor cells.depth
  let mesh := refined.mesh occurrence.face
  have atPoint : mesh.vertices.value source.localEdge.start = mesh.vertices.valueAt occurrence.key.1
      (occurrence.entry.1.signedFirstMember occurrence.entry.2) source.sheet :=
    (congrArg mesh.vertices.value ((congrArg Stokes.OrientedEdge.start source.localEdge_eq).trans
      (occurrence.entry.1.indexedEdge_endpoints occurrence.entry.2 source.sheet).1)).trans
        (mesh.vertices.value_index occurrence.key.1 _ source.sheet)
  have mapped : identified.cellMap occurrence.face source.localEdge.start =
      (cycle.edges[index.val]'index.isLt).start :=
    (congrArg Stokes.OrientedEdge.start source.mapped_eq).symm.trans
      (congrArg Stokes.OrientedEdge.start (cycle.source_edge index))
  let prepare := ambient_eq ▸
    (@EdgeBank.Entry.SignedSamples.source_equivalent curve.polynomial ambient ⟨sheets, neighborhoods.sheetsPositive⟩)
  let compared := prepare budget mesh (refined.moves occurrence.face)
    occurrence.entry.1 occurrence.bank_member (overlaps.coordinates.get source.position)
    occurrence.entry.2 source.sheet (readings.samples index)
  exact compared.trans ((identified.cellMap_value occurrence.face source.localEdge.start).transport
    (congrArg CoherentNamed.name atPoint) (congrArg (fun vertex => (vertices.value vertex).name) mapped))

/-- The actual target point program compares with the same original signed move's cached indexed target value.

The stored local target index and original matching identify its exact
endpoint sheet. Common-bank identification reuses the retained whole-root
comparison and the packet's identical cached mapped edge.
-/
def target_root (readings : overlaps.At 1 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.samples index).value.name
      (vertices.value (cycle.edges[index.val]'index.isLt).finish).name := by
  let source := cycle.source index
  let occurrence := boundary.occurrence source.position
  let original := cells.get occurrence.face
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor cells.depth
  let mesh := refined.mesh occurrence.face
  let target := (EdgeBank.signedMatching occurrence.entry.1 occurrence.entry.2).forward source.sheet
  have atPoint : mesh.vertices.value source.localEdge.finish = mesh.vertices.valueAt occurrence.key.2
      (occurrence.entry.1.signedLastMember occurrence.entry.2) target :=
    (congrArg mesh.vertices.value ((congrArg Stokes.OrientedEdge.finish source.localEdge_eq).trans
      (occurrence.entry.1.indexedEdge_endpoints occurrence.entry.2 source.sheet).2)).trans
        (mesh.vertices.value_index occurrence.key.2 _ target)
  have mapped : identified.cellMap occurrence.face source.localEdge.finish =
      (cycle.edges[index.val]'index.isLt).finish :=
    (congrArg Stokes.OrientedEdge.finish source.mapped_eq).symm.trans
      (congrArg Stokes.OrientedEdge.finish (cycle.source_edge index))
  let prepare := ambient_eq ▸
    (@EdgeBank.Entry.SignedSamples.target_equivalent curve.polynomial ambient ⟨sheets, neighborhoods.sheetsPositive⟩)
  let compared := prepare budget mesh (refined.moves occurrence.face)
    occurrence.entry.1 occurrence.bank_member (overlaps.coordinates.get source.position)
    occurrence.entry.2 source.sheet (readings.samples index)
  exact compared.trans ((identified.cellMap_value occurrence.face source.localEdge.finish).transport
    (congrArg CoherentNamed.name atPoint) (congrArg (fun vertex => (vertices.value vertex).name) mapped))

/-- The actual whole-edge chart's source y channel agrees with its same retained common-bank source root. -/
def source_parameter (readings : overlaps.At 0 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.2.name
      (vertices.value (cycle.edges[index.val]'index.isLt).start).name :=
  (readings.parameter index).trans
    (source_root (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
      (vertices := vertices) (identified := identified) (overlaps := overlaps)
      (ambient := ambient) (ambient_eq := ambient_eq) readings index)

/-- The actual whole-edge chart's target y channel agrees with its same retained common-bank target root. -/
def target_parameter (readings : overlaps.At 1 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    NamedEquivalent (readings.overlap index).coordinate.image.2.name
      (vertices.value (cycle.edges[index.val]'index.isLt).finish).name :=
  (readings.parameter index).trans
    (target_root (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
      (vertices := vertices) (identified := identified) (overlaps := overlaps)
      (ambient := ambient) (ambient_eq := ambient_eq) readings index)

end Endpoints

end At

/-- Advance a source index using the same stored word length and bounded index transports. -/
@[expose] def next (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    Fin cycle.edges.length :=
  Fin.cast overlaps.count_eq
    (Successor.cyclicSuccessor (by
      rw [overlaps.count_eq]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 4) (length_ge_four cycle))
      (Fin.cast overlaps.count_eq.symm index))

/-- The cached successor is the original packet's exact cyclic successor on every bounded position. -/
theorem next_eq (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    overlaps.next index = Cycle.next cycle index := by
  rcases overlaps with ⟨⟨⟨count, same⟩, coordinates, cap, parameters, entries, readings⟩, paid⟩
  cases same
  rfl

/-- Move backwards using the same retained word length and original bounded packet indices. -/
@[expose] def previous (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    Fin cycle.edges.length :=
  Fin.cast overlaps.count_eq
    (Predecessor.cyclicPredecessor (by
      rw [overlaps.count_eq]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 4) (length_ge_four cycle))
      (Fin.cast overlaps.count_eq.symm index))

/-- The retained predecessor cancels the same cached cyclic successor at every original packet position. -/
theorem previous_next (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    overlaps.previous (overlaps.next index) = index := by
  rcases overlaps with ⟨⟨⟨count, same⟩, coordinates, cap, parameters, entries, readings⟩, paid⟩
  cases same
  exact Successor.predecessor_successor _ index

/-- The cached cyclic successor cancels its retained predecessor at every original packet position. -/
theorem next_previous (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    overlaps.next (overlaps.previous index) = index := by
  rcases overlaps with ⟨⟨⟨count, same⟩, coordinates, cap, parameters, entries, readings⟩, paid⟩
  cases same
  exact Successor.successor_predecessor _ index

/-- The actual target vertex is the next cached overlap's original source vertex, including the closing join. -/
theorem adjacent (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    (cycle.edges[index.val]'index.isLt).finish =
      (cycle.edges[(overlaps.next index).val]'(overlaps.next index).isLt).start := by
  rw [overlaps.next_eq]
  exact Cycle.adjacent cycle index

/-- The actual incoming signed key ends at the same original source coordinate of its cached successor. -/
theorem adjacent_key (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    (boundary.occurrence (cycle.source index).position).key.2 =
      (boundary.occurrence (cycle.source (overlaps.next index)).position).key.1 :=
  (congrArg Prod.snd (cycle.source_coordinates index)).symm.trans
    ((congrArg vertices.coordinate (overlaps.adjacent index)).trans
      (congrArg Prod.fst (cycle.source_coordinates (overlaps.next index))))

/-- A directed base endpoint join identifies the incoming position with the outgoing row's actual predecessor.

The retained cyclic predecessor supplies another incoming occurrence with
that same target coordinate. Target uniqueness on the original inward
boundary identifies their bounded positions while retaining both sheets.
-/
theorem previous_position (overlaps : BranchOverlaps cycle start square)
    (first last : Fin cycle.edges.length)
    (joined : (boundary.occurrence (cycle.source first).position).key.2 =
      (boundary.occurrence (cycle.source last).position).key.1) :
    (cycle.source first).position = (cycle.source (overlaps.previous last)).position := by
  have predecessor := overlaps.adjacent_key (overlaps.previous last)
  rewrite [overlaps.next_previous last] at predecessor
  exact boundary.target_index_eq _ _ (joined.trans predecessor.symm)

/-- Read the same original branch overlap stored at one bounded closed-packet source. -/
@[expose] def get (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    VertexBank.BranchOverlap domains vertices (faces.holes[hole.val]'hole.isLt).index
      (cycle.edges[index.val]'index.isLt).start (source_inside cycle index) start :=
  ForSquare.get overlaps.val index

/-- The next stored chart's y program agrees with the actual original target vertex's cached root program.

The original packet's cyclic endpoint identity transports the next entry's
same-bank comparison. Its actual finite-request indices and root samples
are retained, including on the original closing edge.
-/
def target_parameter (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    NamedEquivalent (overlaps.get (overlaps.next index)).val.coordinate.image.2.name
      (vertices.value (cycle.edges[index.val]'index.isLt).finish).name :=
  (overlaps.get (overlaps.next index)).parameter.transport rfl
    (congrArg (fun vertex => (vertices.value vertex).name) (overlaps.adjacent index).symm)

/-- The next stored chart's x program agrees with the exact original target coordinate of the same indexed edge. -/
def target_base (overlaps : BranchOverlaps cycle start square) (index : Fin cycle.edges.length) :
    NamedEquivalent (overlaps.get (overlaps.next index)).val.coordinate.image.1.name
      (Named.exact (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish)) :=
  (overlaps.get (overlaps.next index)).val.base.transport rfl
    (congrArg (fun vertex => Named.exact (vertices.coordinate vertex))
      (overlaps.adjacent index).symm)

/-- Actual whole-edge x programs agree at every cyclic packet join, including the final-to-first join. -/
def seam_base (overlaps : BranchOverlaps cycle start square)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length) :
    NamedEquivalent (targets.overlap index).coordinate.image.1.name
      (sources.overlap (overlaps.next index)).coordinate.image.1.name :=
  (targets.target_base index).trans ((sources.source_base (overlaps.next index)).transport rfl
    (congrArg (fun vertex => Named.exact (vertices.coordinate vertex)) (overlaps.adjacent index).symm)).symm

/-- The actual retained cap x programs agree at every original cyclic packet join. -/
def cap_seam_base (overlaps : BranchOverlaps cycle start square)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length) :
    NamedEquivalent (targets.capCoordinate index).image.1.name
      (sources.capCoordinate (overlaps.next index)).image.1.name :=
  (overlaps.seam_base sources targets index).transport
    (congrArg (fun image => image.1.name) (targets.capCoordinate_image index)).symm
    (congrArg (fun image => image.1.name) (sources.capCoordinate_image (overlaps.next index))).symm

variable (cells refined boundary cycle vertices identified)
  (ambient : Geometry.Rational.Box)
  (ambient_eq : ambient = domains.val.bank.ambient)

/-- Actual whole-edge y programs agree through their same cached vertex root at every cyclic packet join.

Both endpoint banks are already retained. The original indexed cyclic
identity transports their same-root comparisons, including at the closing
edge; no point program or branch inverse is constructed by this request.
-/
def seam_parameter (overlaps : BranchOverlaps cycle start square)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length) :
    NamedEquivalent (targets.overlap index).coordinate.image.2.name
      (sources.overlap (overlaps.next index)).coordinate.image.2.name :=
  (At.target_parameter (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
    (vertices := vertices) (identified := identified) (overlaps := overlaps)
    (ambient := ambient) (ambient_eq := ambient_eq) targets index).trans
    ((At.source_parameter (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
      (vertices := vertices) (identified := identified) (overlaps := overlaps)
      (ambient := ambient) (ambient_eq := ambient_eq) sources
      (overlaps.next index)).transport rfl
        (congrArg (fun vertex => (vertices.value vertex).name) (overlaps.adjacent index).symm)).symm

/-- The actual retained cap y programs agree through the same original cached cyclic vertex root.

Both already retained endpoint banks reuse their original whole-program
comparison. Equal-family transport changes neither geometric channel,
including at the original packet's final-to-first join.
-/
def cap_seam_parameter (overlaps : BranchOverlaps cycle start square)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length) :
    NamedEquivalent (targets.capCoordinate index).image.2.name
      (sources.capCoordinate (overlaps.next index)).image.2.name :=
  (seam_parameter (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
    (vertices := vertices) (identified := identified) (ambient := ambient) (ambient_eq := ambient_eq)
    overlaps sources targets index).transport
      (congrArg (fun image => image.2.name) (targets.capCoordinate_image index)).symm
      (congrArg (fun image => image.2.name) (sources.capCoordinate_image (overlaps.next index))).symm

end BranchOverlaps

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
