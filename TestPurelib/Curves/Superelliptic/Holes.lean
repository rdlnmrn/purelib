module

public import TestPurelib.Curves.Superelliptic.Grid
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
public import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.MeshCoords
public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Holes.Segments
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Overlap
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Topology.Polygon.Stokes

/-! # Superelliptic holes constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid Cap)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations (Lift)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Purelib.Geometry
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

/-- The cubic cover constructs every inward hole source word from the original framing and retained exteriors. -/
private def quintic_hole_boundaries
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) :
    (neighbors : prepared.faces.HoleNeighborBank) × realized.sewn.1.HoleBoundaries neighbors :=
  let neighbors := quintic_framed_grid.holeNeighbors prepared.faces
  ⟨neighbors, Exteriors.HoleBoundaries.ofNeighbors realized.sewn.1 neighbors⟩

/-- The original double cover builds the same complete ordered hole-word cache without caller-supplied adjacency. -/
private def quartic_double_hole_boundaries
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) :
    (neighbors : prepared.faces.HoleNeighborBank) × realized.sewn.1.HoleBoundaries neighbors :=
  let neighbors := quartic_double_framed_grid.holeNeighbors prepared.faces
  ⟨neighbors, Exteriors.HoleBoundaries.ofNeighbors realized.sewn.1 neighbors⟩

set_option genInjectivity false in
/-- The original cubic hole-word, continuation and path owners form one exact retained construction type. -/
public structure QuinticHoleLift
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) : Type 2 where
  /-- Retained hole-neighbor bank for the cubic cover. -/
  neighbors : prepared.faces.HoleNeighborBank
  /-- Inward hole boundary word at the selected hole index. -/
  boundary : realized.sewn.1.HoleBoundary neighbors hole
  /-- Retained root continuations around the hole boundary. -/
  continuations : boundary.Continuations realized.identified
  /-- Lifted sheet path family and return map built from the continuations. -/
  lift : continuations.Lift

/-- The cubic cover constructs actual inward sheet paths and their return map from its same original cached words. -/
private def quintic_hole_lift
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    QuinticHoleLift prepared realized hole :=
  let original := quintic_hole_boundaries prepared realized
  let boundary := original.2.get hole
  let continuations := boundary.continueAll realized.identified
  ⟨original.1, boundary, continuations, Lift.ofContinuations continuations⟩

set_option genInjectivity false in
/-- The original double-cover hole-word, continuation and path owners retain the same exact dependent type. -/
public structure QuarticDoubleHoleLift
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) : Type 2 where
  /-- Retained hole-neighbor bank for the double cover. -/
  neighbors : prepared.faces.HoleNeighborBank
  /-- Inward hole boundary word at the selected hole index. -/
  boundary : realized.sewn.1.HoleBoundary neighbors hole
  /-- Retained root continuations around the hole boundary. -/
  continuations : boundary.Continuations realized.identified
  /-- Lifted sheet path family and return map built from the continuations. -/
  lift : continuations.Lift

/-- The original double cover builds the same complete actual path family without supplied continuation evidence. -/
private def quartic_double_hole_lift
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    QuarticDoubleHoleLift prepared realized hole :=
  let original := quartic_double_hole_boundaries prepared realized
  let boundary := original.2.get hole
  let continuations := boundary.continueAll realized.identified
  ⟨original.1, boundary, continuations, Lift.ofContinuations continuations⟩

/-- The cubic cover retains its original path cache and constructs its actual closed first-return word. -/
private def quintic_hole_cycle
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 3) :
    (original : QuinticHoleLift prepared realized hole) × original.lift.Cycle base :=
  let original := quintic_hole_lift prepared realized hole
  ⟨original, Lift.Cycle.ofBase original.lift base⟩

/-- The original double cover closes its actual hole return orbit through that same retained path cache. -/
private def quartic_double_hole_cycle
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 2) :
    (original : QuarticDoubleHoleLift prepared realized hole) × original.lift.Cycle base :=
  let original := quartic_double_hole_lift prepared realized hole
  ⟨original, Lift.Cycle.ofBase original.lift base⟩

/-- The cubic hole word prepares original occurrence inverse banks using its actual retained cell and mesh data. -/
private def quintic_hole_coordinates
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) : Exteriors.HoleBoundary.Coordinates original.boundary :=
  Exteriors.HoleBoundary.Coordinates.ofBoundary prepared.cells prepared.refined original.boundary

/-- The original double-cover hole word constructs the same retained original-occurrence inverse banks. -/
private def quartic_double_hole_coordinates
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) : Exteriors.HoleBoundary.Coordinates original.boundary :=
  Exteriors.HoleBoundary.Coordinates.ofBoundary prepared.cells prepared.refined original.boundary

/-- Every original cubic hole occurrence constructs its complete signed curve program at any rational unit parameter. -/
private def quintic_hole_edge_samples
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole)
    (coordinates : Exteriors.HoleBoundary.Coordinates original.boundary)
    (position : Fin original.boundary.keys.length) (sheet : Fin 3)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
  Exteriors.HoleBoundary.Coordinates.samples prepared.cells prepared.refined original.boundary coordinates
    position sheet time inside

/-- The original double cover supplies whole-edge samples from its same signed occurrences and inverse caches. -/
private def quartic_double_hole_edge_samples
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole)
    (coordinates : Exteriors.HoleBoundary.Coordinates original.boundary)
    (position : Fin original.boundary.keys.length) (sheet : Fin 2)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
  Exteriors.HoleBoundary.Coordinates.samples prepared.cells prepared.refined original.boundary coordinates
    position sheet time inside

/-- The cubic hole's retained whole-edge output constructs both branch channels without supplied containment. -/
private def quintic_hole_edge_overlap
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) (position : Fin original.boundary.keys.length)
    {coordinates : (original.boundary.occurrence position).Coordinates} {sheet : Fin 3}
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : Exteriors.Occurrence.Samples (original.boundary.occurrence position) coordinates sheet time inside)
    (start : Nat) :=
  original.boundary.branchOverlap quintic_branch_domains position retained start

/-- The double cover's full signed edge output supplies its actual geometric source to the same branch constructor. -/
private def quartic_double_hole_edge_overlap
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) (position : Fin original.boundary.keys.length)
    {coordinates : (original.boundary.occurrence position).Coordinates} {sheet : Fin 2}
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : Exteriors.Occurrence.Samples (original.boundary.occurrence position) coordinates sheet time inside)
    (start : Nat) :=
  original.boundary.branchOverlap quartic_double_branch_domains position retained start

/-- Both cubic branch channels answer finite requests from one already retained whole-edge overlap. -/
private def quintic_hole_edge_overlap_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) (position : Fin original.boundary.keys.length)
    {coordinates : (original.boundary.occurrence position).Coordinates} {sheet : Fin 3}
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    {retained : Exteriors.Occurrence.Samples (original.boundary.occurrence position) coordinates sheet time inside}
    {start : Nat}
    (overlap : ChartDomains.Overlap quintic_branch_domains
      (prepared.faces.holes[hole.val]'hole.isLt).index ((original.boundary.occurrence position).point time)
      (original.boundary.point_inside position inside) retained.value retained.geometric start)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  branch_overlap_requests overlap leftStart rightStart epsilon positive

/-- The double-cover branch requests consume the same already retained whole-edge overlap in both channels. -/
private def quartic_double_hole_edge_overlap_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) (position : Fin original.boundary.keys.length)
    {coordinates : (original.boundary.occurrence position).Coordinates} {sheet : Fin 2}
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    {retained : Exteriors.Occurrence.Samples (original.boundary.occurrence position) coordinates sheet time inside}
    {start : Nat}
    (overlap : ChartDomains.Overlap quartic_double_branch_domains
      (prepared.faces.holes[hole.val]'hole.isLt).index ((original.boundary.occurrence position).point time)
      (original.boundary.point_inside position inside) retained.value retained.geometric start)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  branch_overlap_requests overlap leftStart rightStart epsilon positive

/-- The actual cubic hole packet constructs a branch overlap at every same retained ordered source vertex. -/
private def quintic_hole_branch_overlaps
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    (cycle : original.lift.Cycle base) (start : Nat) :
    BranchOverlaps (domains := quintic_branch_domains) cycle start :=
  let coordinates := quintic_hole_coordinates prepared realized hole original
  (BranchOverlaps.ofCycle (domains := quintic_branch_domains) (cells := prepared.cells)
    (refined := prepared.refined) (boundary := original.boundary) cycle coordinates start).val

/-- The original double-cover hole packet reuses its actual common vertex programs in the same branch charts. -/
private def quartic_double_hole_branch_overlaps
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    (cycle : original.lift.Cycle base) (start : Nat) :
    BranchOverlaps (domains := quartic_double_branch_domains) cycle start :=
  let coordinates := quartic_double_hole_coordinates prepared realized hole original
  (BranchOverlaps.ofCycle (domains := quartic_double_branch_domains) (cells := prepared.cells)
    (refined := prepared.refined) (boundary := original.boundary) cycle coordinates start).val

/-- Both actual endpoints of every cubic packet edge answer branch-coordinate comparisons from their stored caches. -/
private def quintic_hole_branch_overlap_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start) (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.get index).val.base.compare leftStart rightStart epsilon positive,
    (overlaps.get index).parameter.compare leftStart rightStart epsilon positive,
    (overlaps.target_base index).compare leftStart rightStart epsilon positive,
    (overlaps.target_parameter index).compare leftStart rightStart epsilon positive)

/-- The double cover's complete closed hole word retains source and cyclic-target comparisons for both channels. -/
private def quartic_double_hole_branch_overlap_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.get index).val.base.compare leftStart rightStart epsilon positive,
    (overlaps.get index).parameter.compare leftStart rightStart epsilon positive,
    (overlaps.target_base index).compare leftStart rightStart epsilon positive,
    (overlaps.target_parameter index).compare leftStart rightStart epsilon positive)

/-- Every actual cubic packet edge constructs its reading at any rational unit parameter from the retained bank. -/
private def quintic_hole_packet_readings
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) : overlaps.At time inside :=
  overlaps.atParameter time inside

/-- Both cubic chart channels answer requests from the same already retained actual packet-edge reading. -/
private def quintic_hole_packet_reading_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((readings.base_equivalent index).compare leftStart rightStart epsilon positive,
    (readings.parameter index).compare leftStart rightStart epsilon positive)

/-- Actual cubic whole-edge programs compare both channels at every cyclic join, including final-to-first. -/
private def quintic_hole_packet_join_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.seam_base sources targets index).compare leftStart rightStart epsilon positive,
    (BranchOverlaps.seam_parameter (cells := prepared.cells) (refined := prepared.refined)
      (boundary := original.boundary) (cycle := cycle) (vertices := realized.vertices)
      (identified := realized.identified)
      (ambient := prepared.ambient) (ambient_eq := prepared.ambient_eq)
      overlaps sources targets index).compare leftStart rightStart epsilon positive)

/-- Every double-cover packet edge constructs its reading at any rational unit parameter from the retained bank. -/
private def quartic_double_hole_packet_readings
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) : overlaps.At time inside :=
  overlaps.atParameter time inside

/-- Both double-cover chart channels answer requests from the same already retained actual packet-edge reading. -/
private def quartic_double_hole_packet_reading_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((readings.base_equivalent index).compare leftStart rightStart epsilon positive,
    (readings.parameter index).compare leftStart rightStart epsilon positive)

/-- Actual double-cover whole-edge programs compare both channels at every cyclic join, including final-to-first. -/
private def quartic_double_hole_packet_join_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.seam_base sources targets index).compare leftStart rightStart epsilon positive,
    (BranchOverlaps.seam_parameter (cells := prepared.cells) (refined := prepared.refined)
      (boundary := original.boundary) (cycle := cycle) (vertices := realized.vertices)
      (identified := realized.identified)
      (ambient := prepared.ambient) (ambient_eq := prepared.ambient_eq)
      overlaps sources targets index).compare leftStart rightStart epsilon positive)

/-- Every actual cubic packet retains its constructed geometric cap for all point and seam requests. -/
private def quintic_hole_packet_cap
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start) := overlaps.cap

/-- Actual cubic packet tails enter the retained cap without changing either original image program. -/
private theorem quintic_hole_packet_cap_contains
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.cap.box.Contains ((readings.overlap index).input.sample stage) ∧
      (readings.capCoordinate index).image = (readings.overlap index).coordinate.image :=
  ⟨readings.cap_inside index stage, readings.capCoordinate_image index⟩

/-- Retained cubic cap readings answer both packet-channel comparisons and their own curve equation. -/
private def quintic_hole_packet_cap_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((readings.cap_base index).compare leftStart rightStart epsilon positive,
    (readings.cap_parameter index).compare leftStart rightStart epsilon positive,
    (readings.capCoordinate index).image_equation.compare leftStart rightStart epsilon positive)

/-- The actual cubic cap programs answer both comparisons at every retained cyclic packet join. -/
private def quintic_hole_packet_cap_join_requests
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.cap_seam_base sources targets index).compare leftStart rightStart epsilon positive,
    (BranchOverlaps.cap_seam_parameter (cells := prepared.cells) (refined := prepared.refined)
      (boundary := original.boundary) (cycle := cycle) (vertices := realized.vertices)
      (identified := realized.identified)
      (ambient := prepared.ambient) (ambient_eq := prepared.ambient_eq)
      overlaps sources targets index).compare leftStart rightStart epsilon positive)

/-- Every actual original double-cover packet retains its constructed geometric cap for all point and seam requests. -/
private def quartic_double_hole_packet_cap
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start) := overlaps.cap

/-- Actual original double-cover packet tails enter the retained cap without changing either original image program. -/
private theorem quartic_double_hole_packet_cap_contains
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.cap.box.Contains ((readings.overlap index).input.sample stage) ∧
      (readings.capCoordinate index).image = (readings.overlap index).coordinate.image :=
  ⟨readings.cap_inside index stage, readings.capCoordinate_image index⟩

/-- Retained original double-cover cap readings answer both packet-channel comparisons and their own curve equation. -/
private def quartic_double_hole_packet_cap_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((readings.cap_base index).compare leftStart rightStart epsilon positive,
    (readings.cap_parameter index).compare leftStart rightStart epsilon positive,
    (readings.capCoordinate index).image_equation.compare leftStart rightStart epsilon positive)

/-- The actual original double-cover cap programs answer both comparisons at every retained cyclic packet join. -/
private def quartic_double_hole_packet_cap_join_requests
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (index : Fin cycle.edges.length)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  ((overlaps.cap_seam_base sources targets index).compare leftStart rightStart epsilon positive,
    (BranchOverlaps.cap_seam_parameter (cells := prepared.cells) (refined := prepared.refined)
      (boundary := original.boundary) (cycle := cycle) (vertices := realized.vertices)
      (identified := realized.identified)
      (ambient := prepared.ambient) (ambient_eq := prepared.ambient_eq)
      overlaps sources targets index).compare leftStart rightStart epsilon positive)

/-- The actual cubic packet constructs its separated inner cap without a supplied radius or floor. -/
private def quintic_hole_packet_inner_cap
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start) := overlaps.innerCap

/-- Every actual cubic packet parameter has its shared positive lower bound and stays nonzero. -/
private theorem quintic_hole_packet_parameter_lower
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage) ∧
      (readings.overlap index).input.sample stage ≠ 0 :=
  ⟨readings.parameter_lower index stage, readings.parameter_nonzero index stage⟩

/-- The retained cubic parameter program constructs its own division preparation from the same shared floor. -/
private def quintic_hole_packet_parameter_preparation
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) := readings.possibleApart index

/-- The actual cubic parameter samples avoid the entire retained smaller cap square. -/
private theorem quintic_hole_packet_inner_separation
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    (inner : overlaps.InnerCap)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    ¬inner.val.box.Contains ((readings.overlap index).input.sample stage) :=
  readings.innerCap_outside inner index stage

/-- The actual original double-cover packet constructs its separated inner cap without a supplied radius or floor. -/
private def quartic_double_hole_packet_inner_cap
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start) := overlaps.innerCap

/-- Every actual original double-cover packet parameter has its shared positive lower bound and stays nonzero. -/
private theorem quartic_double_hole_packet_parameter_lower
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq ((readings.overlap index).input.sample stage) ∧
      (readings.overlap index).input.sample stage ≠ 0 :=
  ⟨readings.parameter_lower index stage, readings.parameter_nonzero index stage⟩

/-- The retained double-cover parameter program constructs division preparation from the same shared floor. -/
private def quartic_double_hole_packet_parameter_preparation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) := readings.possibleApart index

/-- The actual original double-cover parameter samples avoid the entire retained smaller cap square. -/
private theorem quartic_double_hole_packet_inner_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (inner : overlaps.InnerCap)
    {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (index : Fin cycle.edges.length) (stage : Nat) :
    ¬inner.val.box.Contains ((readings.overlap index).input.sample stage) :=
  readings.innerCap_outside inner index stage

/-- The cubic cover retains its original lift and constructs all closed return components without supplied labels. -/
private def quintic_hole_cycles
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (original : QuinticHoleLift prepared realized hole) × original.lift.Cycles :=
  let original := quintic_hole_lift prepared realized hole
  ⟨original, Lift.Cycles.ofLift original.lift⟩

/-- The original double cover builds the same complete closed-component bank from its actual return map. -/
private def quartic_double_hole_cycles
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (original : QuarticDoubleHoleLift prepared realized hole) × original.lift.Cycles :=
  let original := quartic_double_hole_lift prepared realized hole
  ⟨original, Lift.Cycles.ofLift original.lift⟩

/-- The cubic closed-component bank covers every original hole occurrence at every original source sheet. -/
private theorem quintic_hole_cycles_cover
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quintic_hole_cycles prepared realized hole).2.Covers :=
  (quintic_hole_cycles prepared realized hole).2.covers

/-- The original double-cover bank covers every original occurrence without a supplied component decomposition. -/
private theorem quartic_double_hole_cycles_cover
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quartic_double_hole_cycles prepared realized hole).2.Covers :=
  (quartic_double_hole_cycles prepared realized hole).2.covers

/-- Each constructed cubic first-return word closes at its own original first-position source sheet. -/
private theorem quintic_hole_cycle_closed
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 3) :
    (quintic_hole_cycle prepared realized hole base).2.Closed :=
  (quintic_hole_cycle prepared realized hole base).2.closed

/-- Each original double-cover first-return word closes without any supplied monodromy or endpoint certificate. -/
private theorem quartic_double_hole_cycle_closed
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 2) :
    (quartic_double_hole_cycle prepared realized hole base).2.Closed :=
  (quartic_double_hole_cycle prepared realized hole base).2.closed

/-- Every edge of each automatically closed cubic hole word survives the same actual boundary cancellation. -/
private theorem quintic_hole_cycle_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 3)
    (edge : Stokes.OrientedEdge realized.vertices.count)
    (member : edge ∈ (quintic_hole_cycle prepared realized hole base).2.edges) :
    edge ∈ realized.incidence.triangulation.boundary :=
  (quintic_hole_cycle prepared realized hole base).2.mem realized.incidence edge member

/-- Every original double-cover closed-word edge has its same remaining-boundary incidence. -/
private theorem quartic_double_hole_cycle_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (base : Fin 2)
    (edge : Stokes.OrientedEdge realized.vertices.count)
    (member : edge ∈ (quartic_double_hole_cycle prepared realized hole base).2.edges) :
    edge ∈ realized.incidence.triangulation.boundary :=
  (quartic_double_hole_cycle prepared realized hole base).2.mem realized.incidence edge member

/-- Every constructed cubic hole path has the same original starting vertex and its actual computed return sheet. -/
private theorem quintic_hole_lift_endpoints
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (sheet : Fin 3) :
    (quintic_hole_lift prepared realized hole).lift.Endpoints sheet :=
  (quintic_hole_lift prepared realized hole).lift.paths_endpoints sheet

/-- The original double-cover hole paths satisfy the same exact indexed endpoint law at both source labels. -/
private theorem quartic_double_hole_lift_endpoints
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (sheet : Fin 2) :
    (quartic_double_hole_lift prepared realized hole).lift.Endpoints sheet :=
  (quartic_double_hole_lift prepared realized hole).lift.paths_endpoints sheet

/-- The cubic return cache follows the actual original signed moves and corner transports in stored order. -/
private theorem quintic_hole_lift_transport
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quintic_hole_lift prepared realized hole).lift.TransportAgreement :=
  (quintic_hole_lift prepared realized hole).lift.transport_agreement

/-- The original double-cover return cache satisfies the same actual transport agreement without extra evidence. -/
private theorem quartic_double_hole_lift_transport
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quartic_double_hole_lift prepared realized hole).lift.TransportAgreement :=
  (quartic_double_hole_lift prepared realized hole).lift.transport_agreement

/-- The cubic hole lift splits its same original bounded spine into four actual ordered side paths. -/
private theorem quintic_hole_lift_sides
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quintic_hole_lift prepared realized hole).lift.SideSegments :=
  (quintic_hole_lift prepared realized hole).lift.side_segments

/-- The original double cover retains every original hole occurrence and positional endpoint in the same four cuts. -/
private theorem quartic_double_hole_lift_sides
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quartic_double_hole_lift prepared realized hole).lift.SideSegments :=
  (quartic_double_hole_lift prepared realized hole).lift.side_segments

/-- The cubic inward return intertwines with its original inverse grid-hole boundary through the same anchor label. -/
private theorem quintic_hole_lift_grid_return
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quintic_hole_lift prepared realized hole).lift.GridAgreement :=
  (quintic_hole_lift prepared realized hole).lift.grid_agreement

/-- The original double-cover return satisfies the same actual grid comparison without a supplied conjugacy. -/
private theorem quartic_double_hole_lift_grid_return
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    (quartic_double_hole_lift prepared realized hole).lift.GridAgreement :=
  (quartic_double_hole_lift prepared realized hole).lift.grid_agreement

/-- The actual retained inward branch-hole return constructs a complete sheet cycle without a supplied certificate. -/
private theorem quintic_hole_single_cycle
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    Fin.Bijection.IsSingleCycle (quintic_hole_lift prepared realized hole).lift.matching :=
  (quintic_hole_lift prepared realized hole).lift.singleCycle

/-- Every original first-return hole word includes all original sheets and the complete ordered boundary length. -/
private theorem quintic_hole_complete_cycle
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (base : Fin 3) (original : QuinticHoleLift prepared realized hole)
    (cycle : original.lift.Cycle base) :
    cycle.orbit.labels.length = 3 ∧ cycle.edges.length = 3 * original.boundary.keys.length :=
  ⟨cycle.orbit_length, cycle.complete_length⟩

/-- The actual retained inward branch-hole return constructs a complete sheet cycle without a supplied certificate. -/
private theorem quartic_double_hole_single_cycle
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) :
    Fin.Bijection.IsSingleCycle (quartic_double_hole_lift prepared realized hole).lift.matching :=
  (quartic_double_hole_lift prepared realized hole).lift.singleCycle

/-- Every original first-return hole word includes all original sheets and the complete ordered boundary length. -/
private theorem quartic_double_hole_complete_cycle
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (base : Fin 2) (original : QuarticDoubleHoleLift prepared realized hole)
    (cycle : original.lift.Cycle base) :
    cycle.orbit.labels.length = 2 ∧ cycle.edges.length = 2 * original.boundary.keys.length :=
  ⟨cycle.orbit_length, cycle.complete_length⟩

/-- The saved branch-hole family returns its unique original packet without another orbit or path traversal. -/
private def quintic_hole_unique_packet
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole)
    (family : original.lift.Cycles) := family.only

/-- The original family has exactly one saved component. -/
private theorem quintic_hole_one_component
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole)
    (family : original.lift.Cycles) : family.cycles.length = 1 :=
  family.length_eq_one

/-- The closed hole word has distinct source vertices, distinct edges and at least four occurrences. -/
private theorem quintic_hole_simple_cycle
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole)
    (base : Fin 3) (cycle : original.lift.Cycle base) :
    (cycle.edges.map Stokes.OrientedEdge.start).Nodup ∧ cycle.edges.Nodup ∧ 4 ≤ cycle.edges.length :=
  ⟨cycle.simple, cycle.edges_nodup, cycle.length_ge_four⟩

/-- The actual simple closed hole word contains no original edge together with its reverse. -/
private theorem quintic_hole_cycle_no_reverse
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole)
    (base : Fin 3) (cycle : original.lift.Cycle base)
    (edge : Stokes.OrientedEdge realized.vertices.count) (member : edge ∈ cycle.edges) :
    edge.reverse ∉ cycle.edges := cycle.no_reverse edge member

/-- The saved branch-hole family returns its unique original packet without another orbit or path traversal. -/
private def quartic_double_hole_unique_packet
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole)
    (family : original.lift.Cycles) := family.only

/-- The original family has exactly one saved component. -/
private theorem quartic_double_hole_one_component
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole)
    (family : original.lift.Cycles) : family.cycles.length = 1 :=
  family.length_eq_one

/-- The closed hole word has distinct source vertices, distinct edges and at least four occurrences. -/
private theorem quartic_double_hole_simple_cycle
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole)
    (base : Fin 2) (cycle : original.lift.Cycle base) :
    (cycle.edges.map Stokes.OrientedEdge.start).Nodup ∧ cycle.edges.Nodup ∧ 4 ≤ cycle.edges.length :=
  ⟨cycle.simple, cycle.edges_nodup, cycle.length_ge_four⟩

/-- The actual simple closed hole word contains no original edge together with its reverse. -/
private theorem quartic_double_hole_cycle_no_reverse
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole)
    (base : Fin 2) (cycle : original.lift.Cycle base)
    (edge : Stokes.OrientedEdge realized.vertices.count) (member : edge ∈ cycle.edges) :
    edge.reverse ∉ cycle.edges := cycle.no_reverse edge member

/-- Every edge of every automatically constructed cubic hole path survives the actual ordinary-cell cancellation. -/
private theorem quintic_hole_lift_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (sheet : Fin 3)
    (edge : Stokes.OrientedEdge realized.vertices.count)
    (member : edge ∈ (quintic_hole_lift prepared realized hole).lift.paths sheet) :
    edge ∈ realized.incidence.triangulation.boundary :=
  (quintic_hole_lift prepared realized hole).lift.paths_mem realized.incidence sheet edge member

/-- Every original double-cover hole-path edge has the same actual remaining-boundary incidence. -/
private theorem quartic_double_hole_lift_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length) (sheet : Fin 2)
    (edge : Stokes.OrientedEdge realized.vertices.count)
    (member : edge ∈ (quartic_double_hole_lift prepared realized hole).lift.paths sheet) :
    edge ∈ realized.incidence.triangulation.boundary :=
  (quartic_double_hole_lift prepared realized hole).lift.paths_mem realized.incidence sheet edge member

/-- Every original sheet lift of the internally constructed cubic hole words survives the actual cancellation. -/
private theorem quintic_hole_boundary_edges
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (index : Fin ((quintic_hole_boundaries prepared realized).2.get hole).keys.length) (sheet : Fin 3) :
    realized.identified.occurrenceEdge
      (((quintic_hole_boundaries prepared realized).2.get hole).occurrence index) sheet ∈
        realized.incidence.triangulation.boundary :=
  ((quintic_hole_boundaries prepared realized).2.get hole).edge_mem realized.incidence index sheet

/-- Every original double-cover sheet lift of its constructed inward hole words survives the same incidence. -/
private theorem quartic_double_hole_boundary_edges
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (index : Fin ((quartic_double_hole_boundaries prepared realized).2.get hole).keys.length) (sheet : Fin 2) :
    realized.identified.occurrenceEdge
      (((quartic_double_hole_boundaries prepared realized).2.get hole).occurrence index) sheet ∈
        realized.incidence.triangulation.boundary :=
  ((quartic_double_hole_boundaries prepared realized).2.get hole).edge_mem realized.incidence index sheet

/-- The quintic cubic constructs remaining-boundary origins and original attachment targets without supplied matches. -/
private def quintic_remaining_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) :
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence realized.meshes) ×
      (sides : realized.SidePreparation) × assembly.BoundaryPreparation sides.sides :=
  let assembly := realized.incidence
  let sides := realized.prepareSides quintic_framed_grid.frame
  let boundary := assembly.prepareBoundary sides.sides
  ⟨assembly, sides, boundary⟩

/-- The original double cover constructs the same retained source and hole/frame certificate banks internally. -/
private def quartic_double_remaining_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) :
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence realized.meshes) ×
      (sides : realized.SidePreparation) × assembly.BoundaryPreparation sides.sides :=
  let assembly := realized.incidence
  let sides := realized.prepareSides quartic_double_framed_grid.frame
  let boundary := assembly.prepareBoundary sides.sides
  ⟨assembly, sides, boundary⟩

end

end TestPurelib.Curves.Superelliptic.Inputs
