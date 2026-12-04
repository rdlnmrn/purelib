module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionBoundaryParameters
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.Fin.Check

/-! # The original successor word of a compact projected triangle boundary -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {regions : FacePartition.Bank stage.incidence bank.assignment} {label : Fin next.flat.faceCount}
  {gluing : Gluing (regions.get label).2.triangulation}
  {orders : VectorData (LinkOrder (regions.get label).2.triangulation) (regions.get label).1.vertexCount}

/-- Materialize the exact target intervals in their original compact boundary slot order. -/
public abbrev BoundaryIntervals (regions : FacePartition.Bank stage.incidence bank.assignment)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) (label : Fin next.flat.faceCount) :=
  DependentVector fun index : Fin (regions.get label).2.triangulation.boundary.length =>
    BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index

namespace BoundaryIntervals

/-- Build every original compact boundary record directly from the retained paired seam outcomes. -/
public def build (regions : FacePartition.Bank stage.incidence bank.assignment)
    (closed : stage.owner.boundary.length = 0) (seams : PairBank bank ready rightMesh)
    (resolved : ∀ pair, (seams.get pair).Resolved) (label : Fin next.flat.faceCount) :
    BoundaryIntervals regions ready rightMesh label :=
  DependentVector.ofFn (readBoundary regions closed seams resolved label)

variable {intervals : BoundaryIntervals regions ready rightMesh label}

/-- The original cyclic target side selected by an actual compact boundary slot. -/
@[expose] public def side (intervals : BoundaryIntervals regions ready rightMesh label)
    (index : Fin (regions.get label).2.triangulation.boundary.length) : Fin 3 :=
  (intervals.get index).targetEdge.position

/-- The actual exterior successor passes through this original triangle vertex with its exact clocks. -/
@[expose] public def AtCorner (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) (side : Fin 3)
    (index : Fin (regions.get label).2.triangulation.boundary.length) : Prop :=
  let successor := surface.nextBoundary index
  intervals.side index = side ∧ intervals.side successor = Corner.nextPosition side ∧
    (intervals.get index).clocks.2 = 1 ∧ (intervals.get successor).clocks.1 = 0

/-- Decide the actual two side indices and two rational endpoint clocks. -/
public instance (surface : Manifold gluing orders) (side : Fin 3)
    (index : Fin (regions.get label).2.triangulation.boundary.length) :
    Decidable (intervals.AtCorner surface side index) := by
  unfold AtCorner
  infer_instance

set_option genInjectivity false in
/-- The actual boundary location of one original triangle corner, or its exact failed finite search. -/
public inductive CornerAttempt (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) (side : Fin 3) where
  /-- The indicated original compact boundary slot reaches the actual next triangle side at its endpoint. -/
  | found (index : Fin (regions.get label).2.triangulation.boundary.length)
      (atCorner : intervals.AtCorner surface side index)
  /-- No original compact boundary slot realizes this ordered corner and its endpoint clocks. -/
  | missing (noIndex : ∀ index, ¬ intervals.AtCorner surface side index)

/-- Find the first actual compact boundary occurrence of the original triangle corner. -/
public def locateCorner (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) (side : Fin 3) : CornerAttempt intervals surface side :=
  match Check.check (fun index => ¬ intervals.AtCorner surface side index) with
  | .valid missing => .missing missing
  | .invalid index rejected =>
    if present : intervals.AtCorner surface side index then .found index present
    else (rejected present).elim

set_option genInjectivity false in
/-- The three actual original corner occurrences and all remaining straight successor observations. -/
public structure Outline (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) where
  /-- The original compact slot at each original triangle corner. -/
  corner : Fin 3 → Fin (regions.get label).2.triangulation.boundary.length
  /-- The actual outgoing side and exact clock at every selected slot and its successor. -/
  original : ∀ side, intervals.AtCorner surface side (corner side)
  /-- Every other actual compact boundary slot continues along the same original side. -/
  straight : ∀ index, (∀ side, index ≠ corner side) →
    intervals.side index = intervals.side (surface.nextBoundary index)

/-- The three original corner slots are distinct because they name distinct actual incoming sides. -/
public theorem Outline.corner_injective {surface : Manifold gluing orders} (outline : Outline intervals surface) :
    Function.Injective outline.corner := by
  intro first last same
  exact (outline.original first).1.symm.trans ((congrArg intervals.side same).trans (outline.original last).1)

set_option genInjectivity false in
/-- Report an absent original triangle corner or any actual unmatched nonstraight boundary occurrence. -/
public inductive Outcome (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) where
  /-- The side's exact endpoint transition is absent. -/
  | missing (side : Fin 3) (noIndex : ∀ index, ¬ intervals.AtCorner surface side index)
  /-- Every original corner was found, but the named other slot fails exact same-side continuation. -/
  | nonstraight (corner : Fin 3 → Fin (regions.get label).2.triangulation.boundary.length)
      (original : ∀ side, intervals.AtCorner surface side (corner side))
      (index : Fin (regions.get label).2.triangulation.boundary.length)
      (failed : ¬ ((∀ side, index ≠ corner side) →
        intervals.side index = intervals.side (surface.nextBoundary index)))
  /-- The actual compact boundary has the three original corner transitions and all other joins straight. -/
  | ready (outline : Outline intervals surface)

/-- Check the original compact successor word, keeping the exact first failed corner or straight slot. -/
public def inspect (intervals : BoundaryIntervals regions ready rightMesh label)
    (surface : Manifold gluing orders) : Outcome intervals surface := by
  let locate := intervals.locateCorner surface
  match locate 0, locate 1, locate 2 with
  | .missing failed, _, _ => exact .missing 0 failed
  | _, .missing failed, _ => exact .missing 1 failed
  | _, _, .missing failed => exact .missing 2 failed
  | .found zero atZero, .found one atOne, .found two atTwo =>
    let corners (side : Fin 3) : Fin (regions.get label).2.triangulation.boundary.length :=
      Fin.cases zero (Fin.cases one (fun _ => two)) side
    have original (side : Fin 3) : intervals.AtCorner surface side (corners side) := by
      rcases (by decide +kernel : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
      · exact atZero
      · exact atOne
      · exact atTwo
    match Check.check (fun index => (∀ side, index ≠ corners side) →
        intervals.side index = intervals.side (surface.nextBoundary index)) with
    | .invalid index failed => exact .nonstraight corners original index failed
    | .valid straight => exact .ready ⟨corners, original, straight⟩

end BoundaryIntervals
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
