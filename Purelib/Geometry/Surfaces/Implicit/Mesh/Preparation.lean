module

public import Purelib.Geometry.Surfaces.Implicit.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Partition
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Proposal
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Flatten
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Simplex
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation.Transport
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.SparseQuadratic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-!
# Preparing the original sections of a proposed implicit subdivision

The exact subdivision, ambient index bank, and intersection proposals
are checked against the original polynomial. A successful preparation
retains the oriented section inventory. An unsuccessful attempt keeps
the original input and the precise retained check that stopped it.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Space.Tetrahedron (SectionCoordinates)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box}

set_option genInjectivity false in
/-- The original finite geometric proposal for checking the input box. -/
public structure SectionInput (box : Box) where
  /-- The checked subdivision of the original box. -/
  partition : box.Partition
  /-- The original finite subdivisions of its six boundary faces. -/
  boundary : BoundaryPartition box
  /-- An ambient index proposal for every original vertex occurrence. -/
  ambient : AmbientProposal partition
  /-- The original source of the pairwise intersection proposals. -/
  intersections : Tetrahedra.ProposalSource partition

namespace SectionInput

/-- Use the original partition to construct the ambient bank and propose common faces.

The supplied boundary subdivision is retained. Preparation still checks
the original leaf-pair coverage and can report unresolved intersections.
-/
public def ofPartition (partition : box.Partition) (boundary : BoundaryPartition box) : SectionInput box :=
  ⟨partition, boundary, (AmbientVertices.ofPartition partition).proposal, .automatic⟩

/-- Generate a bounded regular subdivision and its boundary checks from the original box. -/
public def atDepth (box : Box) (depth : Nat) : SectionInput box :=
  let schedule := Box.Partition.roundSchedule depth
  ofPartition (Box.Partition.bisect schedule box) (BoundaryPartition.bisect box schedule)

set_option genInjectivity false in
/-- Section inspection at the original ambient cache, with an optional finite simplex refinement. -/
public structure SectionInspection {partition : box.Partition} {ambient : AmbientVertices partition}
    {equation : Sparse Rational 3} (samples : AmbientVertices.Samples ambient equation) where
  /-- The supplied face enclosure used by the ordinary section checker. -/
  fallback : Option (FaceValueRange.Fallback equation)
  /-- The original tetrahedron inspections built from the ambient cache. -/
  original : SectionVolume equation partition
  /-- The original inspection uses the exact ambient samples. -/
  original_eq : original = samples.inspectSections fallback
  /-- The requested capacity and exact per-tetrahedron simplex attempts, if requested. -/
  simplex : Option ((budget : Nat) × SectionVolume.Simplex original budget)

namespace SectionInspection

variable {partition : box.Partition} {ambient : AmbientVertices partition} {equation : Sparse Rational 3}
  {samples : AmbientVertices.Samples ambient equation}

/-- Inspect the original ambient samples and refine only the face signs requiring it. -/
public def inspect (samples : AmbientVertices.Samples ambient equation)
    (fallback : Option (FaceValueRange.Fallback equation)) (budget : Option Nat) :
    SectionInspection samples :=
  let original := samples.inspectSections fallback
  let simplex := budget.map fun capacity => ⟨capacity, SectionVolume.refineWithSimplex original capacity⟩
  ⟨fallback, original, rfl, simplex⟩

/-- Select the retained tetrahedron inspection bank used for mesh preparation. -/
public def sections (inspection : SectionInspection samples) : SectionVolume equation partition :=
  match inspection.simplex with
  | some simplex => simplex.2.sections
  | none => inspection.original

/-- The selected bank uses exactly the supplied original ambient samples. -/
public theorem readings (inspection : SectionInspection samples)
    (leaf : Fin partition.leaves.length) (index : Fin 6) :
    ((inspection.sections.get leaf).get index).readings = samples.readings leaf index := by
  have original :
      ((inspection.original.get leaf).get index).readings = samples.readings leaf index := by
    rw [inspection.original_eq]
    exact samples.inspectSections_readings inspection.fallback leaf index
  cases chosen : inspection.simplex with
  | none =>
    rw [sections, chosen]
    exact original
  | some refinement =>
    rw [sections, chosen]
    exact (refinement.2.readings leaf index).trans original

/-- Every retained simplex refinement had sufficient coefficient capacity. -/
public def WithinCapacity (inspection : SectionInspection samples) : Prop :=
  match inspection.simplex with
  | none => True
  | some refinement => ∀ leaf index, ((refinement.2.attempts.get leaf).get index).WithinCapacity

/-- The equation-derived contribution allowance pays the actual optional refinement bank. -/
public theorem inspect_withinCapacity (samples : AmbientVertices.Samples ambient equation)
    (fallback : Option (FaceValueRange.Fallback equation)) {budget : Nat}
    (enough : FaceValueRange.Simplex.contributionCount equation ≤ budget) :
    (inspect samples fallback (some budget)).WithinCapacity :=
  (SectionVolume.refineWithSimplex (samples.inspectSections fallback) budget).withinCapacity enough

/-- Optional simplex refinement preserves the original ordinary resolution of an inspected leaf. -/
public theorem resolved_of_original (inspection : SectionInspection samples)
    (leaf : Fin partition.leaves.length) (ready : inspection.original.LeafResolved leaf) :
    inspection.sections.LeafResolved leaf := by
  unfold sections
  cases inspection.simplex with
  | none => exact ready
  | some refinement => exact refinement.2.resolved_of_original leaf ready

end SectionInspection

set_option genInjectivity false in
/-- Retained checked sign ranges on the exact original boundary subdivision. -/
public structure PreparedBoundary (input : SectionInput box) (equation : Sparse Rational 3) where
  /-- The retained sign ranges on the exact original boundary subdivision. -/
  inspection : BoundaryInspection equation input.boundary
  /-- The sign ranges exclude zero across the whole original boundary. -/
  ready : inspection.Ready

set_option genInjectivity false in
/-- Retained resolved section inspection and positive clearance over the ambient vertex samples. -/
public structure PreparedSections {partition : box.Partition} {ambient : AmbientVertices partition}
    {equation : Sparse Rational 3} (samples : AmbientVertices.Samples ambient equation) where
  /-- The ordinary section observations and any requested exact simplex refinements. -/
  inspection : SectionInspection samples
  /-- Every original tetrahedron is excluded or has an admitted oriented crossing. -/
  ready : ∀ leaf, inspection.sections.LeafResolved leaf
  /-- The computed positive clearance of the original resolved section bank. -/
  clearance : inspection.sections.Clearance

set_option genInjectivity false in
/-- Retained checked pairwise tetrahedron intersection outcomes for one section proposal. -/
public structure PreparedPairs (input : SectionInput box) where
  /-- The outcome at every original pair of tetrahedra. -/
  inspection : Tetrahedra.PairInspection input.partition
  /-- The pair results are those of the input's complete original proposal. -/
  inspection_eq : inspection = input.intersections.inspect
  /-- Every original pair has a checked intersection. -/
  ready : inspection.Ready

set_option genInjectivity false in
/-- Retained local linear section inventories and their flattened global face bank. -/
public structure PreparedInventories {partition : box.Partition} {ambient : AmbientVertices partition}
    {equation : Sparse Rational 3} (proper : box.Proper)
    (samples : AmbientVertices.Samples ambient equation) (sections : PreparedSections samples) where
  /-- All oriented triangles of the original linear sections. -/
  bank : samples.InventoryBank
  /-- The local triangles use the same original ambient and resolved section data. -/
  bank_eq : bank =
    samples.sectionInventories proper sections.inspection.sections sections.inspection.readings sections.ready
  /-- The original section triangles in global order, with their complete cyclic edge keys. -/
  flat : SectionInventory.Flattened bank

set_option genInjectivity false in
/-- Retained checked geometry and oriented sections of the original input. -/
public structure Prepared (input : SectionInput box) (equation : Sparse Rational 3) where
  /-- The three original box axes have positive width. -/
  proper : box.Proper
  /-- The original ambient vertices and their exact local index readbacks. -/
  ambient : AmbientVertices input.partition
  /-- The successful verification retains the original submitted ambient data. -/
  ambient_eq : ambient.proposal = input.ambient
  /-- One checked sample of the equation at every retained ambient vertex. -/
  samples : AmbientVertices.Samples ambient equation
  /-- The checked boundary sign ranges and their zero-exclusion witness. -/
  boundaryCheck : PreparedBoundary input equation
  /-- The checked section inspection, resolution witness, and positive clearance. -/
  sectionCheck : PreparedSections samples
  /-- The checked pairwise tetrahedron intersection inspection and readiness witness. -/
  pairCheck : PreparedPairs input
  /-- The local section inventories and their flattened global face bank. -/
  inventoryCheck : PreparedInventories proper samples sectionCheck

/-- The retained sign ranges on the exact original boundary subdivision. -/
public abbrev Prepared.boundary {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : BoundaryInspection equation input.boundary :=
  prepared.boundaryCheck.inspection

/-- The sign ranges exclude zero across the whole original boundary. -/
public theorem Prepared.boundaryReady {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : prepared.boundary.Ready :=
  prepared.boundaryCheck.ready

/-- The ordinary section observations and any requested exact simplex refinements. -/
public abbrev Prepared.inspection {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : SectionInspection prepared.samples :=
  prepared.sectionCheck.inspection

/-- The selected original tetrahedra of a successful section inspection. -/
public abbrev Prepared.sections {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : SectionVolume equation input.partition :=
  prepared.inspection.sections

/-- Every original tetrahedron is excluded or has an admitted oriented crossing. -/
public theorem Prepared.sectionsReady {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : ∀ leaf, prepared.inspection.sections.LeafResolved leaf :=
  prepared.sectionCheck.ready

/-- The computed positive clearance of the original resolved section bank. -/
public abbrev Prepared.clearance {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : prepared.inspection.sections.Clearance :=
  prepared.sectionCheck.clearance

/-- The outcome at every original pair of tetrahedra. -/
public abbrev Prepared.pairs {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : Tetrahedra.PairInspection input.partition :=
  prepared.pairCheck.inspection

/-- The pair results are those of the input's complete original proposal. -/
public theorem Prepared.pairs_eq {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : prepared.pairs = input.intersections.inspect :=
  prepared.pairCheck.inspection_eq

/-- Every original pair has a checked intersection. -/
public theorem Prepared.pairsReady {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : prepared.pairs.Ready :=
  prepared.pairCheck.ready

/-- All oriented triangles of the original linear sections. -/
public abbrev Prepared.inventories {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : prepared.samples.InventoryBank :=
  prepared.inventoryCheck.bank

/-- The local triangles use the same original ambient and resolved section data. -/
public theorem Prepared.inventories_eq {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) :
    prepared.inventories = prepared.samples.sectionInventories prepared.proper
      prepared.inspection.sections prepared.inspection.readings prepared.sectionsReady :=
  prepared.inventoryCheck.bank_eq

/-- The original section triangles in global order, with their complete cyclic edge keys. -/
public abbrev Prepared.flat {input : SectionInput box} {equation : Sparse Rational 3}
    (prepared : Prepared input equation) : SectionInventory.Flattened prepared.inventories :=
  prepared.inventoryCheck.flat

set_option genInjectivity false in
/-- A bounded section preparation keeps the exact condition that determined its outcome. -/
public inductive Outcome (input : SectionInput box) (equation : Sparse Rational 3) where
  /-- An original box coordinate has zero width. -/
  | degenerate (axis : Fin 3) (width : ¬ (box.axis axis).lower < (box.axis axis).upper)
  /-- Two different submitted ambient indices read the same position. -/
  | duplicate (first last : Fin input.ambient.count) (violated : ¬ input.ambient.Unique first last)
  /-- An original corner does not match its submitted ambient index. -/
  | unmatched (cell : Tetrahedra.Index input.partition) (vertex : Fin 4)
      (violated : ¬ input.ambient.Matches cell vertex)
  /-- One actual original boundary leaf has an unresolved sign. -/
  | boundary (inspection : BoundaryInspection equation input.boundary) (axis : Fin 3) (upper : Bool)
      (leaf : Fin (input.boundary.getFace axis upper).leaves.length)
      (unresolved : ¬ ((inspection.getFace axis upper).get leaf).Excluded)
  /-- One original leaf retains an unresolved tetrahedral inspection. -/
  | unresolvedSection (inspection : SectionVolume equation input.partition) (leaf : Fin input.partition.leaves.length)
      (unresolved : ¬ inspection.LeafResolved leaf)
  /-- One original leaf remains unresolved after the requested simplex inspection. -/
  | unresolvedSimplex {ambient : AmbientVertices input.partition} {samples : AmbientVertices.Samples ambient equation}
      (inspection : SectionInspection samples) (attempted : inspection.simplex.isSome = true)
      (leaf : Fin input.partition.leaves.length) (unresolved : ¬ inspection.sections.LeafResolved leaf)
  /-- A checked original pair has a rejected plane or unresolved vertex condition. -/
  | pair (inspection : Tetrahedra.Inspection input.partition)
      (pair : Fin ((input.partition.leaves.length * 6) * (input.partition.leaves.length * 6)))
      (unresolved : ¬ (inspection.get pair).outcome.Accepted)
  /-- A checked pair remains unresolved after section inspection with a requested simplex refinement. -/
  | pairWithSimplex {ambient : AmbientVertices input.partition} {samples : AmbientVertices.Samples ambient equation}
      (sections : SectionInspection samples) (attempted : sections.simplex.isSome = true)
      (ready : ∀ leaf, sections.sections.LeafResolved leaf)
      (inspection : Tetrahedra.Inspection input.partition)
      (pair : Fin ((input.partition.leaves.length * 6) * (input.partition.leaves.length * 6)))
      (unresolved : ¬ (inspection.get pair).outcome.Accepted)
  /-- An automatic leaf pair retains an unresolved outcome at the original local index. -/
  | automaticPair (inspection : Tetrahedra.AutomaticInspection input.partition)
      (first last : Fin input.partition.leaves.length) (pair : Fin (6 * 6))
      (unresolved : ¬ ((inspection.get first).get last).Accepted pair)
  /-- An automatic pair remains unresolved after the requested simplex inspection. -/
  | automaticPairWithSimplex {ambient : AmbientVertices input.partition}
      {samples : AmbientVertices.Samples ambient equation}
      (sections : SectionInspection samples) (attempted : sections.simplex.isSome = true)
      (ready : ∀ leaf, sections.sections.LeafResolved leaf)
      (inspection : Tetrahedra.AutomaticInspection input.partition)
      (first last : Fin input.partition.leaves.length) (pair : Fin (6 * 6))
      (unresolved : ¬ ((inspection.get first).get last).Accepted pair)
  /-- The checked original local sections and all pair witnesses are retained. -/
  | prepared (result : Prepared input equation)

/-- The preparation reached the intersection checks after clearing its local section checks. -/
public def Outcome.ReachedIntersections {input : SectionInput box} {equation : Sparse Rational 3} :
    Outcome input equation → Prop
  | .pair .. | .pairWithSimplex .. | .automaticPair .. | .automaticPairWithSimplex .. | .prepared .. => True
  | _ => False

/-- Continue section preparation from the checked boundary and original cached vertex samples. -/
private def prepareSamples (input : SectionInput box) (equation : Sparse Rational 3)
    (proper : box.Proper) (ambient : AmbientVertices input.partition)
    (ambient_eq : ambient.proposal = input.ambient) (samples : ambient.Samples equation)
    (boundary : BoundaryInspection equation input.boundary) (boundaryReady : boundary.Ready)
    (fallback : Option (FaceValueRange.Fallback equation)) (simplexBudget : Option Nat) :
    Outcome input equation :=
  let inspection := SectionInspection.inspect samples fallback simplexBudget
  let sections := inspection.sections
  match sections.verify with
  | .invalid leafIndex unresolved =>
    if attempted : inspection.simplex.isSome = true then
      .unresolvedSimplex inspection attempted leafIndex unresolved
    else .unresolvedSection sections leafIndex unresolved
  | .valid sectionsReady =>
    let pairs := input.intersections.inspect
    match pairs.verify with
    | .submitted entries _ pair unresolved =>
      if attempted : inspection.simplex.isSome = true then
        .pairWithSimplex inspection attempted sectionsReady entries pair unresolved
      else .pair entries pair unresolved
    | .automatic bank _ first last pair unresolved =>
      if attempted : inspection.simplex.isSome = true then
        .automaticPairWithSimplex inspection attempted sectionsReady bank first last pair unresolved
      else .automaticPair bank first last pair unresolved
    | .certified pairsReady =>
      let sectionCheck : PreparedSections samples := ⟨inspection, sectionsReady, sections.clearance sectionsReady⟩
      let inventories := samples.sectionInventories proper sections inspection.readings sectionsReady
      .prepared ⟨proper, ambient, ambient_eq, samples, ⟨boundary, boundaryReady⟩, sectionCheck,
        ⟨pairs, rfl, pairsReady⟩, ⟨inventories, rfl, SectionInventory.flatten inventories⟩⟩

/-- Once the ordinary original sections resolve, the real preparation reaches its independent pair checks. -/
private theorem prepareSamples_reachesIntersections (input : SectionInput box)
    (equation : Sparse Rational 3) (proper : box.Proper) (ambient : AmbientVertices input.partition)
    (ambient_eq : ambient.proposal = input.ambient) (samples : ambient.Samples equation)
    (boundary : BoundaryInspection equation input.boundary) (boundaryReady : boundary.Ready)
    (fallback : Option (FaceValueRange.Fallback equation)) (simplexBudget : Option Nat)
    (ready : ∀ leaf, (samples.inspectSections fallback).LeafResolved leaf) :
    (input.prepareSamples equation proper ambient ambient_eq samples boundary boundaryReady
      fallback simplexBudget).ReachedIntersections := by
  let inspected := SectionInspection.inspect samples fallback simplexBudget
  have selected (leaf : Fin input.partition.leaves.length) : inspected.sections.LeafResolved leaf := by
    apply inspected.resolved_of_original
    rw [inspected.original_eq]
    exact ready leaf
  unfold prepareSamples
  dsimp only
  split
  · rename_i leaf unresolved _
    exact (unresolved (selected leaf)).elim
  · split
    · split <;> exact True.intro
    · split <;> exact True.intro
    · exact True.intro

/-- Check the finite proposal with the supplied optional face enclosure and simplex capacity. -/
public def prepareWith (input : SectionInput box) (equation : Sparse Rational 3)
    (fallback : Option (FaceValueRange.Fallback equation)) (simplexBudget : Option Nat := none) :
    Outcome input equation :=
  match Check.check (fun axis => (box.axis axis).lower < (box.axis axis).upper) with
  | .invalid axis width => .degenerate axis width
  | .valid proper =>
    match input.ambient.verify with
    | .duplicate first last violated => .duplicate first last violated
    | .unmatched cell vertex violated => .unmatched cell vertex violated
    | .certified ambient original =>
      let boundary := BoundaryInspection.inspect equation input.boundary
      match boundary.verify with
      | .inconclusive axis upper leafIndex unresolved => .boundary boundary axis upper leafIndex unresolved
      | .certified boundaryReady =>
        input.prepareSamples equation proper ambient original (ambient.sample equation)
          boundary boundaryReady fallback simplexBudget

/-- Check a proposed subdivision and construct its oriented linear sections.

For equations of degree at most two the original sparse coefficients
supply a fallback to both ordinary face range checks.
-/
public def prepare (input : SectionInput box) (equation : Sparse Rational 3) : Outcome input equation :=
  input.prepareWith equation (FaceValueRange.automatic equation)

/-- Check the original subdivision with a bounded simplex coefficient fallback on its tetrahedra. -/
public def prepareWithSimplex (input : SectionInput box) (equation : Sparse Rational 3) (budget : Nat) :
    Outcome input equation :=
  input.prepareWith equation (FaceValueRange.automatic equation) (some budget)

/-- Use the actual transported partition and its checked ambient proposal with automatic intersections. -/
@[expose] public def ofPerturbed {source : box.Partition} {equation : Sparse Rational 3}
    {tolerance : Rational}
    (grid : GridPerturbation.Perturbed source equation tolerance) (boundary : BoundaryPartition box) :
    SectionInput box :=
  ⟨grid.moved.partition, boundary, grid.ambient.proposal, .automatic⟩

/-- The shortest coordinate width of the original enclosing box. -/
public def shortestWidth (box : Box) : Rational :=
  min (box.axis 0).width (min (box.axis 1).width (box.axis 2).width)

/-- One quarter of the shortest original leaf width after the requested midpoint rounds. -/
public def perturbationTolerance (box : Box) (depth : Nat) : Rational :=
  (1 / 2 : Rational) ^ (depth + 2) * shortestWidth box

/-- The shortest original leaf width is positive in a proper box. -/
private theorem perturbationTolerance_pos (proper : box.Proper) (depth : Nat) :
    0 < perturbationTolerance box depth :=
  Fraction.Order.Arithmetic.mul_pos_direct
    (Fraction.Order.Arithmetic.pow_pos_direct (by decide +kernel) (depth + 2))
    (Fraction.Order.Basic.lt_min (Interval.Bounds.width_pos (proper 0))
      (Fraction.Order.Basic.lt_min (Interval.Bounds.width_pos (proper 1)) (Interval.Bounds.width_pos (proper 2))))

open Fraction.Order in
/-- The production tolerance is no greater than the shortest unshifted leaf width. -/
public theorem perturbationTolerance_le_shortest (box : Box) (depth : Nat) :
    perturbationTolerance box depth ≤ (1 / 2 : Rational) ^ depth * shortestWidth box := by
  have shortestNonnegative : 0 ≤ shortestWidth box :=
    Basic.le_min (box.axis 0).width_nonneg (Basic.le_min (box.axis 1).width_nonneg (box.axis 2).width_nonneg)
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Dyadic.Power.halfPow_antitone (Nat.le_add_right depth 2)) shortestNonnegative

open Fraction.Order in
/-- The actual production perturbation tolerance fits every source leaf coordinate. -/
public theorem perturbationTolerance_le_width (box : Box) (depth : Nat) (axis : Fin 3) :
    perturbationTolerance box depth ≤ (1 / 2 : Rational) ^ depth * (box.axis axis).width := by
  have shortest_le : shortestWidth box ≤ (box.axis axis).width := by
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
    · exact Basic.min_le_left _ _
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  exact (perturbationTolerance_le_shortest box depth).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct shortest_le (Arithmetic.pow_nonneg_direct (by decide +kernel) _))

set_option genInjectivity false in
/-- The original boundary and transported section attempt at one regular subdivision depth. -/
public inductive GeometryOutcome (box : Box) (equation : Sparse Rational 3) (depth : Nat) where
  /-- An original box coordinate is degenerate. -/
  | degenerate (axis : Fin 3) (width : ¬ (box.axis axis).lower < (box.axis axis).upper)
  /-- An original generated boundary leaf retains an unresolved sign. -/
  | boundary
      (inspection : BoundaryInspection equation (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)))
      (axis : Fin 3) (upper : Bool)
      (leaf : Fin ((BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)).getFace axis upper).leaves.length)
      (unresolved : ¬ ((inspection.getFace axis upper).get leaf).Excluded)
  /-- The checked boundary, actual moved grid and ordinary section outcome are retained together. -/
  | sections
      (inspection : BoundaryInspection equation (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)))
      (ready : inspection.Ready)
      (grid : GridPerturbation.Perturbed (Box.Partition.bisect (Box.Partition.roundSchedule depth) box)
        equation (perturbationTolerance box depth))
      (outcome : Outcome (ofPerturbed grid (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth))) equation)

variable {equation : Sparse Rational 3} {depth : Nat} in
/-- Read the checked section input and preparation directly from the actual generated outcome. -/
public def GeometryOutcome.prepared? (attempt : GeometryOutcome box equation depth) :
    Option ((chosen : SectionInput box) × Prepared chosen equation) :=
  match attempt with
  | .sections _ _ grid (.prepared prepared) =>
    some ⟨ofPerturbed grid (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)), prepared⟩
  | _ => none

/-- Generate and check a finite section proposal from the enclosing box and original equation.

The depth selects the regular subdivisions of the box and its outer
faces. After the boundary check, a shared rational perturbation keeps
the outer box fixed and avoids exact zeros at the actual moved vertices.
The parameter is bounded by one quarter of the shortest original leaf width.
The checker reuses that boundary and the moved vertex samples. Its
section or intersection checks can still retain unresolved conditions.
-/
public def prepareGeometry (box : Box) (equation : Sparse Rational 3) (depth : Nat)
    (simplexBudget : Option Nat := none) : GeometryOutcome box equation depth :=
  match Check.check (fun axis => (box.axis axis).lower < (box.axis axis).upper) with
  | .invalid axis width => .degenerate axis width
  | .valid proper =>
    let schedule := Box.Partition.roundSchedule depth
    let faces := BoundaryPartition.bisect box schedule
    let boundary := BoundaryInspection.inspect equation faces
    match boundary.verify with
    | .inconclusive axis upper leafIndex unresolved => .boundary boundary axis upper leafIndex unresolved
    | .certified ready =>
      let original := Box.Partition.bisect schedule box
      let grid := GridPerturbation.perturbPartition boundary ready original
        (perturbationTolerance box depth) (perturbationTolerance_pos proper depth)
      let input := ofPerturbed grid faces
      let outcome := input.prepareSamples equation proper grid.ambient rfl grid.samples boundary ready
        (FaceValueRange.automatic equation) simplexBudget
      .sections boundary ready grid outcome

/-- The leaf block at an automatic intersection refusal has only coincident or abutting axes. -/
public def Outcome.IntersectionRefusalsTouch {input : SectionInput box} {equation : Sparse Rational 3} :
    Outcome input equation → Prop
  | .automaticPair _ first last _ _ =>
    Tetrahedra.ContactAxes (input.partition.leaves.get first) (input.partition.leaves.get last)
  | .automaticPairWithSimplex _ _ _ _ first last _ _ =>
    Tetrahedra.ContactAxes (input.partition.leaves.get first) (input.partition.leaves.get last)
  | _ => True

/-- The original section outcome has no automatic pair refusal. -/
@[expose] public def Outcome.AutomaticPairsChecked {input : SectionInput box} {equation : Sparse Rational 3} :
    Outcome input equation → Prop
  | .automaticPair .. | .automaticPairWithSimplex .. => False
  | _ => True

/-- The retained outcome certifies a complete section preparation. -/
private def Outcome.IsPrepared {input : SectionInput box} {equation : Sparse Rational 3} :
    Outcome input equation → Prop
  | .prepared _ => True
  | _ => False

/-- Read the actual prepared certificate from a known successful outcome. -/
private theorem Outcome.exists_prepared {input : SectionInput box} {equation : Sparse Rational 3}
    (outcome : Outcome input equation) (success : outcome.IsPrepared) : ∃ saved, outcome = .prepared saved := by
  cases outcome
  case prepared saved => exact ⟨saved, rfl⟩
  all_goals exact success.elim

/-- A proper aligned grid rules out both automatic and submitted-pair refusals in the automatic route. -/
private theorem prepareSamples_certifiesAutomaticPairs (input : SectionInput box) (equation : Sparse Rational 3)
    (proper : box.Proper) (ambient : AmbientVertices input.partition)
    (ambient_eq : ambient.proposal = input.ambient) (samples : ambient.Samples equation)
    (boundary : BoundaryInspection equation input.boundary) (ready : boundary.Ready)
    (fallback : Option (FaceValueRange.Fallback equation)) (simplexBudget : Option Nat)
    (automatic : input.intersections = .automatic)
    (aligned : ∀ first last : Fin input.partition.leaves.length, ∀ axis,
      Box.Partition.AxisCompatible ((input.partition.leaves.get first).axis axis)
        ((input.partition.leaves.get last).axis axis)) :
    let outcome := input.prepareSamples equation proper ambient ambient_eq samples boundary ready fallback simplexBudget
    outcome.AutomaticPairsChecked ∧ (outcome.ReachedIntersections → outcome.IsPrepared) := by
  have route : input.intersections.inspect = .automatic (Tetrahedra.inspectAutomatic input.partition) :=
    (congrArg Tetrahedra.ProposalSource.inspect automatic).trans
      (Tetrahedra.ProposalSource.inspect_automatic input.partition)
  unfold prepareSamples
  dsimp only
  split
  · split <;> exact ⟨True.intro, fun impossible => impossible.elim⟩
  · split
    · rename_i _ entries actual _ _ _
      have impossible : Tetrahedra.PairInspection.automatic (Tetrahedra.inspectAutomatic input.partition) =
          .submitted entries := route.symm.trans actual
      let isAutomatic : Tetrahedra.PairInspection input.partition → Bool
        | .automatic _ => true
        | .submitted _ => false
      exact (Bool.false_ne_true (congrArg isAutomatic impossible).symm).elim
    · rename_i _ bank actual first last pair refused _
      let read : Tetrahedra.PairInspection input.partition → Tetrahedra.AutomaticInspection input.partition
        | .automatic retained => retained
        | .submitted _ => Tetrahedra.inspectAutomatic input.partition
      have same : Tetrahedra.inspectAutomatic input.partition = bank := congrArg read (route.symm.trans actual)
      have accepted := Tetrahedra.inspectAutomatic_ready input.partition proper aligned first last pair
      exact (refused (same ▸ accepted)).elim
    · exact ⟨True.intro, fun _ => True.intro⟩

/-- Cover the two exact outcomes of automatic pair checks in the generated moved grid. -/
private theorem prepareGeometry_certifiesAutomaticPairs (box : Box) (equation : Sparse Rational 3)
    (depth : Nat) (simplexBudget : Option Nat) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ _ outcome =>
      outcome.AutomaticPairsChecked ∧ (outcome.ReachedIntersections → outcome.IsPrepared)
    | _ => True := by
  unfold prepareGeometry
  cases Check.check (fun axis : Fin 3 => (box.axis axis).lower < (box.axis axis).upper) with
  | invalid _ _ => exact True.intro
  | valid proper =>
    dsimp only
    cases (BoundaryInspection.inspect equation
      (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth))).verify with
    | inconclusive _ _ _ _ => exact True.intro
    | certified ready =>
      let faces := BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)
      let boundary := BoundaryInspection.inspect equation faces
      let source := Box.Partition.bisect (Box.Partition.roundSchedule depth) box
      let grid := GridPerturbation.perturbPartition boundary ready source
        (perturbationTolerance box depth) (perturbationTolerance_pos proper depth)
      exact prepareSamples_certifiesAutomaticPairs (ofPerturbed grid faces) equation proper grid.ambient rfl
        grid.samples
        boundary ready (FaceValueRange.automatic equation) simplexBudget rfl
        (fun first last axis => grid.bisect_axisCompatible proper first last axis)

/-- Every automatic pair in a generated moved grid passes its original intersection checks.

If the production run reaches the section stage at the requested depth,
the whole original common-face bank has certified intersections. This
holds for every simplex budget and any retained section outcome.
-/
public theorem prepareGeometry_automaticPairs (box : Box) (equation : Sparse Rational 3)
    (depth : Nat) (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ _ outcome => outcome.AutomaticPairsChecked
    | _ => True := by
  have checked := prepareGeometry_certifiesAutomaticPairs box equation depth simplexBudget
  generalize prepareGeometry box equation depth simplexBudget = attempted at checked ⊢
  cases attempted with
  | degenerate => exact True.intro
  | boundary => exact True.intro
  | sections _ _ _ _ => exact checked.1

/-- When the generated section reaches pair checks, the actual production outcome is prepared.

The original aligned moved grid supplies every automatic intersection.
A submitted-pair failure cannot occur because this route chose only the
automatic bank. No intersection witness needs to be supplied separately.
-/
public theorem prepareGeometry_prepared_of_reachedIntersections (box : Box) (equation : Sparse Rational 3)
    (depth : Nat) (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ _ outcome => outcome.ReachedIntersections → ∃ saved, outcome = .prepared saved
    | _ => True := by
  have checked := prepareGeometry_certifiesAutomaticPairs box equation depth simplexBudget
  generalize prepareGeometry box equation depth simplexBudget = attempted at checked ⊢
  cases attempted with
  | degenerate => exact True.intro
  | boundary => exact True.intro
  | sections _ _ _ outcome => exact fun reached => outcome.exists_prepared (checked.2 reached)

/-- At any requested depth a generated automatic pair refusal has the original contact readback. -/
public theorem prepareGeometry_intersectionRefusals_touch (box : Box) (equation : Sparse Rational 3)
    (depth : Nat) (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ _ outcome => outcome.IntersectionRefusalsTouch
    | _ => True := by
  have checked := prepareGeometry_automaticPairs box equation depth simplexBudget
  generalize prepareGeometry box equation depth simplexBudget = attempted at checked ⊢
  cases attempted with
  | degenerate => exact True.intro
  | boundary => exact True.intro
  | sections _ _ _ outcome =>
    cases outcome <;> first | exact True.intro | exact False.elim checked

/-- A suitable original box and resolved boundary reach the actual transported-grid outcome. -/
public theorem prepareGeometry_reachesSections (box : Box) (equation : Sparse Rational 3) (depth : Nat)
    (proper : box.Proper)
    (ready : (BoundaryInspection.inspect equation
      (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth))).Ready)
    (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections .. => True
    | _ => False := by
  unfold prepareGeometry
  cases Check.check (fun axis : Fin 3 => (box.axis axis).lower < (box.axis axis).upper) with
  | invalid axis width => exact (width (proper axis)).elim
  | valid _ =>
    dsimp only
    cases (BoundaryInspection.inspect equation
      (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth))).verify with
    | inconclusive axis upper leaf unresolved => exact unresolved (ready axis upper leaf)
    | certified _ => exact True.intro

/-- If the ordinary tests on the actual moved grid resolve, generation reaches the pair checks.

The supplied simplex budget does not affect this implication. The
conclusion keeps the independent pair outcome from the original attempt.
-/
public theorem prepareGeometry_reachesIntersections_of_sectionsResolved (box : Box)
    (equation : Sparse Rational 3) (depth : Nat) (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ grid outcome =>
      (∀ leaf, (grid.samples.inspectSections (FaceValueRange.automatic equation)).LeafResolved leaf) →
        outcome.ReachedIntersections
    | _ => True := by
  unfold prepareGeometry
  cases Check.check (fun axis : Fin 3 => (box.axis axis).lower < (box.axis axis).upper) with
  | invalid _ _ => exact True.intro
  | valid _ =>
    dsimp only
    cases (BoundaryInspection.inspect equation
      (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth))).verify with
    | inconclusive _ _ _ _ => exact True.intro
    | certified _ =>
      intro ready
      exact prepareSamples_reachesIntersections _ _ _ _ _ _ _ _ _ _ ready

namespace Prepared

variable {input : SectionInput box} {equation : Sparse Rational 3}

/-- Read the original tetrahedron common face from the same checked preparation. -/
public def checkedFaces (prepared : Prepared input equation) : Tetrahedra.CheckedFaces input.partition :=
  prepared.pairs.checkedFaces prepared.pairsReady

/-- Assemble the prepared cyclic faces into an indexed mesh and check its closed incidence and links. -/
public def triangulate (prepared : Prepared input equation) :
    MeshProposal.Preparation (MeshProposal.ofSource prepared.flat.source) :=
  MeshProposal.prepareSource prepared.flat.source

set_option genInjectivity false in
/-- The original fiber and exact global face occurrence of its linear section point. -/
public structure LocatedFace (prepared : Prepared input equation) (point : Fin 3 → Rational) where
  /-- The original input point and its admitted local crossing in the same section bank. -/
  original : SectionVolume.FiberLocation prepared.sections point
  /-- The emitted local triangle containing the projected linear zero. -/
  triangle : Fin (prepared.inventories.get (Fin.mkDivMod original.leaf original.tetrahedron.index)).faceCount
  /-- The coordinates of the projected zero in that same emitted triangle. -/
  coordinates : SectionCoordinates original.linearPoint.val
    ((prepared.inventories.get (Fin.mkDivMod original.leaf original.tetrahedron.index)).originalCorner triangle)
  /-- The corresponding original global face occurrence. -/
  index : Fin prepared.flat.faceCount
  /-- Its complete cyclic key triple is the same as the original emitted local face. -/
  keys_eq : prepared.flat.source index =
    (prepared.inventories.get (Fin.mkDivMod original.leaf original.tetrahedron.index)).keys triangle

/-- Locate an admitted fiber's linear point in the exact global face source. -/
public def locateFiberFace (prepared : Prepared input equation) {point : Fin 3 → Rational}
    (original : SectionVolume.FiberLocation prepared.sections point) : prepared.LocatedFace point :=
  let found := prepared.samples.locateImage prepared.inventories original
  let position := prepared.flat.position (Fin.mkDivMod original.leaf original.tetrahedron.index) found.1
  ⟨original, found.1, found.2, position.val, position.property.1⟩

/-- A face location preserves the exact original fiber supplied to the locator. -/
public theorem locateFiberFace_original (prepared : Prepared input equation) {point : Fin 3 → Rational}
    (original : SectionVolume.FiberLocation prepared.sections point) :
    (prepared.locateFiberFace original).original = original := (rfl)

/-- Locate any original rational zero in the exact face source used for subsequent mesh checking. -/
public def locateFace (prepared : Prepared input equation) (point : Fin 3 → Rational)
    (inside : box.Contains point) (zero : equation.eval point = 0) : prepared.LocatedFace point :=
  prepared.locateFiberFace
    (prepared.sections.locateZero prepared.sectionsReady prepared.proper point inside zero).toFiberLocation

/-- Locate a rational near-zero observation using the preparation's computed clearance. -/
public def locateNearFace (prepared : Prepared input equation) (point : Fin 3 → Rational)
    (inside : box.Contains point) (small : Fraction.abs (equation.eval point) < prepared.clearance.margin) :
    prepared.LocatedFace point :=
  prepared.locateFiberFace
    (prepared.sections.locateNear prepared.sectionsReady prepared.proper prepared.clearance point inside small)

set_option genInjectivity false in
/-- The checked face projection of a finite observation, or its exact unmet condition. -/
public inductive FaceObservation (prepared : Prepared input equation) (point : Fin 3 → Rational) where
  /-- An actual coordinate of the observation falls outside the original box. -/
  | outside (axis : Fin 3) (violation : ¬ (box.axis axis).Contains (point axis))
  /-- The original residual lies outside the preparation's computed clearance. -/
  | unresolved (value : Rational) (original : value = equation.eval point)
      (large : ¬ Fraction.abs value < prepared.clearance.margin)
  /-- The retained original fiber and global face belong to this observation. -/
  | located (value : Rational) (original : value = equation.eval point) (inside : box.Contains point)
      (small : Fraction.abs (equation.eval point) < prepared.clearance.margin)
      (location : prepared.LocatedFace point) (computed : location = prepared.locateNearFace point inside small)

/-- Check point containment and evaluate the original residual once before projecting its original fiber. -/
public def observeFace (prepared : Prepared input equation) (point : Fin 3 → Rational) :
    prepared.FaceObservation point :=
  match Check.check (fun axis => (box.axis axis).Contains (point axis)) with
  | .invalid axis violated => .outside axis violated
  | .valid inside =>
    let value := equation.eval point
    if small : Fraction.abs value < prepared.clearance.margin then
      .located value rfl inside small (prepared.locateNearFace point inside small) rfl
    else
      .unresolved value rfl small

end Prepared

end SectionInput

end Purelib.Geometry.Surfaces.Implicit
