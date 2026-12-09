module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Seam.Bounds
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.List.Membership
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Topology.Surface.Triangulation.Incidence.Sum
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Tactic.Ring

/-!
# Signed Bernstein boundary readings on a closed original section mesh

Every original directed side uses its own left-tag quadrature and the
common full-turn normalization. The actual mesh incidence visits each
paired side once. Reversing the second clock contributes an exact
dyadic endpoint correction to its original local normal allowance.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Geometry.Surfaces.Bernstein
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner Slot)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth : Nat} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- One original Bernstein chart and its induced metric connection expressions. -/
public structure BoundaryChart (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (depth : Nat) where
  /-- The original six retained crossing observations and their polynomial controls. -/
  chart : BernsteinFace prepared face depth
  /-- The original derivative bank of that same induced metric. -/
  partials : Field.Expressions chart.controls.metric
  /-- The original Levi–Civita coefficients of that same derivative bank. -/
  connection : Connection.Expressions chart.controls.metric partials

/-- Cache the original metric derivative and connection expressions for one retained Bernstein chart. -/
public def BoundaryChart.ofLift (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (depth : Nat) : BoundaryChart prepared face depth :=
  let chart := BernsteinFace.ofLift prepared face depth
  let derivatives := Field.Expressions.ofMetric chart.controls.metric
  ⟨chart, derivatives, Connection.Expressions.ofPartials derivatives⟩

/-- The original connection charts in their retained face order. -/
public abbrev BoundaryBank (prepared : Prepared input equation) (depth : Nat) :=
  DependentVector (fun face : Fin prepared.flat.faceCount => BoundaryChart prepared face depth)

set_option genInjectivity false in
/-- One original period grid with its shared Euclidean quarter reading. -/
public structure BoundaryPeriod where
  /-- The actual retained determinant period grid. -/
  grid : Quadrature
  /-- The cached Euclidean quarter on that same grid. -/
  quarter : Rational
  /-- The cache is the actual unit reading on the original grid. -/
  quarter_eq : quarter = grid.read 1

namespace BoundaryPeriod

/-- Evaluate the common calibration once before reading the original sides. -/
public def ofGrid (grid : Quadrature) : BoundaryPeriod :=
  ⟨grid, grid.read 1, rfl⟩

/-- The same atlas full-turn denominator from the stored original quarter. -/
public def denominator (period : BoundaryPeriod) : Rational :=
  4 * period.quarter ^ 2

/-- The calibrated denominator is exactly the original period grid's full-turn denominator. -/
public theorem denominator_eq (period : BoundaryPeriod) :
    period.denominator = period.grid.fullTurnDenominator := by
  unfold denominator Quadrature.fullTurnDenominator
  rw [period.quarter_eq]

end BoundaryPeriod

namespace BoundaryBank

/-- Prepare every original face's quadratic chart and connection once in the original order. -/
public def ofLift (prepared : Prepared input equation) (depth : Nat) : BoundaryBank prepared depth :=
  DependentVector.ofFn fun face => BoundaryChart.ofLift prepared face depth

/-- Prepare the same original chart bank with the existing finite face scheduler. -/
public def ofLiftParallel (prepared : Prepared input equation) (depth : Nat) : BoundaryBank prepared depth :=
  DependentVector.ofFnParallel fun face => BoundaryChart.ofLift prepared face depth

/-- The parallel scheduler materializes the same retained polynomial and connection bank. -/
public theorem ofLiftParallel_eq (prepared : Prepared input equation) (depth : Nat) :
    ofLiftParallel prepared depth = ofLift prepared depth :=
  DependentVector.ofFnParallel_eq _

/-- The actual full-turn calibrated geodesic coefficient of the original face side. -/
public def coefficient {mesh : SectionMesh proposal} (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (corner : Corner mesh.owner) (time : Rational) : Rational :=
  let entry := bank.get corner.face
  Triangle.parameters.edgeGeodesicCoefficient entry.connection period.grid corner.position time / period.denominator

/-- Read the original side over the retained lower clock tags, in full-turn units. -/
public def side {mesh : SectionMesh proposal} (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (corner : Corner mesh.owner) : Rational :=
  Cell.taggedReading clock.cells (bank.coefficient (mesh := mesh) period corner)

/-- Each side is the existing affine geodesic reader divided by the same full-turn denominator. -/
public theorem side_original {mesh : SectionMesh proposal} (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (corner : Corner mesh.owner) :
    bank.side (mesh := mesh) period clock corner =
      Cell.taggedReading clock.cells
        (Triangle.parameters.edgeGeodesicCoefficient (bank.get corner.face).connection period.grid corner.position) /
        period.grid.fullTurnDenominator := by
  rw [← period.denominator_eq]
  exact Cell.taggedReading_div _ _ _

/-- Read the actual three original side observations of every mesh face. -/
public def boundarySum (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) : Rational :=
  sumFinBalanced fun face => bank.side (mesh := mesh) period clock ⟨face, 0⟩ +
    bank.side (mesh := mesh) period clock ⟨face, 1⟩ + bank.side (mesh := mesh) period clock ⟨face, 2⟩

/-- Read one original corner's metric domain and principal minors at the given actual clock. -/
public abbrev AdmittedAt {mesh : SectionMesh proposal} (bank : BoundaryBank prepared depth)
    (corner : Corner mesh.owner) (time : Rational) :=
  (bank.get corner.face).chart.controls.metric.Admitted (Triangle.parameters.edge corner.position time)

/-- Check both native sides and the opposite tag used in their seam comparison. -/
public abbrev PairAdmitted (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (clock : Quadrature) (index : Fin mesh.owner.internalEdges.length) :=
  ∀ tag : Fin clock.cells.length,
    let pair := mesh.manifold.incidence.internalCornerPair index
    let time := clock.cells[tag.val]'tag.isLt |>.start
    bank.AdmittedAt (mesh := mesh) pair.1 time ∧
      bank.AdmittedAt (mesh := mesh) pair.2 time ∧ bank.AdmittedAt (mesh := mesh) pair.2 (1 - time)

/-- The original paired-side normal payment in the same full-turn units as the side coefficient. -/
public def pairedTagAllowance (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (index : Fin mesh.owner.internalEdges.length) (factor time : Rational) : Rational :=
  let pair := mesh.manifold.incidence.internalCornerPair index
  let first := (bank.get pair.1.face).chart.controls
  let last := (bank.get pair.2.face).chart.controls
  let velocity := first.velocityOnEdge pair.1.position time
  let turning := velocity.cross (first.accelerationOnEdge pair.1.position)
  let source := first.edgeNormal pair.1.position time
  let target := last.edgeNormal pair.2.position (1 - time)
  let band := edgeNormalBand source target factor
  let allowance := edgePeriodNormalAllowance period.grid band source target factor
  (((allowance 0 * Fraction.abs turning.t + allowance 1 * Fraction.abs turning.r) +
    allowance 2 * Fraction.abs turning.s) / velocity.quadrance / period.quarter) *
      (period.quarter / period.denominator)

/-- The shared quarter used in the local payment transports to the atlas's full-turn units. -/
private theorem fullTurn_add (grid : Quadrature) (first last : Rational) :
    first / grid.fullTurnDenominator + last / grid.fullTurnDenominator =
      ((first + last) / grid.read 1) * (grid.read 1 / grid.fullTurnDenominator) := by
  have positive : (0 : Rational) < grid.read 1 :=
    (by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one
  have inverse := Fraction.Field.mul_inv_cancel (grid.read 1) positive.ne'
  repeat rw [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((first + last) * grid.fullTurnDenominator⁻¹) * 1 := by rw [mul_one]; ring1
    _ = ((first + last) * grid.fullTurnDenominator⁻¹) * (grid.read 1 * (grid.read 1)⁻¹) :=
      congrArg (fun scale => ((first + last) * grid.fullTurnDenominator⁻¹) * scale) inverse.symm
    _ = _ := by ring1

/-- The actual pair of calibrated boundary coefficients pays its original aligned normal allowance. -/
public theorem pairedTag_abs_le (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (index : Fin mesh.owner.internalEdges.length) (factor time : Rational)
    (positive : 0 < factor)
    (firstAdmitted : bank.AdmittedAt (mesh := mesh) (mesh.manifold.incidence.internalCornerPair index).1 time)
    (lastAdmitted : bank.AdmittedAt (mesh := mesh) (mesh.manifold.incidence.internalCornerPair index).2 (1 - time)) :
    let pair := mesh.manifold.incidence.internalCornerPair index
    Fraction.abs (bank.coefficient (mesh := mesh) period pair.1 time +
      bank.coefficient (mesh := mesh) period pair.2 (1 - time)) ≤
        bank.pairedTagAllowance mesh period index factor time := by
  dsimp only [coefficient, pairedTagAllowance]
  let pair := mesh.manifold.incidence.internalCornerPair index
  let first := bank.get pair.1.face
  let last := bank.get pair.2.face
  have matched : mesh.manifold.incidence.mate pair.1 = some pair.2 :=
    mesh.manifold.incidence.mate_internal_corner index false
  have paid := mate_geodesicCoefficient_abs_le_aligned mesh pair.1 pair.2 matched first.chart last.chart
    first.connection last.connection period.grid time firstAdmitted lastAdmitted factor positive
  have denominator : (0 : Rational) < period.grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le period.grid.four_le_fullTurnDenominator
  have scalePositive := Field.div_pos_direct
    ((by decide +kernel : (0 : Rational) < 1).trans_le period.grid.one_le_read_one) denominator
  rw [period.denominator_eq, period.quarter_eq, fullTurn_add, abs_mul_direct, abs_of_nonnegative scalePositive.le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid scalePositive.le

/-- Bound the same retained clock fold by the fold of its actual tag allowances. -/
private theorem clock_abs_le (clock : Quadrature) (read allowance : Rational → Rational)
    (paid : ∀ cell ∈ clock.cells, Fraction.abs (read cell.start) ≤ allowance cell.start) :
    Fraction.abs (Cell.taggedReading clock.cells read) ≤ Cell.taggedReading clock.cells allowance := by
  have bound := Purelib.Data.List.Rat.sum_sub_le
    (fun cell : Cell => cell.signedLength * read cell.start) (fun _ => 0)
    (fun cell => cell.signedLength * allowance cell.start) clock.cells
    (fun cell member => by
      have nonnegative : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (clock.ordered cell member)
      rw [show cell.signedLength * read cell.start - 0 = cell.signedLength * read cell.start by ring1,
        abs_mul_direct, abs_of_nonnegative nonnegative]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (paid cell member) nonnegative)
  change Fraction.abs (Cell.taggedReading clock.cells read - (clock.cells.map (fun _ => (0 : Rational))).sum) ≤
    Cell.taggedReading clock.cells allowance at bound
  rw [Purelib.Data.List.Rat.Linear.sum_zero clock.cells] at bound
  rw [show Cell.taggedReading clock.cells read - 0 = Cell.taggedReading clock.cells read by ring1] at bound
  exact bound

/-- The exact signed endpoint correction for the original reversed lower-tag clock. -/
private theorem reverse_clock_readback (clock : Quadrature) (read : Rational → Rational) :
    Cell.taggedReading clock.cells (fun time => read (1 - time)) -
        Cell.taggedReading clock.cells read =
      (1 / 2 : Rational) ^ clock.depth * (read 1 - read 0) := by
  rw [clock.cells_eq]
  have equality := Cell.taggedReading_reflect_sub_eq QuarterPeriod.span clock.depth read
  change Cell.taggedReading (Cell.dyadic QuarterPeriod.span clock.depth) (fun time => read (0 + 1 - time)) -
      Cell.taggedReading (Cell.dyadic QuarterPeriod.span clock.depth) read =
    ((1 : Rational) - 0) * (1 / 2 : Rational) ^ clock.depth * (read 1 - read 0) at equality
  rw [show (0 : Rational) + 1 = 1 by decide +kernel] at equality
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at equality
  exact equality

/-- The native side sum reads paired tags with one exact signed endpoint correction.

The first original clock is used for the aligned tag pair. Its
opposite uses the same retained second side, whose reversed left tags
become right tags. The difference telescopes along the actual dyadic grid.
-/
public theorem pairedSide_eq (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (index : Fin mesh.owner.internalEdges.length) :
    let pair := mesh.manifold.incidence.internalCornerPair index
    let first := bank.coefficient (mesh := mesh) period pair.1
    let last := bank.coefficient (mesh := mesh) period pair.2
    bank.side (mesh := mesh) period clock pair.1 + bank.side (mesh := mesh) period clock pair.2 =
      Cell.taggedReading clock.cells (fun time => first time + last (1 - time)) -
        (1 / 2 : Rational) ^ clock.depth * (last 1 - last 0) := by
  dsimp only [side]
  let pair := mesh.manifold.incidence.internalCornerPair index
  let first := bank.coefficient (mesh := mesh) period pair.1
  let last := bank.coefficient (mesh := mesh) period pair.2
  let opposite := fun time => last (1 - time)
  let step := (1 / 2 : Rational) ^ clock.depth
  have combined :
      Cell.taggedReading clock.cells (fun t => first t + opposite t) =
        Cell.taggedReading clock.cells first + Cell.taggedReading clock.cells opposite := by
    calc
      _ = Cell.taggedReading clock.cells (fun t => 1 * first t + opposite t) :=
        Cell.taggedReading_congr _ (fun cell _ => by rw [one_mul])
      _ = _ := by rw [Cell.taggedReading_linear, one_mul]
  have correction : Cell.taggedReading clock.cells opposite - Cell.taggedReading clock.cells last =
      step * (last 1 - last 0) := reverse_clock_readback clock last
  change Cell.taggedReading clock.cells first + Cell.taggedReading clock.cells last =
    Cell.taggedReading clock.cells (fun t => first t + opposite t) - step * (last 1 - last 0)
  rw [combined, ← correction]
  ring1

/-- Pay the original normal discrepancy at each actual tag and the exact opposite-clock endpoint correction. -/
public def seamAllowance (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (index : Fin mesh.owner.internalEdges.length)
    (factor : Rational → Rational) : Rational :=
  let last := (mesh.manifold.incidence.internalCornerPair index).2
  Cell.taggedReading clock.cells (fun time => bank.pairedTagAllowance mesh period index (factor time) time) +
    (1 / 2 : Rational) ^ clock.depth * Fraction.abs
      (bank.coefficient (mesh := mesh) period last 1 - bank.coefficient (mesh := mesh) period last 0)

/-- Accumulate every actual paired side's allowance with the existing balanced rational fold. -/
public def allowanceSum (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature)
    (factor : Fin mesh.owner.internalEdges.length → Rational → Rational) : Rational :=
  sumFinBalanced fun index => bank.seamAllowance mesh period clock index (factor index)

/-- The balanced allowance evaluates the same sum over the retained original seam indices. -/
public theorem allowanceSum_eq (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature)
    (factor : Fin mesh.owner.internalEdges.length → Rational → Rational) :
    bank.allowanceSum mesh period clock factor =
      sumFin (fun index => bank.seamAllowance mesh period clock index (factor index)) :=
  sumFinBalanced_eq _

/-- Bound the two actual directed side readings of one original paired seam. -/
public theorem seam_abs_le (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (index : Fin mesh.owner.internalEdges.length)
    (factor : Rational → Rational)
    (positive : ∀ tag : Fin clock.cells.length, 0 < factor (clock.cells[tag.val]'tag.isLt).start)
    (admitted : bank.PairAdmitted mesh clock index) :
    let pair := mesh.manifold.incidence.internalCornerPair index
    Fraction.abs (bank.side (mesh := mesh) period clock pair.1 + bank.side (mesh := mesh) period clock pair.2) ≤
      bank.seamAllowance mesh period clock index factor := by
  dsimp only [seamAllowance]
  rw [bank.pairedSide_eq mesh period clock index]
  let pair := mesh.manifold.incidence.internalCornerPair index
  let first := bank.coefficient (mesh := mesh) period pair.1
  let last := bank.coefficient (mesh := mesh) period pair.2
  let opposite := fun time => last (1 - time)
  let paid := fun time => bank.pairedTagAllowance mesh period index (factor time) time
  let step := (1 / 2 : Rational) ^ clock.depth
  have localEstimate := clock_abs_le clock (fun t => first t + opposite t) paid (fun cell member => by
    obtain ⟨tag, within, selected⟩ := Data.List.Membership.getElem_of_mem member
    have atTag := admitted ⟨tag, within⟩
    have ownScale := positive ⟨tag, within⟩
    change 0 < factor (clock.cells[tag]'within).start at ownScale
    rw [selected] at ownScale
    change bank.AdmittedAt (mesh := mesh) pair.1 (clock.cells[tag]'within).start ∧
      bank.AdmittedAt (mesh := mesh) pair.2 (clock.cells[tag]'within).start ∧
      bank.AdmittedAt (mesh := mesh) pair.2 (1 - (clock.cells[tag]'within).start) at atTag
    rw [selected] at atTag
    exact bank.pairedTag_abs_le mesh period index (factor cell.start) cell.start ownScale atTag.1 atTag.2.2)
  change Fraction.abs (Cell.taggedReading clock.cells (fun t => first t + opposite t) -
    step * (last 1 - last 0)) ≤ _
  rw [show Cell.taggedReading clock.cells (fun t => first t + opposite t) - step * (last 1 - last 0) =
    Cell.taggedReading clock.cells (fun t => first t + opposite t) + -(step * (last 1 - last 0)) by ring1]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct localEstimate ?_)
  rw [Bounds.Abs.abs_neg_direct, abs_mul_direct, abs_of_nonnegative
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)]

/-- The complete original face-side sum reads exactly both directions of every retained internal edge. -/
public theorem boundarySum_pairs (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) :
    bank.boundarySum mesh period clock =
      sumFin fun index =>
        let pair := mesh.manifold.incidence.internalCornerPair index
        bank.side (mesh := mesh) period clock pair.1 + bank.side (mesh := mesh) period clock pair.2 := by
  rw [boundarySum, sumFinBalanced_eq]
  let checked := mesh.manifold.incidence
  let value (slot : Slot mesh.owner) := bank.side (mesh := mesh) period clock (checked.corner slot)
  have incidence := checked.sum_slots value
  have empty : sumFin (fun index => value (.boundary index)) = 0 := by
    apply (sumFin_congr ?_).trans sumFin_zero
    intro index
    exact (Nat.not_lt_zero index.val (mesh.closed ▸ index.isLt)).elim
  rw [empty, zero_add] at incidence
  calc
    _ = sumFin (fun face => value (checked.slot ⟨face, 0⟩) +
      value (checked.slot ⟨face, 1⟩) + value (checked.slot ⟨face, 2⟩)) := by
      apply sumFin_congr
      intro face
      dsimp only [value]
      rw [checked.corner_slot, checked.corner_slot, checked.corner_slot]
    _ = _ := incidence

/-- Accumulate an absolute allowance over the same indexed original occurrences. -/
private theorem sumFin_abs_le {count : Nat} (value allowance : Fin count → Rational)
    (paid : ∀ index, Fraction.abs (value index) ≤ allowance index) :
    Fraction.abs (sumFin value) ≤ sumFin allowance := by
  induction count with
  | zero => change Fraction.abs (0 : Rational) ≤ 0; decide +kernel
  | succ count ih =>
    rw [sumFin_succ, sumFin_succ]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (paid 0)
      (ih (fun index => value index.succ) (fun index => allowance index.succ) (fun index => paid index.succ)))

/-- The complete original closed-side reading is paid by its per-seam normal and clock allowances.

The signed reading uses the same original face connection bank and
native tags. The bound visits every actual opposite occurrence pair
of the closed mesh once, preserving its individual positive alignment.
-/
public theorem boundarySum_abs_le (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (factor : Fin mesh.owner.internalEdges.length → Rational → Rational)
    (positive : ∀ (index : Fin mesh.owner.internalEdges.length) (tag : Fin clock.cells.length),
      0 < factor index (clock.cells[tag.val]'tag.isLt).start)
    (admitted : ∀ index, bank.PairAdmitted mesh clock index) :
    Fraction.abs (bank.boundarySum mesh period clock) ≤ bank.allowanceSum mesh period clock factor := by
  rw [bank.boundarySum_pairs mesh period clock, bank.allowanceSum_eq]
  exact sumFin_abs_le _ _ (fun index => bank.seam_abs_le mesh period clock index (factor index)
    (positive index) (admitted index))

end BoundaryBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace
