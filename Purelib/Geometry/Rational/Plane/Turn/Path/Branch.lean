module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Tactic.QuotientFreeOmega

/-!
# Branch lifts along original finite paths

The original certified traversal owns the path, zero-exclusion cover, endpoint
normalizations and signed cut crossings. An initial branch lift transports
along that same cached traversal. Its final winding and correction to a
selected terminal lift are derived from the retained geometry.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {edge : PolynomialEdge} {parameter : Rational} {interval : Interval.Bounds}

namespace Traversal

/-- Transport of an admitted initial lift reads the original terminal ray and adds exactly the cached path crossings. -/
theorem branch_readback (path : Traversal edge parameter interval) (initial : Lifted parameter)
    (direction_eq : initial.direction = path.initial.direction) :
    Lifted.compose initial path.turn =
      Lifted.compose (Lifted.positiveTurn path.positive path.terminal.direction)
        (Lifted.integerTurns path.positive (initial.winding + path.crossings)) := by
  have initial_eq : initial =
      Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction)
        (Lifted.integerTurns path.positive initial.winding) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact direction_eq
    · change initial.winding = 0 + initial.winding
      omega0
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction)
          (Lifted.integerTurns path.positive initial.winding)) path.turn :=
      congrArg (fun turn => Lifted.compose turn path.turn) initial_eq
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction) path.turn)
        (Lifted.integerTurns path.positive initial.winding) := by
      rewrite [Lifted.compose_assoc,
        Lifted.compose_comm (Lifted.integerTurns path.positive initial.winding) path.turn,
        ← Lifted.compose_assoc]
      rfl
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn path.positive path.terminal.direction)
          (Lifted.integerTurns path.positive path.crossings))
        (Lifted.integerTurns path.positive initial.winding) :=
      congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns path.positive initial.winding))
        path.initial_compose_turn
    _ = _ := by
      rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
      have counts : path.crossings + initial.winding = initial.winding + path.crossings := by omega0
      rewrite [counts]
      rfl

end Traversal

/-- A branch constructed along the same original certified finite traversal from its supplied initial lift.

The traversal and initial lift remain indices. The actual final lift is
materialized once, with endpoint and signed-winding readback laws. All
whole-path nonzero evidence and endpoint caches remain with the original path.
-/
abbrev Branch (path : Traversal edge parameter interval) (initial : Lifted parameter) :=
  Lifted.Branch initial path.initial.direction path.terminal.direction path.turn path.crossings

namespace Branch

/-- Construct a final branch from the original retained path and initial lift, without rebuilding its caches. -/
@[expose] def ofInitial (path : Traversal edge parameter interval) (initial : Lifted parameter)
    (initial_eq : initial.direction = path.initial.direction) : Branch path initial :=
  let final := Lifted.compose initial path.turn
  let readback := path.branch_readback initial initial_eq
  ⟨initial_eq, final, rfl, by
    change (Lifted.compose initial path.turn).direction = path.terminal.direction
    rewrite [readback, Lifted.compose_integerTurns]
    rfl, by
    change (Lifted.compose initial path.turn).winding = initial.winding + path.crossings
    rewrite [readback, Lifted.compose_integerTurns]
    change 0 + (initial.winding + path.crossings) = initial.winding + path.crossings
    omega0⟩

/-- Adopt the original independent winding comparison and its exact cached traversal to construct a branch. -/
@[expose] def ofComparison (comparison : Winding.Comparison edge parameter) (initial : Lifted parameter)
    (initial_eq : initial.direction = comparison.traversal.initial.direction) :
    Branch comparison.traversal initial := ofInitial comparison.traversal initial initial_eq

variable {path : Traversal edge parameter interval} {initial : Lifted parameter}

/-- The original raw index agrees with the constructed branch's signed winding change and open endpoint phases. -/
theorem raw_eq (comparison : Winding.Comparison edge parameter)
    (branch : Branch comparison.traversal initial) :
    edge.doubledWinding = Winding.quarterPhase edge edge.stop - Winding.quarterPhase edge edge.start +
      4 * (branch.final.winding - initial.winding) := by
  have raw := comparison.raw_eq
  have winding := branch.winding_eq
  omega0

/-- Retain the computed correction from the actual path branch to a selected lift on the original endpoint ray. -/
@[expose] def correction (branch : Branch path initial) (target : Lifted parameter)
    (terminal_eq : target.direction = path.terminal.direction) : Lifted.Correction branch.final target :=
  Lifted.Correction.ofDirections branch.final target (branch.terminal_eq.trans terminal_eq.symm)

/-- The terminal branch correction is target winding minus the initial winding and the actual whole-path crossings. -/
theorem correction_value (branch : Branch path initial) (target : Lifted parameter)
    (terminal_eq : target.direction = path.terminal.direction) :
    (branch.correction target terminal_eq).value = target.winding - (initial.winding + path.crossings) := by
  change target.winding - branch.final.winding = _
  rewrite [branch.winding_eq]
  rfl

/-- The selected terminal correction vanishes exactly when that lift is the actual transported path branch. -/
theorem correction_zero_iff (branch : Branch path initial) (target : Lifted parameter)
    (terminal_eq : target.direction = path.terminal.direction) :
    (branch.correction target terminal_eq).value = 0 ↔ branch.final = target :=
  (branch.correction target terminal_eq).value_eq_zero_iff

/-- Compute the target-minus-source correction between two actual retained final branches.

The original traversals, initial lifts and completed branches stay indices.
Only genuine equality of their terminal directions is required; the
original correction constructor reads the two saved final winding caches
without reconstructing a branch, normalization sample, cover or scan.
-/
def between {otherEdge : PolynomialEdge} {otherInterval : Interval.Bounds}
    {otherPath : Traversal otherEdge parameter otherInterval} {otherInitial : Lifted parameter}
    (left : Branch path initial) (right : Branch otherPath otherInitial)
    (terminal_eq : path.terminal.direction = otherPath.terminal.direction) :
    Lifted.Correction left.final right.final :=
  Lifted.Correction.ofDirections left.final right.final
    (left.terminal_eq.trans (terminal_eq.trans right.terminal_eq.symm))

/-- The actual final correction adds the retained initial correction and the two signed scanner contributions.

Both winding readbacks come from the original completed branches. The
supplied initial correction belongs to those same actual initial lifts;
its target-minus-source convention gives exactly the initial integer plus
right crossings minus left crossings, with all complete turns retained.
-/
theorem between_value {otherEdge : PolynomialEdge} {otherInterval : Interval.Bounds}
    {otherPath : Traversal otherEdge parameter otherInterval} {otherInitial : Lifted parameter}
    (left : Branch path initial) (right : Branch otherPath otherInitial)
    (terminal_eq : path.terminal.direction = otherPath.terminal.direction)
    (initialCorrection : Lifted.Correction initial otherInitial) :
    (left.between right terminal_eq).value =
      initialCorrection.value + otherPath.crossings - path.crossings := by
  have actual := (left.between right terminal_eq).value_eq
  have initialValue := initialCorrection.value_eq
  have leftWinding := left.winding_eq
  have rightWinding := right.winding_eq
  omega0

open Purelib.Algebra.Quadratic (Pair)

section Product

/-- Two stored terminal lifts compose from their original starting lifts and traversed turns. -/
private theorem compose_finals {leftEdge rightEdge : PolynomialEdge} {leftInterval rightInterval : Interval.Bounds}
    {leftPath : Traversal leftEdge parameter leftInterval} {rightPath : Traversal rightEdge parameter rightInterval}
    {leftInitial rightInitial : Lifted parameter}
    (left : Branch leftPath leftInitial) (right : Branch rightPath rightInitial) :
    Lifted.compose left.final right.final =
      Lifted.compose (Lifted.compose leftInitial rightInitial) (Lifted.compose leftPath.turn rightPath.turn) := by
  rewrite [left.final_eq, right.final_eq]
  exact Lifted.compose_interchange _ _ _ _

/-- Lift a product scan from the actual initial phase and source lifts.

The initial direction and complete turn laws bind the independent image
scan to both original scans. The terminal equation retains the signed
product of their two stored terminal lifts, including its cut carry.
-/
def ofProduct {phaseEdge sourceEdge imageEdge : PolynomialEdge}
    {phase : Winding.Comparison phaseEdge parameter} {source : Winding.Comparison sourceEdge parameter}
    {phaseInitial sourceInitial : Lifted parameter}
    (phaseBranch : Branch phase.traversal phaseInitial) (sourceBranch : Branch source.traversal sourceInitial)
    (image : Winding.Comparison imageEdge parameter)
    (imageInitial : image.traversal.initial.direction = Direction.multiply phase.traversal.positive
      phase.traversal.initial.direction source.traversal.initial.direction)
    (imageTurn : image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn) :
    {branch : Branch image.traversal (Lifted.compose phaseInitial sourceInitial) //
      branch.final = Lifted.compose phaseBranch.final sourceBranch.final} := by
  let branch := ofComparison image (Lifted.compose phaseInitial sourceInitial) (by
    rewrite [Lifted.compose_direction, phaseBranch.initial_eq, sourceBranch.initial_eq]
    exact imageInitial.symm)
  exact ⟨branch, branch.final_eq.trans ((congrArg (Lifted.compose (Lifted.compose phaseInitial sourceInitial))
    imageTurn).trans (compose_finals phaseBranch sourceBranch).symm)⟩

/-- Continue the next original scan through the inverse of the retained terminal phase.

The image branch is the same completed product started at the supplied
phase and source anchors. Its terminal law restores the full source lift
before the next scan, using the original meeting of the source and next rays.
-/
def continueInverseProduct {phaseEdge sourceEdge imageEdge nextEdge : PolynomialEdge}
    {phase : Winding.Comparison phaseEdge parameter} {source : Winding.Comparison sourceEdge parameter}
    {image : Winding.Comparison imageEdge parameter} {phaseInitial sourceInitial : Lifted parameter}
    (phaseBranch : Branch phase.traversal phaseInitial) (sourceBranch : Branch source.traversal sourceInitial)
    (product : {branch : Branch image.traversal (Lifted.compose phaseInitial sourceInitial) //
      branch.final = Lifted.compose phaseBranch.final sourceBranch.final})
    (next : Winding.Comparison nextEdge parameter)
    (meeting : source.traversal.terminal.direction = next.traversal.initial.direction) :
    {branch : Branch next.traversal (Lifted.compose phaseBranch.final.inverse product.val.final) //
      branch.final = Lifted.compose sourceBranch.final next.traversal.turn} := by
  let initial := Lifted.compose phaseBranch.final.inverse product.val.final
  have restored : initial = sourceBranch.final := by
    change Lifted.compose phaseBranch.final.inverse product.val.final = sourceBranch.final
    rewrite [product.property, ← Lifted.compose_assoc, Lifted.inverse_compose]
    exact Lifted.zero_compose _ _
  let branch := ofComparison next initial
    ((congrArg Lifted.direction restored).trans (sourceBranch.terminal_eq.trans meeting))
  exact ⟨branch, branch.final_eq.trans (congrArg (fun lift => Lifted.compose lift next.traversal.turn) restored)⟩

variable {parameter : Rational} {leftEdge rightEdge imageEdge : PolynomialEdge}
variable (left : Winding.Comparison leftEdge parameter)
  (right : Winding.Comparison rightEdge parameter)
  (image : Winding.Comparison imageEdge parameter)
variable {leftInitial rightInitial imageInitial : Lifted parameter}
variable (leftBranch : Branch left.traversal leftInitial)
  (rightBranch : Branch right.traversal rightInitial)
  (imageBranch : Branch image.traversal imageInitial)
variable {initialProduct : Lifted parameter}
variable (initial : Lifted.ProductCorrection leftInitial rightInitial initialProduct imageInitial)
variable (product : Lifted parameter)
  (productOriginal : product = Lifted.compose leftBranch.final rightBranch.final)
variable (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
variable (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
variable (positive : ∀ time, left.interval.Contains time → 0 < factor time)
variable (actual : ∀ time, left.interval.Contains time → value imageEdge parameter time =
  Pair.scale (factor time) (value leftEdge parameter time * value rightEdge parameter time))

/-- Transport the initial product correction through three original path branches.

The original comparisons and branches remain inputs, and the terminal
product is the supplied materialized product. Its projected direction and
correction follow from the whole-interval positive product geometry and the
actual branch displacements; no endpoint equality or proposed correction is
supplied separately.
-/
def productOfComparisons :
    {terminal : Lifted.ProductCorrection leftBranch.final rightBranch.final product imageBranch.final //
      terminal.value = initial.value} := by
  let twist := Lifted.integerTurns product.positive initial.value
  have initialSound : Lifted.compose (Lifted.compose leftInitial rightInitial) twist = imageInitial := by
    have original := congrArg (fun turn : Lifted parameter => Lifted.compose turn twist) initial.product_eq
    exact original.symm.trans initial.sound
  have turn := left.quadratic_product_turn right image rightInterval imageInterval proper factor positive actual
  have transported : Lifted.compose product twist = imageBranch.final := by
    calc
      _ = Lifted.compose
          (Lifted.compose (Lifted.compose leftInitial rightInitial)
            (Lifted.compose left.traversal.turn right.traversal.turn)) twist :=
        congrArg (fun lift => Lifted.compose lift twist)
          (productOriginal.trans (compose_finals leftBranch rightBranch))
      _ = Lifted.compose (Lifted.compose (Lifted.compose leftInitial rightInitial)
          image.traversal.turn) twist := by
        rewrite [turn]
        rfl
      _ = Lifted.compose (Lifted.compose (Lifted.compose leftInitial rightInitial) twist)
          image.traversal.turn := by
        rewrite [Lifted.compose_assoc, Lifted.compose_comm image.traversal.turn twist, ← Lifted.compose_assoc]
        rfl
      _ = Lifted.compose imageInitial image.traversal.turn := by
        rewrite [initialSound]
        rfl
      _ = imageBranch.final := imageBranch.final_eq.symm
  have projected : product.direction = imageBranch.final.direction := by
    have original := congrArg Lifted.direction transported
    change (Lifted.compose product (Lifted.integerTurns product.positive initial.value)).direction = _ at original
    rewrite [Lifted.compose_integerTurns] at original
    exact original
  let terminal := Lifted.ProductCorrection.ofProduct leftBranch.final rightBranch.final product
    imageBranch.final productOriginal projected
  have preserved : terminal.value = initial.value := by
    apply (terminal.correction.unique initial.value ?_).symm
    exact transported
  exact ⟨terminal, preserved⟩

/-- Read the actual terminal carry from a retained product correction without rebuilding the product. -/
theorem retainedProduct_carry
    (terminal : {certificate : Lifted.ProductCorrection leftBranch.final rightBranch.final product imageBranch.final //
      certificate.value = initial.value}) :
    terminal.val.value = imageBranch.final.winding -
      (leftBranch.final.winding + rightBranch.final.winding +
        Direction.carry leftBranch.final.positive leftBranch.final.direction rightBranch.final.direction) := by
  have reading := terminal.val.correction.value_eq
  change terminal.val.value = imageBranch.final.winding - product.winding at reading
  have winding := congrArg Lifted.winding terminal.val.product_eq
  rewrite [Lifted.compose_winding] at winding
  exact reading.trans (congrArg (fun value : Int => imageBranch.final.winding - value) winding)

/-- The original initial and retained terminal product corrections vanish in exactly the same cases. -/
theorem retainedProduct_zero_iff
    (terminal : {certificate : Lifted.ProductCorrection leftBranch.final rightBranch.final product imageBranch.final //
      certificate.value = initial.value}) : terminal.val.value = 0 ↔ initial.value = 0 := by
  exact ⟨fun zero => terminal.property.symm.trans zero, fun zero => terminal.property.trans zero⟩

end Product

end Branch

end Purelib.Geometry.Rational.Plane.Turn.Path
