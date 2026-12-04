module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Cell
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Correction
import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Box.Basic

/-! # Inspect the actual inverse anchors on every original named leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {partition : box.Partition} {census : Named system partition}
variable {continued : Continuation census} {index : Fin partition.leaves.length}
variable {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
variable {cell : RayBox} {request : Rational}

private instance anchorInsideDecidable {upper : Bool} (reading : TriangleRead continued same cell upper request) :
    Decidable reading.AnchorInside :=
  RayBox.containsDecidable _ _

/-- The two actual anchor tests report every failure of the current inverse readings. -/
public inductive AnchorGaps (lower upper : Prop) where
  /-- Only the lower half's actual anchor failed. -/
  | lower (outside : ¬ lower) (inside : upper)
  /-- Only the upper half's actual anchor failed. -/
  | upper (inside : lower) (outside : ¬ upper)
  /-- Both actual anchors failed. -/
  | both (lowerOutside : ¬ lower) (upperOutside : ¬ upper)

namespace CellLeaf

set_option genInjectivity false in
/-- Inspect a leaf once and retain its two inverse triangles even when an anchor misses the continuation. -/
public inductive Inspection (continued : Continuation census) (index : Fin partition.leaves.length)
    (cell : RayBox) (request : Rational) where
  /-- Both anchors met the condition, or the same original census excluded this leaf. -/
  | ready (entry : CellLeaf continued index cell request)
  /-- The actual two samples and the exact set of unsuccessful containment tests. -/
  | unresolved {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
      (lower : TriangleRead continued same cell false request) (upper : TriangleRead continued same cell true request)
      (gaps : AnchorGaps lower.AnchorInside upper.AnchorInside)
  /-- The bounded attempt retained the actual searches of both halves and at least one exhausted vertex. -/
  | exhausted {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
      (budget : Nat) (lower : TriangleRead.Corrections continued same cell false request budget)
      (upper : TriangleRead.Corrections continued same cell true request budget)
      (failed : lower.entry = none ∨ upper.entry = none)

namespace Inspection

/-- The retained inspection is ready when it carries an original inverse-entry certificate. -/
@[expose] public def Accepted : Inspection continued index cell request → Prop
  | .ready _ => True
  | .unresolved _ _ _ => False
  | .exhausted _ _ _ _ => False

/-- Decide acceptance by inspecting the retained outcome without re-evaluating the actual anchors. -/
public instance (observed : Inspection continued index cell request) : Decidable observed.Accepted := by
  cases observed
  · exact isTrue True.intro
  · exact isFalse id
  · exact isFalse id

/-- An accepted inspection returns the original retained cell entry. -/
public def entry (observed : Inspection continued index cell request) (accepted : observed.Accepted) :
    CellLeaf continued index cell request :=
  match observed, accepted with
  | .ready saved, _ => saved
  | .unresolved _ _ _, impossible => False.elim impossible
  | .exhausted _ _ _ _, impossible => False.elim impossible

end Inspection

/-- Check both original triangles by their bounded residual and anchor searches. -/
private def inspectBounded (continued : Continuation census) (same : census.leaf index = .inr name)
    (cell : RayBox) (fits : cell.Refines continued.target) (request : Rational) (budget : Nat) :
    Inspection continued index cell request :=
  let lower := TriangleRead.inspect continued same cell fits false request budget
  let upper := TriangleRead.inspect continued same cell fits true request budget
  match left : lower.entry, right : upper.entry with
  | some lowerRead, some upperRead =>
    .ready (.read ⟨PolynomialJet.ofRanges (continued.sheet same).derivatives,
      (fun | false => lowerRead.val | true => upperRead.val), fun
      | false => lowerRead.property
      | true => upperRead.property⟩)
  | none, _ => .exhausted budget lower upper (.inl left)
  | some _, none => .exhausted budget lower upper (.inr right)

/-- Use the requested correction policy on the same original pair of target triangles. -/
private def inspect (continued : Continuation census) (index : Fin partition.leaves.length)
    (cell : RayBox) (fits : cell.Refines continued.target) (request : Rational) (bounded : Option Nat) :
    Inspection continued index cell request :=
  match same : census.leaf index with
  | .inl omitted => .ready (.excluded omitted same)
  | .inr _ =>
    match bounded with
    | some budget => inspectBounded continued same cell fits request budget
    | none =>
        let lower := TriangleRead.build continued same cell fits false request
        let upper := TriangleRead.build continued same cell fits true request
        if lowerInside : lower.AnchorInside then
          if upperInside : upper.AnchorInside then
            .ready (.read ⟨PolynomialJet.ofRanges (continued.sheet same).derivatives,
              (fun | false => lower | true => upper), fun
              | false => lowerInside
              | true => upperInside⟩)
          else .unresolved lower upper (.upper lowerInside upperInside)
        else
          if upperInside : upper.AnchorInside then .unresolved lower upper (.lower lowerInside upperInside)
          else .unresolved lower upper (.both lowerInside upperInside)

end CellLeaf

namespace CellBank

/-- Every original leaf's retained outcome for the same finite attempt at a single target rectangle. -/
public abbrev Inspections (continued : Continuation census) (cell : RayBox) (request : Rational) :=
  DependentVector fun index : Fin partition.leaves.length => CellLeaf.Inspection continued index cell request

set_option genInjectivity false in
/-- Inspect the same retained inverse anchors on the whole original census. -/
public inductive Inspection (continued : Continuation census) (cell : RayBox) (request : Rational) where
  /-- Every original named leaf has both of its checked anchors. -/
  | ready (bank : CellBank continued cell request)
  /-- Keep all original outcomes and an actual unsuccessful index. -/
  | unresolved (observed : Inspections continued cell request) (index : Fin partition.leaves.length)
      (failed : ¬ (observed.get index).Accepted)

/-- Materialize and check each actual pair once, preserving every unresolved original indexed sample.

The optional budget selects bounded, directly checked corrections at
each vertex. The default uses the prescribed sufficient-depth readings.
-/
public def inspect (continued : Continuation census) (cell : RayBox) (fits : cell.Refines continued.target)
    (request : Rational) (bounded : Option Nat := none) : Inspection continued cell request :=
  let observed := DependentVector.ofFn fun index => CellLeaf.inspect continued index cell fits request bounded
  match FiniteCheck.check (fun index => (observed.get index).Accepted) with
  | .valid ready => .ready (DependentVector.ofFn fun index => (observed.get index).entry (ready index))
  | .invalid index failed => .unresolved observed index failed

end CellBank

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
