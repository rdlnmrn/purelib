module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Data.Fin.Bijection.Path
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk

/-! Dyadic rectangle transports compose the actual directed subedge
bijections. Commuting transports on every original leaf imply commuting
exterior routes and identity counterclockwise monodromy on the parent. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.Transport

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational

variable {count : Nat}

/-- Compose positive horizontal subedges in their original left-to-right traversal order. -/
@[expose] def horizontalSubdivision (horizontal : Fraction.Rational → Fraction.Rational → Fraction.Rational →
    Fin.Bijection count count) : Nat → Fraction.Rational → Fraction.Rational → Fraction.Rational →
      Fin.Bijection count count
  | 0, lower, upper, height => horizontal lower upper height
  | depth + 1, lower, upper, height =>
      Fin.Bijection.comp
        (horizontalSubdivision horizontal depth (PreparedBoxPartitions.midpoint lower upper) upper height)
        (horizontalSubdivision horizontal depth lower (PreparedBoxPartitions.midpoint lower upper) height)

/-- Compose positive vertical subedges in their original bottom-to-top traversal order. -/
@[expose] def verticalSubdivision (vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational →
    Fin.Bijection count count) : Nat → Fraction.Rational → Fraction.Rational → Fraction.Rational →
      Fin.Bijection count count
  | 0, horizontal, lower, upper => vertical horizontal lower upper
  | depth + 1, horizontal, lower, upper =>
      Fin.Bijection.comp
        (verticalSubdivision vertical depth horizontal (PreparedBoxPartitions.midpoint lower upper) upper)
        (verticalSubdivision vertical depth horizontal lower (PreparedBoxPartitions.midpoint lower upper))

/-- Additional horizontal subdivision retains the same ordered action when grouped by the original coarse intervals.

Each original coarse interval retains its complete descendant word.
Composition applies those same descendants in left-to-right order.
-/
theorem horizontalSubdivision_add
    (horizontal : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth extra : Nat) (lower upper height : Fraction.Rational) (label : Fin count) :
    (horizontalSubdivision horizontal (depth + extra) lower upper height).forward label =
      (horizontalSubdivision (horizontalSubdivision horizontal extra) depth lower upper height).forward label := by
  induction depth generalizing lower upper label with
  | zero => rewrite [Nat.zero_add]; rfl
  | succ depth ih =>
      rewrite [Nat.succ_add]
      change (horizontalSubdivision horizontal (depth + extra) (PreparedBoxPartitions.midpoint lower upper)
        upper height).forward
        ((horizontalSubdivision horizontal (depth + extra) lower (PreparedBoxPartitions.midpoint lower upper)
          height).forward label) = _
      exact (ih _ _ _).trans (congrArg
        (horizontalSubdivision (horizontalSubdivision horizontal extra) depth
          (PreparedBoxPartitions.midpoint lower upper) upper height).forward (ih _ _ label))

/-- Additional vertical subdivision retains the same ordered action when grouped by the original coarse intervals.

Each original coarse interval retains its complete descendant word.
Composition applies those same descendants in bottom-to-top order.
-/
theorem verticalSubdivision_add
    (vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth extra : Nat) (horizontal lower upper : Fraction.Rational) (label : Fin count) :
    (verticalSubdivision vertical (depth + extra) horizontal lower upper).forward label =
      (verticalSubdivision (verticalSubdivision vertical extra) depth horizontal lower upper).forward label := by
  induction depth generalizing lower upper label with
  | zero => rewrite [Nat.zero_add]; rfl
  | succ depth ih =>
      rewrite [Nat.succ_add]
      change (verticalSubdivision vertical (depth + extra) horizontal (PreparedBoxPartitions.midpoint lower upper)
        upper).forward
        ((verticalSubdivision vertical (depth + extra) horizontal lower
          (PreparedBoxPartitions.midpoint lower upper)).forward label) = _
      exact (ih _ _ _).trans (congrArg
        (verticalSubdivision (verticalSubdivision vertical extra) depth horizontal
          (PreparedBoxPartitions.midpoint lower upper) upper).forward (ih _ _ label))

/-- Agreement on the original horizontal leaf sides preserves either complete subdivided exterior side action.

The exact original quadrant traversal covers each coarse side. Pointwise
agreement is transported through its same ordered pair of child actions.
-/
theorem horizontalSubdivision_eq_of_cells
    (first last : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth : Nat) (box : Box)
    (same : ∀ leaf ∈ PreparedBoxPartitions.cells depth box, ∀ (top : Bool) label,
      (first leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward label =
        (last leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward label)
    (top : Bool) (label : Fin count) :
    (horizontalSubdivision first depth box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward label =
      (horizontalSubdivision last depth box.xLower box.xUpper
        (if top then box.yUpper else box.yLower)).forward label := by
  induction depth generalizing box label with
  | zero => exact same box List.mem_cons_self top label
  | succ depth ih =>
      cases top with
      | false =>
          exact (ih (PreparedBoxPartitions.child box true false)
            (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨true, false, member⟩)) _).trans
            (congrArg (horizontalSubdivision last depth (PreparedBoxPartitions.midpoint box.xLower box.xUpper)
              box.xUpper box.yLower).forward
              (ih (PreparedBoxPartitions.child box false false)
                (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨false, false, member⟩)) label))
      | true =>
          exact (ih (PreparedBoxPartitions.child box true true)
            (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨true, true, member⟩)) _).trans
            (congrArg (horizontalSubdivision last depth (PreparedBoxPartitions.midpoint box.xLower box.xUpper)
              box.xUpper box.yUpper).forward
              (ih (PreparedBoxPartitions.child box false true)
                (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨false, true, member⟩)) label))

/-- Agreement on the original vertical leaf sides preserves either complete subdivided exterior side action.

The exact original quadrant traversal covers each coarse side. Pointwise
agreement is transported through its same ordered pair of child actions.
-/
theorem verticalSubdivision_eq_of_cells
    (first last : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth : Nat) (box : Box)
    (same : ∀ leaf ∈ PreparedBoxPartitions.cells depth box, ∀ (right : Bool) label,
      (first (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward label =
        (last (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward label)
    (right : Bool) (label : Fin count) :
    (verticalSubdivision first depth (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward label =
      (verticalSubdivision last depth (if right then box.xUpper else box.xLower)
        box.yLower box.yUpper).forward label := by
  induction depth generalizing box label with
  | zero => exact same box List.mem_cons_self right label
  | succ depth ih =>
      cases right with
      | false =>
          exact (ih (PreparedBoxPartitions.child box false true)
            (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨false, true, member⟩)) _).trans
            (congrArg (verticalSubdivision last depth box.xLower
              (PreparedBoxPartitions.midpoint box.yLower box.yUpper) box.yUpper).forward
              (ih (PreparedBoxPartitions.child box false false)
                (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨false, false, member⟩)) label))
      | true =>
          exact (ih (PreparedBoxPartitions.child box true true)
            (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨true, true, member⟩)) _).trans
            (congrArg (verticalSubdivision last depth box.xUpper
              (PreparedBoxPartitions.midpoint box.yLower box.yUpper) box.yUpper).forward
              (ih (PreparedBoxPartitions.child box true false)
                (fun leaf member => same leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨true, false, member⟩)) label))

/-- The two positive routes from lower left to upper right transport every original label identically. -/
@[expose] def Commutative
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (box : Box) : Prop :=
  ∀ label, (vertical box.xUpper box.yLower box.yUpper).forward
      ((horizontal box.xLower box.xUpper box.yLower).forward label) =
    (horizontal box.xLower box.xUpper box.yUpper).forward
      ((vertical box.xLower box.yLower box.yUpper).forward label)

/-- Four commuting child rectangles give commuting routes on the parent's next subdivided exterior.

Shared half-sides use exactly the same bijections in both adjacent
children. The proof changes route across each retained child in order;
it requires no commutativity of the individual permutations.
-/
theorem commutative_children
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth : Nat) (box : Box)
    (children : ∀ xHigh yHigh,
      Commutative (horizontalSubdivision horizontal depth) (verticalSubdivision vertical depth)
        (PreparedBoxPartitions.child box xHigh yHigh)) :
    Commutative (horizontalSubdivision horizontal (depth + 1))
      (verticalSubdivision vertical (depth + 1)) box := by
  intro label
  let xMiddle := PreparedBoxPartitions.midpoint box.xLower box.xUpper
  let yMiddle := PreparedBoxPartitions.midpoint box.yLower box.yUpper
  let horizontal := horizontalSubdivision horizontal depth
  let vertical := verticalSubdivision vertical depth
  have lowerLeft := children false false label
  have lowerRight := children true false ((horizontal box.xLower xMiddle box.yLower).forward label)
  have upperRight := children true true
    ((horizontal box.xLower xMiddle yMiddle).forward ((vertical box.xLower box.yLower yMiddle).forward label))
  have upperLeft := children false true ((vertical box.xLower box.yLower yMiddle).forward label)
  change (vertical xMiddle box.yLower yMiddle).forward
      ((horizontal box.xLower xMiddle box.yLower).forward label) =
    (horizontal box.xLower xMiddle yMiddle).forward
      ((vertical box.xLower box.yLower yMiddle).forward label) at lowerLeft
  change (vertical box.xUpper box.yLower yMiddle).forward
      ((horizontal xMiddle box.xUpper box.yLower).forward
        ((horizontal box.xLower xMiddle box.yLower).forward label)) =
    (horizontal xMiddle box.xUpper yMiddle).forward
      ((vertical xMiddle box.yLower yMiddle).forward
        ((horizontal box.xLower xMiddle box.yLower).forward label)) at lowerRight
  change (vertical box.xUpper yMiddle box.yUpper).forward
      ((horizontal xMiddle box.xUpper yMiddle).forward
        ((horizontal box.xLower xMiddle yMiddle).forward
          ((vertical box.xLower box.yLower yMiddle).forward label))) =
    (horizontal xMiddle box.xUpper box.yUpper).forward
      ((vertical xMiddle yMiddle box.yUpper).forward
        ((horizontal box.xLower xMiddle yMiddle).forward
          ((vertical box.xLower box.yLower yMiddle).forward label))) at upperRight
  change (vertical xMiddle yMiddle box.yUpper).forward
      ((horizontal box.xLower xMiddle yMiddle).forward
        ((vertical box.xLower box.yLower yMiddle).forward label)) =
    (horizontal box.xLower xMiddle box.yUpper).forward
      ((vertical box.xLower yMiddle box.yUpper).forward
        ((vertical box.xLower box.yLower yMiddle).forward label)) at upperLeft
  change (vertical box.xUpper yMiddle box.yUpper).forward
      ((vertical box.xUpper box.yLower yMiddle).forward
        ((horizontal xMiddle box.xUpper box.yLower).forward
          ((horizontal box.xLower xMiddle box.yLower).forward label))) =
    (horizontal xMiddle box.xUpper box.yUpper).forward
      ((horizontal box.xLower xMiddle box.yUpper).forward
        ((vertical box.xLower yMiddle box.yUpper).forward
          ((vertical box.xLower box.yLower yMiddle).forward label)))
  rewrite [lowerRight, lowerLeft, upperRight, upperLeft]
  rfl

/-- Commuting transports on every computed original leaf give commuting exterior routes on the original rectangle. -/
theorem commutative_of_cells
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth : Nat) (box : Box)
    (leaves : ∀ leaf ∈ PreparedBoxPartitions.cells depth box, Commutative horizontal vertical leaf) :
    Commutative (horizontalSubdivision horizontal depth) (verticalSubdivision vertical depth) box := by
  induction depth generalizing box with
  | zero => exact leaves box List.mem_cons_self
  | succ depth ih =>
      apply commutative_children horizontal vertical depth box
      intro xHigh yHigh
      exact ih (PreparedBoxPartitions.child box xHigh yHigh) (fun leaf member =>
        leaves leaf (PreparedBoxPartitions.mem_cells_succ.mpr ⟨xHigh, yHigh, member⟩))

/-- Compose bottom, right, reversed top and reversed left transports around the original rectangle. -/
@[expose] def boundary
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (box : Box) : Fin.Bijection count count :=
  Fin.Bijection.comp (vertical box.xLower box.yLower box.yUpper).reverse
    (Fin.Bijection.comp (horizontal box.xLower box.xUpper box.yUpper).reverse
      (Fin.Bijection.comp (vertical box.xUpper box.yLower box.yUpper)
        (horizontal box.xLower box.xUpper box.yLower)))

/-- Pointwise agreement of the four retained side transports preserves the whole counterclockwise boundary action.

The reversed top and left sides use the same retained inverse bijections.
Their pointwise agreements follow from the supplied forward agreements;
the proof retains the actual bottom-right-top-left composition order.
-/
theorem boundary_congr
    (firstHorizontal firstVertical lastHorizontal lastVertical :
      Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count) (box : Box)
    (horizontal : ∀ (top : Bool) label,
      (firstHorizontal box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward label =
        (lastHorizontal box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward label)
    (vertical : ∀ (right : Bool) label,
      (firstVertical (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward label =
        (lastVertical (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward label)
    (label : Fin count) :
    (boundary firstHorizontal firstVertical box).forward label =
      (boundary lastHorizontal lastVertical box).forward label := by
  have bottom (index : Fin count) : (firstHorizontal box.xLower box.xUpper box.yLower).forward index =
      (lastHorizontal box.xLower box.xUpper box.yLower).forward index := by
    have same := horizontal false index
    rewrite [ite_eq_right (by decide : (false : Bool) ≠ true)] at same
    exact same
  have right (index : Fin count) : (firstVertical box.xUpper box.yLower box.yUpper).forward index =
      (lastVertical box.xUpper box.yLower box.yUpper).forward index := by
    have same := vertical true index
    rewrite [ite_eq_left (rfl : (true : Bool) = true)] at same
    exact same
  have top (index : Fin count) : (firstHorizontal box.xLower box.xUpper box.yUpper).forward index =
      (lastHorizontal box.xLower box.xUpper box.yUpper).forward index := by
    have same := horizontal true index
    rewrite [ite_eq_left (rfl : (true : Bool) = true)] at same
    exact same
  have left (index : Fin count) : (firstVertical box.xLower box.yLower box.yUpper).forward index =
      (lastVertical box.xLower box.yLower box.yUpper).forward index := by
    have same := vertical false index
    rewrite [ite_eq_right (by decide : (false : Bool) ≠ true)] at same
    exact same
  have topInverse : ∀ index, (firstHorizontal box.xLower box.xUpper box.yUpper).backward index =
      (lastHorizontal box.xLower box.xUpper box.yUpper).backward index := Fin.Bijection.Basic.reverse_same top
  have leftInverse : ∀ index, (firstVertical box.xLower box.yLower box.yUpper).backward index =
      (lastVertical box.xLower box.yLower box.yUpper).backward index := Fin.Bijection.Basic.reverse_same left
  change (firstVertical box.xLower box.yLower box.yUpper).backward
      ((firstHorizontal box.xLower box.xUpper box.yUpper).backward
        ((firstVertical box.xUpper box.yLower box.yUpper).forward
          ((firstHorizontal box.xLower box.xUpper box.yLower).forward label))) = _
  rewrite [bottom label, right, topInverse, leftInverse]
  rfl

/-- Commuting positive routes make the actual counterclockwise boundary transport return every original label. -/
theorem boundary_closed
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (box : Box) (commutes : Commutative horizontal vertical box) (label : Fin count) :
    (boundary horizontal vertical box).forward label = label := by
  change (vertical box.xLower box.yLower box.yUpper).backward
      ((horizontal box.xLower box.xUpper box.yUpper).backward
        ((vertical box.xUpper box.yLower box.yUpper).forward
          ((horizontal box.xLower box.xUpper box.yLower).forward label))) = label
  rewrite [commutes label, (horizontal box.xLower box.xUpper box.yUpper).backward_forward,
    (vertical box.xLower box.yLower box.yUpper).backward_forward]
  rfl

/-- Leaf closing laws construct identity monodromy on the complete subdivided original exterior. -/
theorem subdivided_boundary_closed
    (horizontal vertical : Fraction.Rational → Fraction.Rational → Fraction.Rational → Fin.Bijection count count)
    (depth : Nat) (box : Box)
    (leaves : ∀ leaf ∈ PreparedBoxPartitions.cells depth box, Commutative horizontal vertical leaf)
    (label : Fin count) :
    (boundary (horizontalSubdivision horizontal depth) (verticalSubdivision vertical depth) box).forward label =
      label :=
  boundary_closed _ _ box (commutative_of_cells horizontal vertical depth box leaves) label

/-- The ordered horizontal coordinate word composes the same retained dyadic subedge bijections. -/
theorem along_horizontal (step : PreparedBoxBoundary.Edge → Fin.Bijection count count) (depth : Nat)
    (lower upper height : Fraction.Rational) (label : Fin count) :
    (Fin.Bijection.along step (PreparedBoxBoundary.horizontalEdges depth lower upper height)).forward label =
      (horizontalSubdivision (fun lower upper height => step ⟨⟨lower, height⟩, ⟨upper, height⟩⟩)
        depth lower upper height).forward label := by
  induction depth generalizing lower upper label with
  | zero => rfl
  | succ depth ih =>
      rewrite [PreparedBoxBoundary.horizontalEdges, Fin.Bijection.along_append, ih, ih]
      rfl

/-- The ordered vertical coordinate word composes the same retained dyadic subedge bijections. -/
theorem along_vertical (step : PreparedBoxBoundary.Edge → Fin.Bijection count count) (depth : Nat)
    (horizontal lower upper : Fraction.Rational) (label : Fin count) :
    (Fin.Bijection.along step (PreparedBoxBoundary.verticalEdges depth horizontal lower upper)).forward label =
      (verticalSubdivision (fun horizontal lower upper => step ⟨⟨horizontal, lower⟩, ⟨horizontal, upper⟩⟩)
        depth horizontal lower upper).forward label := by
  induction depth generalizing lower upper label with
  | zero => rfl
  | succ depth ih =>
      rewrite [PreparedBoxBoundary.verticalEdges, Fin.Bijection.along_append, ih, ih]
      rfl

/-- The actual ordered exterior word has the same retained action as its four composed oriented side transports. -/
theorem along_boundary (step : PreparedBoxBoundary.Edge → Fin.Bijection count count) (depth : Nat) (box : Box)
    (opposite : ∀ edge label, (step edge.swap).forward label = (step edge).backward label)
    (label : Fin count) :
    (Fin.Bijection.along step (PreparedBoxBoundary.boundaryEdges depth box)).forward label =
      (boundary
        (horizontalSubdivision (fun lower upper height => step ⟨⟨lower, height⟩, ⟨upper, height⟩⟩) depth)
        (verticalSubdivision (fun horizontal lower upper => step ⟨⟨horizontal, lower⟩, ⟨horizontal, upper⟩⟩) depth)
        box).forward label := by
  unfold PreparedBoxBoundary.boundaryEdges PreparedBoxBoundary.reverseEdges
  rewrite [Fin.Bijection.along_append, Fin.Bijection.along_append, Fin.Bijection.along_append,
    Fin.Bijection.along_reverse_map step Prod.swap _ (fun edge _ => opposite edge),
    Fin.Bijection.along_reverse_map step Prod.swap _ (fun edge _ => opposite edge)]
  have top : ∀ index,
      (Fin.Bijection.along step (PreparedBoxBoundary.horizontalEdges depth box.xLower box.xUpper box.yUpper)).backward
        index = (horizontalSubdivision _ depth box.xLower box.xUpper box.yUpper).backward index :=
    Fin.Bijection.Basic.reverse_same (along_horizontal step depth box.xLower box.xUpper box.yUpper)
  have left : ∀ index,
      (Fin.Bijection.along step (PreparedBoxBoundary.verticalEdges depth box.xLower box.yLower box.yUpper)).backward
        index = (verticalSubdivision _ depth box.xLower box.yLower box.yUpper).backward index :=
    Fin.Bijection.Basic.reverse_same (along_vertical step depth box.xLower box.yLower box.yUpper)
  change _ = (verticalSubdivision _ depth box.xLower box.yLower box.yUpper).backward
    ((horizontalSubdivision _ depth box.xLower box.xUpper box.yUpper).backward
      ((verticalSubdivision _ depth box.xUpper box.yLower box.yUpper).forward
        ((horizontalSubdivision _ depth box.xLower box.xUpper box.yLower).forward label)))
  rewrite [along_horizontal, along_vertical, top, left]
  rfl

end Purelib.Geometry.Rectangle.Partition.Transport
