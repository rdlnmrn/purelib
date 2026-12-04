module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Loop
-- The original closed-word case and local row projection supply the contact support readback.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Discover
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Tactic.Ring

/-! # The same original ambient area mask and retained directed boundary cycle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add_contains constant hull)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original graph Gaussian area coefficient under the same normalization as the boundary rate.

It uses the actual graph Hessian and induced determinant at the original
parameter tag. The retained rational quarter-period grid is shared with
the original boundary reading.
-/
@[expose] public def graphGaussianPeriodSource (height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let determinant := ((polynomialMetric height).formAt point).determinant
  (polynomialHessian height point).determinant / determinant ^ 2 * grid.density determinant /
    grid.fullTurnDenominator

/-- The computed graph-area coefficient reads the same intrinsic Gaussian expression. -/
public theorem graphGaussianPeriodSource_eq (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical)
    {partials : Field.Expressions (polynomialMetric height)}
    {connection : Connection.Expressions (polynomialMetric height) partials}
    (expression : Curvature.Expressions connection) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    graphGaussianPeriodSource height grid tag = expression.gaussian.eval point.environment *
      grid.density ((polynomialMetric height).formAt point).determinant / grid.fullTurnDenominator := by
  dsimp only
  unfold graphGaussianPeriodSource
  dsimp only
  rw [polynomialGaussian_eq]

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {seed : Fin bank.rows.length} {table : List bank.Endpoints}

/-- The exact original weighted area word masked by the physical ambient inequality. -/
@[expose] public def maskedArea (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    (original : Observation mesh source) : Rational :=
  (original.mask (fun tag => ambient.eval (ambientCoordinate
    (polynomialPosition height normal ⟨tag.re, tag.im⟩)) ≤ 0)).total

/-- The symmetric original omission allowance around the actual certified inside sum. -/
public def areaEnclosure (clip : ClipObservation original (ambientTrimPolynomial height normal ambient)) : Bounds :=
  Interval.Arithmetic.add (constant clip.interiorTotal)
    (hull (constant (-clip.omissionBound)) (constant clip.omissionBound))

/-- The original mask and the original retained boundary's area observation use the same clip cells. -/
private theorem sameClip (clip : ClipObservation original (ambientTrimPolynomial height normal ambient)) :
    clip = observeAmbientTrim height normal ambient original := by
  let reference := observeAmbientTrim height normal ambient original
  have same := clip.cells_eq.trans reference.cells_eq.symm
  cases clip
  cases saved : reference
  cases same
  rfl

/-- The original physical signed mask lies in the same clip observation's area enclosure. -/
public theorem areaEnclosure_contains (clip : ClipObservation original (ambientTrimPolynomial height normal ambient)) :
    (areaEnclosure clip).Contains (maskedArea height normal ambient original) := by
  have represented := ambientTrim_mask_sub_interior_le height normal ambient original
  rw [← sameClip clip] at represented
  let remainder := maskedArea height normal ambient original - clip.interiorTotal
  change Fraction.abs remainder ≤ clip.omissionBound at represented
  have upper := (Basic.le_max_left remainder (-remainder)).trans represented
  have negative := (Basic.le_max_right remainder (-remainder)).trans represented
  have lower := Arithmetic.neg_le_neg_direct negative
  rw [neg_neg] at lower
  have paid : (hull (constant (-clip.omissionBound)) (constant clip.omissionBound)).Contains remainder :=
    ⟨(Basic.min_le_left _ _).trans lower, upper.trans (Basic.le_max_right _ _)⟩
  have sum := add_contains (constant clip.interiorTotal) _ ⟨le_rfl, le_rfl⟩ paid
  change (areaEnclosure clip).Contains (clip.interiorTotal + remainder) at sum
  rw [show clip.interiorTotal + remainder = maskedArea height normal ambient original by
    dsimp only [remainder]; ring1] at sum
  exact sum

set_option genInjectivity false in
/-- An ordered readback of actual admitted contact rows from the original clip.

The area and signed Green computations use these same original leaves.
Geometric seam conditions are retained by the cycle that supplies the readback.
-/
public structure OrderedContact (rows : PieceBank clip depth) where
  /-- The order retains the original contact indices. -/
  order : List (Fin rows.rows.length)
  /-- The original admitted geometry in that order. -/
  word : ContactWord (ambientTrimPolynomial height normal ambient) source depth
  /-- Each original indexed occurrence is used at most once. -/
  distinct : order.Nodup
  /-- Each arc reads its actual original retained row at the displayed index. -/
  original : ∃ ready : ∀ slot : Fin order.length, (rows.rowAt order slot).Ready,
    word = List.ofFn fun slot => (rows.rowAt order slot).piece (ready slot)

namespace OrderedContact

variable (contour : OrderedContact bank)

/-- Check original clip coverage without replacing any of the original weighted source rows. -/
public def checkContactSupport : Check (fun index : Fin bank.rows.length => index ∈ contour.order) :=
  @Check.check _ _ (fun index => @Membership.decideEq _ (instDecidableEqFin _) index contour.order)

end OrderedContact

namespace Cycle

variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- A retained closed discovery reads the original admitted pieces at each of its original ordered indices. -/
public theorem word_rows :
    ∃ admitted : ∀ slot : Fin cycle.order.length, (bank.rowAt cycle.order slot).Ready,
      cycle.word = List.ofFn (fun slot => (bank.rowAt cycle.order slot).piece (admitted slot)) := by
  rcases cycle with ⟨order, word, closed⟩
  cases seen
  case checked indices result recorded =>
    cases result
    case checked admitted originalWord originalRows closure =>
      cases closure
      case closed =>
        have same := Option.some.inj closed
        cases same
        exact ⟨admitted, originalRows⟩
      all_goals cases closed
    all_goals cases closed
  all_goals cases closed

/-- Reading one admitted original row preserves its exact retained area-contact cell. -/
private theorem rowCell (row : PieceRow (ambientTrimPolynomial height normal ambient) source depth)
    (ready : row.Ready) : (row.piece ready).1 = row.1 := by
  rcases row with ⟨cell, outcome⟩
  cases outcome
  case admitted => rfl
  case unresolved => exact False.elim ready

/-- A successful original closed discovery visits each original index at most once. -/
public theorem order_nodup : cycle.order.Nodup := by
  rcases cycle with ⟨order, word, closed⟩
  cases seen
  case checked indices result recorded =>
    cases result
    case checked admitted originalWord originalRows closure =>
      cases closure
      case closed =>
        have same := congrArg Prod.fst (Option.some.inj closed)
        cases same
        have distinct : order.Nodup := by
          unfold PieceBank.checkOrder at recorded
          split at recorded
          · assumption
          · cases recorded
        exact distinct
      all_goals cases closed
    all_goals cases closed
  all_goals cases closed

/-- The exact-key cycle exposes the same original ordered rows to Green and area readers. -/
@[expose] public def orderedContact : OrderedContact bank :=
  ⟨cycle.order, cycle.word, cycle.order_nodup, cycle.word_rows⟩

/-- Check that the original closed word visits all indices of the retained area-contact bank. -/
public def checkContactSupport : Check (fun index : Fin bank.rows.length => index ∈ cycle.order) :=
  cycle.orderedContact.checkContactSupport

end Cycle

namespace OrderedContact

variable (contour : OrderedContact bank)

/-- The exact ordered boundary word reads every original contact leaf occurrence once under its checked support.

This permutation relates the original area bank to the actual ordered
contour. It preserves repeated physical leaf values as distinct occurrences.
-/
public theorem word_cells_perm (complete : ∀ index : Fin bank.rows.length, index ∈ contour.order) :
    (contour.word.map Sigma.fst).Perm clip.unresolvedCells := by
  let cellAt := fun index : Fin bank.rows.length => (bank.rows.get index).1
  let indices := List.ofFn (fun index : Fin bank.rows.length => index)
  have order : contour.order.Perm indices := Permutation.of_nodup_mem_iff contour.distinct
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) (fun index =>
      ⟨fun _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, fun _ => complete index⟩)
  obtain ⟨admitted, word⟩ := contour.original
  have wordCells : contour.word.map Sigma.fst = contour.order.map cellAt := by
    rw [word, OfFn.Basic.map_ofFn]
    calc
      _ = List.ofFn (cellAt ∘ (fun slot : Fin contour.order.length => contour.order.get slot)) :=
        OfFn.Basic.ofFn_congr (fun slot => Cycle.rowCell (bank.rowAt contour.order slot) (admitted slot))
      _ = (List.ofFn (fun slot : Fin contour.order.length => contour.order.get slot)).map cellAt :=
        OfFn.Basic.map_ofFn.symm
      _ = _ := congrArg (List.map cellAt) (OfFn.Basic.ofFn_getElem contour.order)
  have originalCells : indices.map cellAt = clip.unresolvedCells := by
    let readRow := fun index : Fin bank.rows.length => bank.rows.get index
    calc
      _ = List.ofFn (Sigma.fst ∘ readRow) :=
        OfFn.Basic.map_ofFn (function := fun index : Fin bank.rows.length => index) (transform := cellAt)
      _ = (List.ofFn readRow).map Sigma.fst := OfFn.Basic.map_ofFn.symm
      _ = bank.rows.map Sigma.fst := congrArg (List.map Sigma.fst) (OfFn.Basic.ofFn_getElem bank.rows)
      _ = _ := by
        rw [bank.rows_eq, ClipObservation.inspectPieces, Map.map_map]
        exact Map.map_id _
  rw [wordCells, ← originalCells]
  exact Permutation.map cellAt order

end OrderedContact

namespace Cycle

variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- The exact-key closed order uses the original contact-cell permutation. -/
public theorem word_cells_perm (complete : ∀ index : Fin bank.rows.length, index ∈ cycle.order) :
    (cycle.word.map Sigma.fst).Perm clip.unresolvedCells :=
  cycle.orderedContact.word_cells_perm complete

/-- Every original ambient level point belongs to a retained arc leaf when the finite support check passes.

The checked traversal uses every actual area contact index. Its stored
original occurrence function transports the ambient trim's existing
zero-coverage relation without constructing a second contour.
-/
public theorem liftedTrim_zero_covered (complete : ∀ index : Fin bank.rows.length, index ∈ cycle.order)
    {tag : Canonical} (inside : root.Contains tag)
    (zero : ambient.eval (ambientCoordinate (polynomialPosition height normal ⟨tag.re, tag.im⟩)) = 0) :
    ∃ arc ∈ cycle.word, arc.1.sample.box.Contains tag := by
  have originalZero := (ambientTrimPolynomial_eval height normal ambient tag).trans zero
  obtain ⟨cell, member, contained⟩ := clip.zero_covered inside originalZero
  let row : PieceRow (ambientTrimPolynomial height normal ambient) source depth :=
    ⟨cell, cell.inspectPiece depth⟩
  have originalRow : row ∈ bank.rows := by
    rw [bank.rows_eq, ClipObservation.inspectPieces]
    exact Map.mem_map.mpr ⟨cell, member, rfl⟩
  obtain ⟨index, indexBound, readRow⟩ := Membership.getElem_of_mem originalRow
  let index : Fin bank.rows.length := ⟨index, indexBound⟩
  obtain ⟨slot, slotBound, readIndex⟩ := Membership.getElem_of_mem (complete index)
  let slot : Fin cycle.order.length := ⟨slot, slotBound⟩
  have sameIndex : cycle.order.get slot = index := readIndex
  have sameRow : bank.rowAt cycle.order slot = row := by
    rw [PieceBank.rowAt, sameIndex]
    exact readRow
  obtain ⟨admitted, readback⟩ := cycle.word_rows
  let arc := (bank.rowAt cycle.order slot).piece (admitted slot)
  have inWord : arc ∈ cycle.word := by
    rw [readback]
    exact OfFn.Basic.mem_ofFn.mpr ⟨slot, rfl⟩
  have sameCell : arc.1 = cell := (rowCell (bank.rowAt cycle.order slot) (admitted slot)).trans
    (congrArg Sigma.fst sameRow)
  exact ⟨arc, inWord, sameCell.symm ▸ contained⟩

end Cycle

namespace Reading

variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {grid : Quadrature} {clockDepth rootDepth : Nat}
variable (saved : Reading cycle grid clockDepth rootDepth)

/-- Add the observed signed boundary to the certified interior area of the very same ambient trim. -/
public def areaAndBoundary : Option (Rational × Bounds) :=
  saved.result.map fun boundary =>
    (clip.interiorTotal + boundary.1, Interval.Arithmetic.add (areaEnclosure clip) boundary.2)

/-- A completed joint result pays the physical signed tag mask and any allowed original boundary value. -/
public theorem areaAndBoundary_contains {value : Rational} {boundary : Bounds}
    (actual : saved.result = some (value, boundary)) {reading : Rational} (paid : boundary.Contains reading) :
    let enclosure := Interval.Arithmetic.add (areaEnclosure clip) boundary
    saved.areaAndBoundary = some (clip.interiorTotal + value, enclosure) ∧
      enclosure.Contains (maskedArea height normal ambient original + reading) := by
  constructor
  · rw [areaAndBoundary, actual]
    rfl
  · exact add_contains _ _ (areaEnclosure_contains clip) paid

end Reading

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
