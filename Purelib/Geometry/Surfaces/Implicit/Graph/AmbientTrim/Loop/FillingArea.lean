module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Filling
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Area
-- Readback uses the strictly retained area account and the physical original tag predicate.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear

/-! # Exact original physical area in the order of one retained contact filling -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- Read the cached signed area of all actual retained kept chart occurrences. -/
public def keptArea : Rational :=
  (List.ofFn fun index : Fin clip.cells.length => (saved.leaves.get index).keptWeight).sum

/-- The kept charts preserve the exact strict original area account. -/
public theorem keptArea_eq_strictTotal : saved.keptArea = clip.strictTotal := by
  unfold keptArea ClipObservation.strictTotal
  apply congrArg List.sum
  have same := OfFn.Basic.ofFn_congr (fun index : Fin clip.cells.length =>
    (saved.leaves.get index).keptWeight_eq_strict)
  exact same.trans (OfFn.Basic.map_ofFn (transform := ClipCell.strictWeight)).symm |>.trans
    (congrArg (List.map ClipCell.strictWeight) (OfFn.Basic.ofFn_getElem clip.cells))

/-- Read one original signed area tag for every occurrence in the retained ordered contact cycle. -/
@[expose] public def contactArea (_saved : Filling cycle clockDepth rootDepth) : Rational :=
  (cycle.word.map fun arc => ClipCell.maskedWeight (ambientTrimPolynomial height normal ambient) arc.1.sample).sum

/-- A supported filling decomposes the independently observed original area without changing any tag.

The strict part uses the original kept leaf observations. The contact part
uses every original area-contact occurrence in the retained cycle order.
-/
public theorem maskedArea_eq_kept_add_contact (complete : ∀ index : Fin bank.rows.length, index ∈ cycle.order) :
    maskedArea height normal ambient original = saved.keptArea + saved.contactArea := by
  rw [saved.keptArea_eq_strictTotal]
  unfold maskedArea contactArea
  rw [ambientTrim_mask_eq, clip.originalMask_eq_strict_add_contact]
  apply congrArg (clip.strictTotal + ·)
  change (clip.unresolvedCells.map
    (fun cell => ClipCell.maskedWeight (ambientTrimPolynomial height normal ambient) cell.sample)).sum = _
  have retained := Rat.Linear.sum_permutation
    (fun cell : ClipCell (ambientTrimPolynomial height normal ambient) source =>
      ClipCell.maskedWeight (ambientTrimPolynomial height normal ambient) cell.sample) (cycle.word_cells_perm complete)
  rw [Map.map_map] at retained
  exact retained.symm

/-- The independently tagged local meshes use the same physical ambient predicate.

Each mesh refines the exact original leaf belonging to its occurrence.
The charge retains the original weight and its local signed source
discrepancy from the independent fine tags.
-/
public theorem refinedMask_sub_area_le
    (refinement : (cell : ClipCell (ambientTrimPolynomial height normal ambient) source) → Mesh cell.sample.box)
    (oscillation : ClipCell (ambientTrimPolynomial height normal ambient) source → Rational)
    (paid : ∀ cell ∈ clip.cells, ∀ point, cell.sample.box.Contains point →
      let level := ambientTrimPolynomial height normal ambient
      Fraction.abs ((if clipValue level point ≤ 0 then source point else 0) -
        (if clipValue level cell.sample.tag.point ≤ 0 then source cell.sample.tag.point else 0)) ≤ oscillation cell) :
    Fraction.abs (clip.refinedMask refinement - maskedArea height normal ambient original) ≤
      (clip.cells.map fun cell => cell.sample.weight * oscillation cell).sum := by
  unfold maskedArea
  rw [ambientTrim_mask_eq]
  exact clip.refinedMask_sub_original_le refinement oscillation paid

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
