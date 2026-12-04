module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Word
import Purelib.Data.Fin.Check
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation

/-! # Geometric coverage of original trimmed graph area cells by the retained boundary charts -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth count : Nat}
variable {mesh : Mesh patch.parameterBox}

/-- Decide literal spatial containment by the three original interval tests. -/
private def spatialRefines (inner outer : Box) : Decidable (inner.Refines outer) :=
  inferInstanceAs (Decidable (∀ axis : Fin 3, (inner.axis axis).Refines (outer.axis axis)))

/-- A boundary chart belongs to the original graph and uses the same physical normal coordinate. -/
@[expose] public def ChartWithin (ambient : Box) (normal : Fin 3) (arc : ChartArc equation trim) : Prop :=
  arc.normal = normal ∧ arc.box.Refines ambient

set_option genInjectivity false in
/-- The original signed trim range excludes zero, or the whole original prism must be covered.

A one-sided area mask may include zero. Boundary exclusion requires a
strict sign, retaining such a cell in the chart search when necessary.
-/
public inductive CellCover (bank : Fin count → ChartArc equation trim)
    (cell : AreaLeaf patch trim jet grid depth) where
  /-- The stored whole-cell trim interval has a strict sign. -/
  | clear (strict : StrictSign cell.trimRange.range)
  /-- This original chart box encloses the exact retained area prism. -/
  | covered (index : Fin count) (inside : cell.height.region.Refines (bank index).box)
  /-- The trim interval allows zero and no original chart box encloses this prism. -/
  | uncovered (possible : cell.trimRange.range.Contains 0)
      (missing : ∀ index, ¬ cell.height.region.Refines (bank index).box)

namespace CellCover

variable {bank : Fin count → ChartArc equation trim} {cell : AreaLeaf patch trim jet grid depth}

/-- A resolved cell has a strict exclusion or a concrete original chart. -/
@[expose] public def Resolved : CellCover bank cell → Prop
  | .clear _ | .covered _ _ => True
  | .uncovered _ _ => False

/-- Decide whether the already checked original cell has a usable receipt. -/
public instance (saved : CellCover bank cell) : Decidable saved.Resolved :=
  match saved with
  | .clear _ | .covered _ _ => isTrue True.intro
  | .uncovered _ _ => isFalse (fun impossible => impossible)

/-- Use the exact cached trim range first, then search the original chart boxes in order. -/
public def inspect (bank : Fin count → ChartArc equation trim) (cell : AreaLeaf patch trim jet grid depth) :
    CellCover bank cell :=
  match StrictSign.check cell.trimRange.range with
  | .signed sign => .clear sign
  | .possible possible =>
    letI (index : Fin count) := spatialRefines cell.height.region (bank index).box
    match Check.check (fun index => ¬ cell.height.region.Refines (bank index).box) with
    | .valid all => .uncovered possible all
    | .invalid index rejected => .covered index (by
      cases spatialRefines cell.height.region (bank index).box with
      | isTrue inside => exact inside
      | isFalse outside => exact (rejected outside).elim)

/-- A joint zero in a resolved prism belongs to its original selected chart. -/
public theorem contains (saved : CellCover bank cell) (resolved : saved.Resolved)
    {point : Fin 3 → Rational} (inside : cell.height.region.Contains point) (zero : trim.eval point = 0) :
    ∃ index, (bank index).box.Contains point := by
  cases saved with
  | clear sign => exact (cell.trimRange.eval_ne_zero sign inside zero).elim
  | covered index refinement => exact ⟨index, refinement.contains inside⟩
  | uncovered _ _ => exact resolved.elim

end CellCover

/-- The complete row word is indexed by the exact original signed area receipts. -/
public abbrev CoverRows (area : AreaReading patch trim jet grid depth mesh)
    (bank : Fin count → ChartArc equation trim) :=
  DependentVector fun index : Fin area.cells.length => CellCover bank (area.cells.get index).item

set_option genInjectivity false in
/-- Every relevant area prism is covered by a chart of the actual original bank. -/
public structure AreaCover (area : AreaReading patch trim jet grid depth mesh)
    (bank : Fin count → ChartArc equation trim) where
  /-- Every boundary chart refines the same original ambient chart and uses its own normal. -/
  charts : ∀ index, ChartWithin ambient normal (bank index)
  /-- The actual completed checking receipts at the original area cell indices. -/
  rows : CoverRows area bank
  /-- Each original row either excludes the trim boundary or supplies its actual chart. -/
  resolved : ∀ index, (rows.get index).Resolved

set_option genInjectivity false in
/-- Bounded coverage retains the original failed chart or cell occurrence. -/
public inductive AreaCoverOutcome (area : AreaReading patch trim jet grid depth mesh)
    (bank : Fin count → ChartArc equation trim) where
  /-- This exact original chart has the wrong normal or does not refine the ambient chart. -/
  | chartOutside (index : Fin count) (failed : ¬ ChartWithin ambient normal (bank index))
  /-- The actual original area cell is unresolved and the attempted row bank is retained. -/
  | uncovered (charts : ∀ index, ChartWithin ambient normal (bank index))
      (rows : CoverRows area bank) (index : Fin area.cells.length) (failed : ¬ (rows.get index).Resolved)
  /-- The actual retained meshes have complete geometric support for the original trim. -/
  | ready (cover : AreaCover area bank)

/-- Check original chart nesting, then consume the complete original area cell word. -/
public def inspectAreaCover (area : AreaReading patch trim jet grid depth mesh)
    (bank : Fin count → ChartArc equation trim) : AreaCoverOutcome area bank :=
  letI (index : Fin count) : Decidable (ChartWithin ambient normal (bank index)) :=
    letI := spatialRefines (bank index).box ambient
    inferInstanceAs (Decidable ((bank index).normal = normal ∧ (bank index).box.Refines ambient))
  match Check.check (fun index => ChartWithin ambient normal (bank index)) with
  | .invalid index failed => .chartOutside index failed
  | .valid charts =>
    let rows : CoverRows area bank := DependentVector.ofFn fun index =>
      CellCover.inspect bank (area.cells.get index).item
    match Check.check (fun index => (rows.get index).Resolved) with
    | .invalid index failed => .uncovered charts rows index failed
    | .valid complete => .ready ⟨charts, rows, complete⟩

namespace AreaCover

variable {area : AreaReading patch trim jet grid depth mesh} {bank : Fin count → ChartArc equation trim}

/-- The original ordered area cells cover every point under the projected ambient chart. -/
private theorem coveringCell (area : AreaReading patch trim jet grid depth mesh)
    {point : Fin 3 → Rational} (inside : ambient.Contains point) :
    ∃ index : Fin area.cells.length,
      (area.cells.get index).item.cell.Contains ⟨(patch.project point).x, (patch.project point).y⟩ := by
  let parameter := patch.project point
  let tag := Purelib.Data.Gaussian.Basic.Canonical.mk parameter.x parameter.y
  let source := fun tag => maskedValue trim jet normal grid (patch.taggedLift depth tag)
  have rootInside : patch.parameterBox.Contains tag :=
    (patch.parameterBox_contains tag).mpr (patch.project_inside inside)
  obtain ⟨sample, member, contained⟩ := mesh.coveringSample source rootInside
  have represented : (⟨sample.box, sample.tag⟩ : (box : Rectangle) × Tagged box) ∈
      area.cells.map (fun row => ⟨row.item.cell, row.item.tag⟩) := by
    rw [area.geometry source]
    exact Map.mem_map.mpr ⟨sample, member, rfl⟩
  obtain ⟨row, present, same⟩ := Map.mem_map.mp represented
  obtain ⟨index, bound, atIndex⟩ := Membership.getElem_of_mem present
  refine ⟨⟨index, bound⟩, ?_⟩
  change area.cells[index].item.cell.Contains tag
  have sameBox : row.item.cell = sample.box := congrArg Sigma.fst same
  rw [atIndex, sameBox]
  exact contained

/-- Every original joint zero over the mesh belongs to one actual retained boundary chart.

The projected cut tree first locates an original area cell. Its retained
graph bracket covers the original zero, so the nominal sign and chart
checks apply on that cell's exact physical prism.
-/
public theorem joint_covered (cover : AreaCover area bank) {point : Fin 3 → Rational}
    (inside : ambient.Contains point) (onGraph : equation.eval point = 0) (onTrim : trim.eval point = 0) :
    ∃ index : Fin count, (bank index).box.Contains point := by
  obtain ⟨index, projected⟩ := coveringCell area inside
  let cell := (area.cells.get index).item
  have inPrism : cell.height.region.Contains point := cell.height.root_inside inside onGraph projected
  exact (cover.rows.get index).contains (cover.resolved index) inPrism onTrim

/-- The original chart union detects precisely the graph/trim zeros in the original ambient chart. -/
public theorem joint_iff (cover : AreaCover area bank) {point : Fin 3 → Rational} :
    (ambient.Contains point ∧ equation.eval point = 0 ∧ trim.eval point = 0) ↔
    ∃ index : Fin count, (bank index).box.Contains point ∧ equation.eval point = 0 ∧ trim.eval point = 0 := by
  constructor
  · intro original
    obtain ⟨index, contained⟩ := cover.joint_covered original.1 original.2.1 original.2.2
    exact ⟨index, contained, original.2⟩
  · intro ⟨index, contained, zero⟩
    exact ⟨(cover.charts index).2.contains contained, zero⟩

end AreaCover

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
