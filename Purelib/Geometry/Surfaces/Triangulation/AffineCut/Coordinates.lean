module

public import Purelib.Geometry.Space.Face.Chart.Inverse
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Vector.Dependent
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Checked convex coordinates and their composition for spatial triangle cuts -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (lt_of_not_ge_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The three rational affine readings of the same weighted spatial triangle. -/
@[expose] public def trianglePosition (corners : Fin 3 → Vector3 Rational) (weights : Fin 3 → Rational) :
    Vector3 Rational :=
  let read := fun coordinate => sumFin (fun slot => weights slot * coordinate (corners slot))
  ⟨read Vector3.t, read Vector3.r, read Vector3.s⟩

/-- The original chart edge from corner zero to the selected corner. -/
@[expose] public def triangleEdge (corners : Fin 3 → Vector3 Rational) (slot : Fin 3) : Vector3 Rational :=
  Vector3.displacement (corners 0) (corners slot)

/-- Prepare the original triangle's Gram chart from its same two edges. -/
public def triangleChart (corners : Fin 3 → Vector3 Rational) :
    Chart.Preparation (triangleEdge corners 1) (triangleEdge corners 2) :=
  Chart.prepare (triangleEdge corners 1) (triangleEdge corners 2)

/-- Nonnegative normalized weights of an actual point on the indicated original triangle. -/
public abbrev Coordinates (corners : Fin 3 → Vector3 Rational) (point : Vector3 Rational) :=
  { weights : { family : Fin 3 → Rational // (∀ slot, 0 ≤ family slot) ∧ sumFin family = 1 } //
    trianglePosition corners weights.val = point }

/-- Three affine coefficients of a displacement from the first original triangle corner. -/
private def nativeWeights (parameter : Point Rational) : Fin 3 → Rational :=
  Fin.cases (1 - parameter.x - parameter.y) (Fin.cases parameter.x (fun _ => parameter.y))

/-- The three inverse chart coefficients sum to one. -/
private theorem nativeWeights_total (parameter : Point Rational) :
    sumFin (nativeWeights parameter) = 1 := by
  rw [sum_cyclic _ 0]
  change 1 - parameter.x - parameter.y + parameter.x + parameter.y = 1
  ring1

/-- The first coefficient is determined by the other two and the normalization condition. -/
private theorem leadingWeight {weights : Fin 3 → Rational} (total : sumFin weights = 1) :
    weights 0 = 1 - weights 1 - weights 2 := by
  have normalized : weights 0 + weights 1 + weights 2 = 1 := (sum_cyclic _ 0).symm.trans total
  calc
    _ = (weights 0 + weights 1 + weights 2) - weights 1 - weights 2 := by ring1
    _ = _ := by rw [normalized]

/-- A normalized weighted position is the translated two-edge Gram chart. -/
private theorem trianglePosition_chart (corners : Fin 3 → Vector3 Rational)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    trianglePosition corners weights = (corners 0).add
      (Chart.coordinates (triangleEdge corners 1) (triangleEdge corners 2) ⟨weights 1, weights 2⟩) := by
  have mix (read : Vector3 Rational → Rational) :
      sumFin (fun slot => weights slot * read (corners slot)) =
        read (corners 0) + (weights 1 * (read (corners 1) - read (corners 0)) +
          weights 2 * (read (corners 2) - read (corners 0))) := by
    rw [sum_cyclic _ 0, leadingWeight total]
    rw [show Corner.nextPosition 0 = 1 from rfl, show Corner.previousPosition 0 = 2 from rfl]
    ring1
  exact Vector3.ext (mix Vector3.t) (mix Vector3.r) (mix Vector3.s)

/-- An original affine combination has exactly its displayed two inverse chart coordinates. -/
private theorem inverseOfTrianglePosition (corners : Fin 3 → Vector3 Rational)
    (chart : Chart (triangleEdge corners 1) (triangleEdge corners 2))
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    chart.inverseCoordinates (Vector3.displacement (corners 0) (trianglePosition corners weights)) =
      ⟨weights 1, weights 2⟩ := by
  rw [trianglePosition_chart corners weights total]
  let slide := Chart.coordinates (triangleEdge corners 1) (triangleEdge corners 2) ⟨weights 1, weights 2⟩
  have translated : Vector3.displacement (corners 0) ((corners 0).add slide) = slide := by
    apply Vector3.ext <;> unfold Vector3.displacement Vector3.add <;> ring1
  rw [translated]
  exact chart.inverseCoordinates_coordinates ⟨weights 1, weights 2⟩

/-- Inverse weights agree slot by slot with any exact weight family normalized on the same triangle. -/
private theorem nativeWeights_inverse (corners : Fin 3 → Vector3 Rational)
    (chart : Chart (triangleEdge corners 1) (triangleEdge corners 2)) {point : Vector3 Rational}
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) (found : trianglePosition corners weights = point)
    (slot : Fin 3) :
    nativeWeights (chart.inverseCoordinates (Vector3.displacement (corners 0) point)) slot = weights slot := by
  have pointRead := congrArg
    (fun ambient => nativeWeights (chart.inverseCoordinates (Vector3.displacement (corners 0) ambient)) slot)
    found.symm
  refine pointRead.trans ?_
  rw [inverseOfTrianglePosition corners chart weights total]
  have casesSlot : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide +kernel
  rcases casesSlot slot with rfl | rfl | rfl
  · exact (leadingWeight total).symm
  · rfl
  · rfl

/-- Normalized weights in a nonsingular triangle are unique at each exact represented point. -/
public theorem trianglePosition_weight_eq {corners : Fin 3 → Vector3 Rational}
    (chart : Chart (triangleEdge corners 1) (triangleEdge corners 2))
    {first last : Fin 3 → Rational} (firstTotal : sumFin first = 1) (lastTotal : sumFin last = 1)
    (same : trianglePosition corners first = trianglePosition corners last) (slot : Fin 3) :
    first slot = last slot :=
  (nativeWeights_inverse corners chart first firstTotal same slot).symm.trans
    (nativeWeights_inverse corners chart last lastTotal rfl slot)

/-- The edge between two normalized positions reads the differences of their two chart weights. -/
public theorem trianglePosition_displacement (corners : Fin 3 → Vector3 Rational)
    (first last : Fin 3 → Rational) (firstTotal : sumFin first = 1) (lastTotal : sumFin last = 1) :
    Vector3.displacement (trianglePosition corners first) (trianglePosition corners last) =
      Chart.coordinates (triangleEdge corners 1) (triangleEdge corners 2)
        ⟨last 1 - first 1, last 2 - first 2⟩ := by
  rw [trianglePosition_chart corners first firstTotal, trianglePosition_chart corners last lastTotal]
  apply Vector3.ext <;> dsimp only [Vector3.displacement, Chart.coordinates, Vector3.add, Vector3.scale] <;> ring1

/-- An exact parent point necessarily passes both tests with its cached inverse coordinates. -/
private theorem inverseWeights_fit (corners : Fin 3 → Vector3 Rational)
    (chart : Chart (triangleEdge corners 1) (triangleEdge corners 2))
    (actual : Vector3 Rational) (native : Point Rational)
    (original : native = chart.inverseCoordinates (Vector3.displacement (corners 0) actual))
    (found : Coordinates corners actual) :
    (∀ index, 0 ≤ nativeWeights native index) ∧ trianglePosition corners (nativeWeights native) = actual := by
  have same (index : Fin 3) : nativeWeights native index = found.val.val index :=
    (congrArg (fun parameter => nativeWeights parameter index) original).trans
      (nativeWeights_inverse corners chart found.val.val found.val.property.2 found.property index)
  refine ⟨fun index => (same index).symm ▸ found.val.property.1 index, ?_⟩
  have agrees (read : Vector3 Rational → Rational) :=
    sumFin_congr (fun index => congrArg (fun weight => weight * read (corners index)) (same index))
  exact (Vector3.ext (agrees Vector3.t) (agrees Vector3.r) (agrees Vector3.s)).trans found.property

/-- Normalized, possibly signed coefficients reading an exact point in the original triangle's affine plane. -/
public abbrev AffineCoordinates (corners : Fin 3 → Vector3 Rational) (point : Vector3 Rational) :=
  { weights : { family : Fin 3 → Rational // sumFin family = 1 } // trianglePosition corners weights.val = point }

set_option genInjectivity false in
/-- Exact signed coordinate inspection in an original nonsingular spatial triangle. -/
public inductive CoordinateInspection (parent : Fin 3 → Vector3 Rational) (point : Vector3 Rational) where
  /-- The point has no normalized affine representation in the original face plane. -/
  | offPlane (failure : AffineCoordinates parent point → False)
  /-- The negative affine weight identifies the opposite original edge and excludes any convex representation. -/
  | outside (row : AffineCoordinates parent point) (facet : Fin 3) (negative : row.val.val facet < 0)
      (failure : Coordinates parent point → False)
  /-- The exact affine row lies in the closed original triangle. -/
  | located (row : Coordinates parent point)

/-- Invert the same cached Gram chart and retain the actual failed original weight if one is negative.

The inverse weights are computed once. If they read the point, their
first negative term identifies its actual original opposite edge.
-/
public def inspectCoordinates (parent : Fin 3 → Vector3 Rational)
    (chart : Chart (triangleEdge parent 1) (triangleEdge parent 2)) (point : Vector3 Rational) :
    CoordinateInspection parent point := by
  let native := chart.inverseCoordinates (Vector3.displacement (parent 0) point)
  let weights := nativeWeights native
  have total := nativeWeights_total native
  if placed : trianglePosition parent weights = point then
    match Check.check (fun facet => 0 ≤ weights facet) with
    | .valid nonnegative => exact .located ⟨⟨weights, nonnegative, total⟩, placed⟩
    | .invalid facet failed =>
      refine .outside ⟨⟨weights, total⟩, placed⟩ facet (lt_of_not_ge_direct failed) (fun given => failed ?_)
      change 0 ≤ nativeWeights (chart.inverseCoordinates (Vector3.displacement (parent 0) point)) facet
      rw [nativeWeights_inverse parent chart given.val.val given.val.property.2 given.property facet]
      exact given.val.property.1 facet
  else
    refine .offPlane (fun given => placed ?_)
    let agrees (axis : Vector3 Rational → Rational) :=
      sumFin_congr (fun facet => congrArg (fun weight => weight * axis (parent facet))
        (nativeWeights_inverse parent chart given.val.val given.val.property given.property facet))
    exact (Vector3.ext (agrees Vector3.t) (agrees Vector3.r) (agrees Vector3.s)).trans given.property

namespace CoordinateInspection

/-- The signed inverse coordinates admit an original convex row. -/
@[expose] public def Located {parent : Fin 3 → Vector3 Rational} {point : Vector3 Rational} :
    CoordinateInspection parent point → Prop
  | .located _ => True
  | _ => False

/-- Decide availability from the original checked row tag without re-running the inverse. -/
public instance {parent : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (test : CoordinateInspection parent point) : Decidable (Located test) := by
  cases test <;> unfold Located <;> infer_instance

/-- Read the exact original convex coordinates from the retained successful test. -/
public def get {parent : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (test : CoordinateInspection parent point) (located : Located test) : Coordinates parent point := by
  cases test with
  | offPlane _ | outside _ _ _ _ => exact located.elim
  | located row => exact row

end CoordinateInspection

set_option genInjectivity false in
/-- Check the actual child corners against the original spatial triangle containing them. -/
public inductive ChildCoordinates (parent corners : Fin 3 → Vector3 Rational) where
  /-- The original parent has zero cross product, so its two-coordinate chart is singular. -/
  | degenerate (zero : Vector3.cross (triangleEdge parent 1) (triangleEdge parent 2) = ⟨0, 0, 0⟩)
  /-- The indicated original child corner has no convex coordinates in its parent. -/
  | outside (slot : Fin 3) (failure : Coordinates parent (corners slot) → False)
  /-- All child corners retain their own original coefficient rows and exact readbacks. -/
  | located (row : (slot : Fin 3) → Coordinates parent (corners slot))

/-- A materialized spatial corner family reads the original weighted position. -/
public theorem trianglePosition_congr {first last : Fin 3 → Vector3 Rational} (weights : Fin 3 → Rational)
    (same : ∀ slot, first slot = last slot) :
    trianglePosition first weights = trianglePosition last weights := by
  have coordinate (select : Vector3 Rational → Rational) :
      (sumFin fun slot => weights slot * select (first slot)) =
        sumFin fun slot => weights slot * select (last slot) :=
    sumFin_congr fun slot => congrArg (fun point => weights slot * select point) (same slot)
  exact Vector3.ext (coordinate Vector3.t) (coordinate Vector3.r) (coordinate Vector3.s)

/-- Transporting the exact original chart to the same cached two edges keeps its inverse readback. -/
private theorem inverseCoordinates_transport {first second savedFirst savedSecond : Vector3 Rational}
    (chart : Chart first second) (first_eq : savedFirst = first) (second_eq : savedSecond = second)
    (point : Vector3 Rational) :
    (show Chart savedFirst savedSecond from first_eq.symm ▸ second_eq.symm ▸ chart).inverseCoordinates point =
      chart.inverseCoordinates point := by
  cases first_eq
  cases second_eq
  rfl

/-- Check the exact child corners using a previously computed chart of its original parent.

The six original spatial corner positions and the two parent edges are
each read once. The inverse rows and checked position equalities thus
reuse the identical corner positions in the three original tests.
-/
public def checkChildCoordinates (parent corners : Fin 3 → Vector3 Rational)
    (preparation : Chart.Preparation (triangleEdge parent 1) (triangleEdge parent 2)) :
    ChildCoordinates parent corners := by
  match preparation with
  | .degenerate zero => exact .degenerate zero
  | .regular chart =>
    let source := DependentVector.ofFn parent
    let target := DependentVector.ofFn corners
    have readParent (slot : Fin 3) : source.get slot = parent slot := DependentVector.ofFn_get parent slot
    have readChild (slot : Fin 3) : target.get slot = corners slot := DependentVector.ofFn_get corners slot
    let first := triangleEdge source.get 1
    let second := triangleEdge source.get 2
    have edge_eq (slot : Fin 3) : triangleEdge source.get slot = triangleEdge parent slot := by
      unfold triangleEdge
      rw [readParent 0, readParent slot]
    have first_eq : first = triangleEdge parent 1 := edge_eq 1
    have second_eq : second = triangleEdge parent 2 := edge_eq 2
    let cachedChart : Chart first second := first_eq.symm ▸ second_eq.symm ▸ chart
    let native := fun slot => cachedChart.inverseCoordinates (Vector3.displacement (source.get 0) (target.get slot))
    let projected : DependentVector (fun _ : Fin 3 => Point Rational) := DependentVector.ofFn native
    let coefficients := fun slot => nativeWeights (projected.get slot)
    have reads (slot : Fin 3) : projected.get slot =
        chart.inverseCoordinates (Vector3.displacement (parent 0) (corners slot)) := by
      refine (DependentVector.ofFn_get native slot).trans ?_
      change cachedChart.inverseCoordinates (Vector3.displacement (source.get 0) (target.get slot)) = _
      rw [readParent 0, readChild slot]
      exact inverseCoordinates_transport chart first_eq second_eq _
    let test := fun slot => (∀ index, 0 ≤ coefficients slot index) ∧
      trianglePosition source.get (coefficients slot) = target.get slot
    letI deciders : DecidablePred test := fun slot => by
      unfold test
      infer_instance
    match Check.check test with
    | .valid success =>
      exact .located (fun slot => ⟨⟨coefficients slot, (success slot).1, nativeWeights_total (projected.get slot)⟩,
        (trianglePosition_congr (coefficients slot) readParent).symm.trans
          ((success slot).2.trans (readChild slot))⟩)
    | .invalid slot failure =>
      exact .outside slot (fun found => by
        obtain ⟨positive, read⟩ :=
          inverseWeights_fit parent chart (corners slot) (projected.get slot) (reads slot) found
        exact failure ⟨positive, (trianglePosition_congr (coefficients slot) readParent).trans
          (read.trans (readChild slot).symm)⟩)

/-- Read an existing spatial corner with its exact selector weights in the original triangle. -/
public def Coordinates.atCorner (corners : Fin 3 → Vector3 Rational) (slot : Fin 3) :
    Coordinates corners (corners slot) := by
  let weights : Fin 3 → Rational := fun index => if index = slot then 1 else 0
  have nonnegative (index : Fin 3) : 0 ≤ weights index := by
    unfold weights
    by_cases same : index = slot
    · rw [ite_eq_left same]
      decide +kernel
    · rw [ite_eq_right same]
  refine ⟨⟨weights, nonnegative, sumFin_ite_eq slot (fun _ => 1)⟩, ?_⟩
  have reading (read : Vector3 Rational → Rational) :
      sumFin (fun index => weights index * read (corners index)) = read (corners slot) := by
    refine (sumFin_congr (fun index => ?_)).trans (sumFin_ite_eq slot (fun index => read (corners index)))
    unfold weights
    by_cases same : index = slot
    · rw [ite_eq_left same, ite_eq_left same, one_mul]
    · rw [ite_eq_right same, ite_eq_right same, zero_mul]
  exact Vector3.ext (reading Vector3.t) (reading Vector3.r) (reading Vector3.s)

/-- Materialize the three exact coordinate weights so later compositions share the same scalar reads. -/
public def Coordinates.materialize {corners : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (original : Coordinates corners point) : Coordinates corners point := by
  let entries : DependentVector (fun _ : Fin 3 => Rational) := DependentVector.ofFn original.val.val
  let weights := entries.get
  have exactWeights (slot : Fin 3) : weights slot = original.val.val slot :=
    DependentVector.ofFn_get original.val.val slot
  let nonnegative := fun slot => (original.val.property.1 slot).trans_eq (exactWeights slot).symm
  have total := (sumFin_congr exactWeights).trans original.val.property.2
  have reads (coordinate : Vector3 Rational → Rational) :=
    sumFin_congr (fun slot => congrArg (fun value => value * coordinate (corners slot)) (exactWeights slot))
  exact ⟨⟨weights, nonnegative, total⟩, (Vector3.ext (reads Vector3.t) (reads Vector3.r) (reads Vector3.s)).trans
    original.property⟩

/-- Materializing the original coordinate family keeps each exact original weight. -/
public theorem Coordinates.materialize_weight {corners : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (original : Coordinates corners point) (slot : Fin 3) :
    original.materialize.val.val slot = original.val.val slot :=
  DependentVector.ofFn_get original.val.val slot

/-- Compose the exact intermediate corner weights with the new point's coordinates in that triangle.

The same intermediate corner index is summed in both arrays. The result
retains nonnegative weights summing to one and exactly recovers the
same physical point in the original source triangle.
-/
public def Coordinates.compose {source middle : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (first : (slot : Fin 3) → Coordinates source (middle slot)) (last : Coordinates middle point) :
    Coordinates source point := by
  let second := last.val.val
  let coefficients := fun original => sumFin (fun mid => second mid * (first mid).val.val original)
  have nonnegative (original : Fin 3) : 0 ≤ coefficients original :=
    weight_sum_nonnegative _ (fun mid => Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct
      (last.val.property.1 mid) ((first mid).val.property.1 original))
  have total : sumFin coefficients = 1 := by
    unfold coefficients
    rw [sumFin_swap]
    calc
      _ = sumFin second := by
        apply sumFin_congr
        intro mid
        rw [sumFin_mul_left, (first mid).val.property.2, mul_one]
      _ = 1 := last.val.property.2
  have reading (read : Vector3 Rational → Rational)
      (select : ∀ corners weights, read (trianglePosition corners weights) =
        sumFin (fun slot => weights slot * read (corners slot))) :
      read (trianglePosition source coefficients) = read (trianglePosition middle second) := by
    rw [select, select]
    calc
      _ = sumFin (fun original => sumFin (fun mid =>
          second mid * ((first mid).val.val original * read (source original)))) := by
        apply sumFin_congr
        intro original
        unfold coefficients
        rw [← sumFin_mul_right]
        exact sumFin_congr (fun mid => mul_assoc _ _ _)
      _ = sumFin (fun mid => sumFin (fun original =>
          second mid * ((first mid).val.val original * read (source original)))) :=
        sumFin_swap _
      _ = _ := by
        apply sumFin_congr
        intro mid
        rw [sumFin_mul_left, ← select, (first mid).property]
  exact ⟨⟨coefficients, nonnegative, total⟩,
    (Vector3.ext (reading Vector3.t (fun _ _ => rfl)) (reading Vector3.r (fun _ _ => rfl))
      (reading Vector3.s (fun _ _ => rfl))).trans last.property⟩

/-- Each composed weight reads the same ordered finite combination through the actual intermediate corners. -/
public theorem Coordinates.compose_weight {source middle : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (first : (slot : Fin 3) → Coordinates source (middle slot)) (last : Coordinates middle point) (original : Fin 3) :
    (compose first last).val.val original =
      sumFin (fun mid => last.val.val mid * (first mid).val.val original) := (rfl)

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
