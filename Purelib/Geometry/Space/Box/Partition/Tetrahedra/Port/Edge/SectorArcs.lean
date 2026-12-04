module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge.SectorCycle
import Purelib.Data.List.Sort.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact placement and order of original affine arcs at a tetrahedral edge -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Edge (Transverse)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron.CommonFace (PortCheck PortMatch checkPorts)

variable {box : Box} {partition : Partition box}

set_option genInjectivity false in
/-- An original directed affine arc starts or ends at a retained port.

Both points lie on the same actual sampled section and the same affine
seam in the original tetrahedron. The port retains which end is directed
out of the strip; the other point gives the ray from the port into the arc.
-/
public structure Arc (partition : Partition box) (values : Index partition → Fin 4 → Rational) where
  /-- The original cell and directed endpoint. -/
  endpoint : PortOccurrence partition
  /-- Another original point on the same affine arc. -/
  sample : Barycentric
  /-- The original local seam values. -/
  seam : Fin 4 → Rational
  /-- The original endpoint lies on the sampled affine section and seam. -/
  endpointOn : endpoint.port.point.affine (values endpoint.cell) = 0 ∧ endpoint.port.point.affine seam = 0
  /-- The other original point lies on the same sampled section and seam. -/
  sampleOn : sample.affine (values endpoint.cell) = 0 ∧ sample.affine seam = 0

namespace Arc

variable {values : Index partition → Fin 4 → Rational}

/-- The actual displacement from the directed endpoint into this arc, in the original transverse chart. -/
public def ray (arc : Arc partition values) {edge} (chart : Transverse edge) : Pair Rational 1 :=
  let original := vertices partition arc.endpoint.cell
  let anchor := arc.endpoint.port.point.position original
  chart.project (anchor.displacement (arc.sample.position original))

/-- The rational signed cross product of two unnormalized transverse rays. -/
@[expose] public def cross (first last : Pair Rational 1) : Rational :=
  first.re * last.im - first.im * last.re

end Arc

namespace EdgeSupport.Sector

variable {original : PortOccurrence partition} {labels : Index partition → Fin 4 → Bool}
  {support : EdgeSupport original labels} {faces : CheckedFaces partition} {chart : Transverse support.edge}
  {values : Index partition → Fin 4 → Rational} {cell : Index partition}

/-- The departing ray lies in the closed sector and reads both actual flank weights.

The two signed crosses select the side of each retained facet. A zero
cross is admitted on that facet only when the opposite original flank
has zero weight. At least one strict inequality excludes a zero ray.
-/
@[expose] public def Fits (sector : Sector support faces chart cell) (arc : Arc partition values)
    (ray : Pair Rational 1) :
    Prop :=
  let entry := Arc.cross (sector.original.ray chart sector.flipped false) ray
  let exit := Arc.cross ray (sector.original.ray chart sector.flipped true)
  0 ≤ entry ∧ 0 ≤ exit ∧ (0 < entry ∨ 0 < exit) ∧
    (entry = 0 ↔ arc.sample.weight (sector.flank true) = 0) ∧
    (exit = 0 ↔ arc.sample.weight (sector.flank false) = 0)

/-- Decide the original sector inequalities and exact facet-weight readbacks. -/
public instance (sector : Sector support faces chart cell) (arc : Arc partition values)
    (ray : Pair Rational 1) :
    Decidable (sector.Fits arc ray) := by
  unfold Fits
  infer_instance

set_option genInjectivity false in
/-- A seated arc retains both the actual original anchor and its geometric sector placement. -/
public structure Seated (sector : Sector support faces chart cell) (arc : Arc partition values) where
  /-- The original arc comes from this exact original tetrahedron. -/
  own : arc.endpoint.cell = cell
  /-- The original arc endpoint has exactly the same signed weight support as the edge anchor. -/
  anchor : PortMatch (faces original.cell arc.endpoint.cell) original.port.point arc.endpoint.port.point
    (labels original.cell) (labels arc.endpoint.cell)
  /-- Cache the actual projected ray. -/
  ray : Pair Rational 1
  /-- The cached ray is the projection of the actual original arc displacement. -/
  ray_eq : ray = arc.ray chart
  /-- The departing ray has the original sector's exact transverse and facet placement. -/
  fits : sector.Fits arc ray

/-- A seated original arc reads the same ambient signed edge point at its actual original endpoint. -/
public theorem Seated.endpoint_eq {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) :
    original.port.point.position (vertices partition original.cell) =
      arc.endpoint.port.point.position (vertices partition arc.endpoint.cell) :=
  saved.anchor.position_eq

/-- An arc on the entry facet has zero original weight at the exit flank. -/
public theorem Seated.entryFacet {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) :
    Arc.cross (sector.original.ray chart sector.flipped false) saved.ray = 0 ↔
      arc.sample.weight (sector.flank true) = 0 :=
  saved.fits.2.2.2.1

/-- An arc on the exit facet has zero original weight at the entry flank. -/
public theorem Seated.exitFacet {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) :
    Arc.cross saved.ray (sector.original.ray chart sector.flipped true) = 0 ↔
      arc.sample.weight (sector.flank false) = 0 :=
  saved.fits.2.2.2.2

/-- A seated original arc has a nonzero departing ray. -/
public theorem Seated.nonzero {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) : saved.ray ≠ 0 := by
  intro zero
  have entered : Arc.cross (sector.original.ray chart sector.flipped false) saved.ray = 0 := by
    rw [zero]
    change _ * 0 - _ * 0 = 0
    rw [mul_zero, mul_zero, sub_self]
  have left : Arc.cross saved.ray (sector.original.ray chart sector.flipped true) = 0 := by
    rw [zero]
    change 0 * _ - 0 * _ = 0
    rw [zero_mul, zero_mul, sub_self]
  rcases saved.fits.2.2.1 with positive | positive
  · exact positive.ne' entered
  · exact positive.ne' left

/-- The normalized direction is the original departing ray up to a positive rational factor. -/
public def Seated.direction {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) : Direction 1 :=
  Direction.ofPair saved.ray saved.nonzero

/-- A linear scalar reading positive throughout the nonzero closed sector. -/
private def margin (sector : Sector support faces chart cell) (ray : Pair Rational 1) : Rational :=
  Arc.cross (sector.original.ray chart sector.flipped false) ray +
    Arc.cross ray (sector.original.ray chart sector.flipped true)

/-- A placed departing ray has at least one positive side reading. -/
private theorem margin_pos {sector : Sector support faces chart cell} {arc : Arc partition values}
    (saved : sector.Seated arc) : 0 < margin sector saved.ray := by
  have ⟨entry, exit, one, _⟩ := saved.fits
  rcases one with left | right
  · exact Arithmetic.add_pos_of_pos_of_nonneg_direct left exit
  · exact Arithmetic.add_pos_of_nonneg_of_pos_direct entry right

/-- Collinearity within one actual sector means equality of normalized positive directions.

The sum of the two oriented side readings is positive on both
departing rays. Using those scalars to compare collinear rays rules
out a reversal without an inverse trigonometric operation.
-/
public theorem Seated.direction_eq_of_cross_zero {sector : Sector support faces chart cell}
    {first last : Arc partition values} (before : sector.Seated first) (after : sector.Seated last)
    (zero : Arc.cross before.ray after.ray = 0) : before.direction = after.direction := by
  let entry := sector.original.ray chart sector.flipped false
  let exit := sector.original.ray chart sector.flipped true
  have scaled : Pair.scale (margin sector before.ray) after.ray =
      Pair.scale (margin sector after.ray) before.ray := by
    apply Pair.ext
    · change margin sector before.ray * after.ray.re = margin sector after.ray * before.ray.re
      calc
        _ = margin sector after.ray * before.ray.re - (entry.re - exit.re) * Arc.cross before.ray after.ray := by
          unfold margin Arc.cross entry exit
          ring1
        _ = _ := by rw [zero]; ring1
    · change margin sector before.ray * after.ray.im = margin sector after.ray * before.ray.im
      calc
        _ = margin sector after.ray * before.ray.im - (entry.im - exit.im) * Arc.cross before.ray after.ray := by
          unfold margin Arc.cross entry exit
          ring1
        _ = _ := by rw [zero]; ring1
  have first := Direction.ofPair_scale _ (margin_pos after) before.ray before.nonzero
  have last := Direction.ofPair_scale _ (margin_pos before) after.ray after.nonzero
  have same := Direction.ofPair_congr
    (Direction.scale_nonzero _ (margin_pos before) after.ray after.nonzero)
    (Direction.scale_nonzero _ (margin_pos after) before.ray before.nonzero) scaled
  exact first.symm.trans (same.symm.trans last)

set_option genInjectivity false in
/-- The exact location or obstruction for one original arc occurrence in one verified sector. -/
public inductive ArcCheck (sector : Sector support faces chart cell) (arc : Arc partition values) where
  /-- The arc belongs to a different original cell. -/
  | otherCell (different : arc.endpoint.cell ≠ cell)
  /-- The original actual common-face check supplies a failed endpoint condition. -/
  | wrongEndpoint (attempt : PortCheck (faces original.cell arc.endpoint.cell) original.port.point
      arc.endpoint.port.point (labels original.cell) (labels arc.endpoint.cell))
      (reads : attempt = checkPorts (faces original.cell arc.endpoint.cell) original.port.point
        arc.endpoint.port.point (labels original.cell) (labels arc.endpoint.cell))
      (failed : ¬ PortMatch (faces original.cell arc.endpoint.cell) original.port.point
        arc.endpoint.port.point (labels original.cell) (labels arc.endpoint.cell))
  /-- The exact departing ray and flank data fail this original sector placement. -/
  | outside (ray : Pair Rational 1) (reads : ray = arc.ray chart) (notFit : ¬ sector.Fits arc ray)
  /-- The arc leaves the actual edge through the displayed original sector. -/
  | seated (receipt : sector.Seated arc)

/-- Place an actual original arc at a sector using the original cell, anchor, and halfspace data. -/
public def inspectArc (sector : Sector support faces chart cell) (arc : Arc partition values) :
    sector.ArcCheck arc := by
  if own : arc.endpoint.cell = cell then
    let face := faces original.cell arc.endpoint.cell
    match reads : checkPorts face original.port.point arc.endpoint.port.point
        (labels original.cell) (labels arc.endpoint.cell) with
    | .offFirst index outside active =>
      exact .wrongEndpoint (.offFirst index outside active) reads.symm
        (fun accepted => active (accepted.support index outside))
    | .offLast index outside active =>
      exact .wrongEndpoint (.offLast index outside active) reads.symm (fun accepted =>
        active ((accepted.weights index).symm.trans (accepted.support index outside)))
    | .unequalWeights index different =>
      exact .wrongEndpoint (.unequalWeights index different) reads.symm
        (fun accepted => different (accepted.weights index))
    | .unequalLabels index active different =>
      exact .wrongEndpoint (.unequalLabels index active different) reads.symm
        (fun accepted => different (accepted.labels index active))
    | .paired matched =>
      let ray := arc.ray chart
      if placed : sector.Fits arc ray then exact .seated ⟨own, matched, ray, rfl, placed⟩
      else exact .outside ray rfl placed
  else exact .otherCell own

set_option genInjectivity false in
/-- A sector reads each submitted original arc once and retains the result at its exact input index. -/
public structure ArcBank (sector : Sector support faces chart cell) (arcs : List (Arc partition values)) where
  /-- One placement inspection for every original submitted occurrence. -/
  readings : DependentVector (fun index : Fin arcs.length => sector.ArcCheck (arcs.get index))
  /-- Each retained result is the actual inspection of that input occurrence. -/
  reads : ∀ index, readings.get index = sector.inspectArc (arcs.get index)

namespace ArcBank

variable {sector : Sector support faces chart cell} {arcs : List (Arc partition values)}

/-- Retain the exact original placement results for the whole supplied arc bank. -/
public def build (sector : Sector support faces chart cell) (arcs : List (Arc partition values)) :
    ArcBank sector arcs :=
  ⟨DependentVector.ofFn (fun index => sector.inspectArc (arcs.get index)), DependentVector.ofFn_get _⟩

/-- The exact original input index of a successfully seated arc, with its own retained evidence. -/
public abbrev Entry (bank : ArcBank sector arcs) :=
  Σ index : Fin arcs.length, {saved : sector.Seated (arcs.get index) // bank.readings.get index = .seated saved}

/-- Whether the original occurrence was placed at this actual sector. -/
public def placed (bank : ArcBank sector arcs) (index : Fin arcs.length) : Bool :=
  match bank.readings.get index with
  | .seated _ => true
  | .outside .. | .wrongEndpoint .. | .otherCell _ => false

/-- Propose a positive angular order locally within this original wedge. -/
public def order (bank : ArcBank sector arcs) : List bank.Entry :=
  let accepted := (List.ofFn fun index : Fin arcs.length =>
    match saved : bank.readings.get index with
    | .seated receipt => some (⟨index, ⟨receipt, saved⟩⟩ : bank.Entry)
    | .outside .. | .wrongEndpoint .. | .otherCell _ => none).filterMap id
  Purelib.Data.List.Sort.mergeSort accepted fun first last =>
    decide (0 ≤ Arc.cross first.2.val.ray last.2.val.ray)

/-- The order includes each actually seated original occurrence. -/
@[expose] public def Covers (bank : ArcBank sector arcs) (ordered : List bank.Entry) (index : Fin arcs.length) : Prop :=
  bank.placed index = true → index ∈ ordered.map Sigma.fst

/-- Exact finite membership retains the covered original index. -/
public instance (bank : ArcBank sector arcs) (ordered : List bank.Entry) (index : Fin arcs.length) :
    Decidable (bank.Covers ordered index) := by
  change Decidable (bank.placed index = true → index ∈ ordered.map Sigma.fst)
  letI : Decidable (index ∈ ordered.map Sigma.fst) :=
    Purelib.Data.List.Membership.decideEq index (ordered.map Sigma.fst)
  infer_instance

/-- The signed cross reads two actual original occurrences in the proposed order. -/
public def separation (bank : ArcBank sector arcs) (ordered : List bank.Entry) (first last : Fin ordered.length) :
    Rational :=
  Arc.cross (ordered.get first).2.val.ray (ordered.get last).2.val.ray

/-- Earlier original occurrences are distinct and strictly earlier in the oriented sector. -/
@[expose] public def Strict (bank : ArcBank sector arcs) (ordered : List bank.Entry)
    (first last : Fin ordered.length) : Prop :=
  first.val < last.val →
    (ordered.get first).1 ≠ (ordered.get last).1 ∧ 0 < bank.separation ordered first last

/-- Decide the original occurrence identity and exact rational orientation. -/
public instance (bank : ArcBank sector arcs) (ordered : List bank.Entry) (first last : Fin ordered.length) :
    Decidable (bank.Strict ordered first last) := by
  unfold Strict
  infer_instance

set_option genInjectivity false in
/-- The strictly ordered original arcs of one actual sector. -/
public structure Ordered (bank : ArcBank sector arcs) where
  /-- Exact original occurrence indices paired with their checked placements. -/
  entries : List bank.Entry
  /-- All original arcs seated in this sector are listed. -/
  covers : ∀ index, bank.Covers entries index
  /-- Every pair has strict signed angular order within its actual sector. -/
  strict : ∀ first last, bank.Strict entries first last

set_option genInjectivity false in
/-- The order check returns its exact original receipts, including any unresolved angular tie. -/
public inductive Inspection (bank : ArcBank sector arcs) where
  /-- The ordered proposal omits this actual seated occurrence. -/
  | missing (ordered : List bank.Entry) (reads : ordered = bank.order)
      (index : Fin arcs.length) (failed : ¬ bank.Covers ordered index)
  /-- Distinct original arcs in this wedge have indistinguishable transverse rays. -/
  | coincident (ordered : List bank.Entry) (reads : ordered = bank.order) (first last : Fin ordered.length)
      (prior : first.val < last.val) (distinct : (ordered.get first).1 ≠ (ordered.get last).1)
      (sameRay : bank.separation ordered first last = 0)
      (sameDirection : (ordered.get first).2.val.direction = (ordered.get last).2.val.direction)
  /-- The actual original rows do not meet the strict ordered comparison. -/
  | unordered (ordered : List bank.Entry) (reads : ordered = bank.order) (first last : Fin ordered.length)
      (failed : ¬ bank.Strict ordered first last)
  /-- All actual original seated occurrences are in their strict local order. -/
  | ordered (result : bank.Ordered) (reads : result.entries = bank.order)

/-- Certify the proposed sector order, preserving distinct original arc indices even when their rays tie. -/
public def inspect (bank : ArcBank sector arcs) : bank.Inspection := by
  let ordered := bank.order
  match Check.check (bank.Covers ordered) with
  | .invalid index failed => exact .missing ordered rfl index failed
  | .valid covers =>
    let test (pair : Fin (ordered.length * ordered.length)) := bank.Strict ordered (divNat pair) (modNat pair)
    match Check.check test with
    | .invalid pair failed =>
      let first := divNat pair
      let last := modNat pair
      if prior : first.val < last.val then
        if distinct : (ordered.get first).1 ≠ (ordered.get last).1 then
          if zero : bank.separation ordered first last = 0 then
            exact .coincident ordered rfl first last prior distinct zero
              ((ordered.get first).2.val.direction_eq_of_cross_zero (ordered.get last).2.val zero)
          else exact .unordered ordered rfl first last failed
        else exact .unordered ordered rfl first last failed
      else exact (failed (fun earlier => (prior earlier).elim)).elim
    | .valid sorted =>
      have strict (first last : Fin ordered.length) : bank.Strict ordered first last := by
        have checked := sorted (Fin.mkDivMod first last)
        change bank.Strict ordered (divNat (Fin.mkDivMod first last)) (modNat (Fin.mkDivMod first last)) at checked
        rw [divNat_mkDivMod, modNat_mkDivMod] at checked
        exact checked
      exact .ordered ⟨ordered, covers, strict⟩ rfl

end ArcBank

end EdgeSupport.Sector

namespace EdgeSupport.Star

variable {original : PortOccurrence partition} {labels : Index partition → Fin 4 → Bool}
  {support : EdgeSupport original labels} {faces : CheckedFaces partition} {chart : Transverse support.edge}
  {values : Index partition → Fin 4 → Rational} {star : Star support faces chart}

/-- Inspect the submitted original arcs at the actual indexed sector of a verified closed fan. -/
public def Cycle.arcBank (cycle : Cycle star) (row : Fin cycle.entries.length) (arcs : List (Arc partition values)) :
    Sector.ArcBank (cycle.entries.get row).2.val arcs :=
  Sector.ArcBank.build (cycle.entries.get row).2.val arcs

end EdgeSupport.Star

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence
