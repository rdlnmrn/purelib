module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceSum
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Closed triangle and cap samples of one physical sector observation -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.Filter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- Select the original region of a triangle or cap tag using the native cell order. -/
@[expose] def pieceMask (quarter : Quadrant) (cell : Fin 2) (point : Canonical) : Bool :=
  if cell = 0 then decide (Triangle.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩))
  else decide (Cap.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩))

/-- Retain the original ordered signed samples whose tags lie in the selected closed piece. -/
@[expose] def pieceSamples {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) (cell : Fin 2) :
    List (Mesh.Sample (signedReading quarter)) :=
  observation.samples.filter fun sample => pieceMask quarter cell sample.tag.point

/-- The signed piece total uses the original samples, values and content weights. -/
@[expose] def pieceTotal {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) (cell : Fin 2) : Rational :=
  ((pieceSamples observation cell).map Mesh.Sample.weighted).sum

/-- The source mask selects the original pieces in observation order. -/
private theorem pieceMask_total {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) (cell : Fin 2) :
    (observation.mask (fun point => pieceMask quarter cell point = true)).total = pieceTotal observation cell := by
  rw [Mesh.Observation.mask_total]
  unfold pieceTotal pieceSamples
  have selected (sample : Mesh.Sample (signedReading quarter)) :
      decide (pieceMask quarter cell sample.tag.point = true) = pieceMask quarter cell sample.tag.point := by
    cases pieceMask quarter cell sample.tag.point <;> rfl
  rw [Purelib.Data.List.Filter.filter_congr _ _ selected observation.samples]

/-- Apply the closed cap mask without rebuilding any original tag, weight or density reading. -/
def capObservation {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) : Mesh.Observation mesh (capReading quarter) :=
  observation.mask (fun point => pieceMask quarter 1 point = true)

/-- The cap-masked observation sums the very same original cap samples. -/
theorem capObservation_total {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) :
    (capObservation observation).total = pieceTotal observation 1 := by
  exact pieceMask_total observation 1

/-- The signed chord observation reuses the cached sector samples at their original tags. -/
def chordObservation {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) : Mesh.Observation mesh (chordReading quarter) :=
  observation.mask fun point => point.re + point.im = 1

/-- The two masks share just the original closed chord in each leaf reading. -/
private theorem pieceReading_total (quarter : Quadrant) {box : Box} (mesh : Mesh box) :
    mesh.reading (triangleReading quarter) + mesh.reading (capReading quarter) =
      mesh.reading (signedReading quarter) + mesh.reading (chordReading quarter) := by
  induction mesh with
  | leaf tag =>
    change triangleReading quarter tag.point * _ + capReading quarter tag.point * _ =
      signedReading quarter tag.point * _ + chordReading quarter tag.point * _
    calc
      _ = (triangleReading quarter tag.point + capReading quarter tag.point) * Box.Content.boxContent _ := by ring1
      _ = _ := by rw [pieceReading_sum]; ring1
  | vertical _ _ left right leftIH rightIH =>
    change (left.reading _ + right.reading _) + (left.reading _ + right.reading _) =
      (left.reading _ + right.reading _) + (left.reading _ + right.reading _)
    calc
      _ = (left.reading (triangleReading quarter) + left.reading (capReading quarter)) +
          (right.reading (triangleReading quarter) + right.reading (capReading quarter)) := by ring1
      _ = _ := by rw [leftIH, rightIH]; ring1
  | horizontal _ _ lower upper lowerIH upperIH =>
    change (lower.reading _ + upper.reading _) + (lower.reading _ + upper.reading _) =
      (lower.reading _ + upper.reading _) + (lower.reading _ + upper.reading _)
    calc
      _ = (lower.reading (triangleReading quarter) + lower.reading (capReading quarter)) +
          (upper.reading (triangleReading quarter) + upper.reading (capReading quarter)) := by ring1
      _ = _ := by rw [lowerIH, upperIH]; ring1

/-- The two weighted closed pieces sum to the original sector plus its original chord contribution. -/
theorem pieceTotal_sum {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) :
    pieceTotal observation 0 + pieceTotal observation 1 = observation.total + (chordObservation observation).total := by
  let triangle : Mesh.Observation mesh (triangleReading quarter) :=
    observation.mask (fun point => pieceMask quarter 0 point = true)
  have triangleTotal : triangle.total = pieceTotal observation 0 := pieceMask_total observation 0
  rw [← triangleTotal, ← capObservation_total observation, triangle.total_reading,
    (capObservation observation).total_reading, observation.total_reading, (chordObservation observation).total_reading]
  exact pieceReading_total quarter mesh

/-- A selected clear word removes only nonpositive contributions from the boundary word. -/
private theorem selected_clear_bounds {Item : Type} (items : List Item) (select boundary : Item → Bool)
    (value : Item → Rational) (nonpositive : ∀ item ∈ items, value item ≤ 0) :
    let complete := ((items.filter select).map value).sum
    let clear := ((items.filter (fun item => !boundary item)).filter select |>.map value).sum
    let covered := ((items.filter boundary).map value).sum
    covered + clear ≤ complete ∧ complete ≤ clear := by
  induction items with
  | nil =>
    change ((0 : Rational) + 0 ≤ 0) ∧ (0 : Rational) ≤ 0
    exact ⟨by decide, le_rfl⟩
  | cons item tail ih =>
    dsimp only at ih ⊢
    let coveredTail := ((tail.filter boundary).map value).sum
    let clearTail := (((tail.filter (fun item => !boundary item)).filter select).map value).sum
    let selectedTail := ((tail.filter select).map value).sum
    have tailBound : coveredTail + clearTail ≤ selectedTail ∧ selectedTail ≤ clearTail :=
      ih (fun other member => nonpositive other (List.mem_cons_of_mem item member))
    have headBound := nonpositive item List.mem_cons_self
    have reject : ¬ false = true := by decide
    rw [filter_cons select, filter_cons (fun item => !boundary item), filter_cons boundary]
    cases selected : select item with
    | false =>
      cases covered : boundary item with
      | false =>
        rw [show (!false) = true from rfl, ite_eq_left rfl, ite_eq_right reject, filter_cons select, selected,
          ite_eq_right reject]
        exact tailBound
      | true =>
        rw [show (!true) = false from rfl, ite_eq_right reject, ite_eq_left rfl]
        change (value item + coveredTail) + clearTail ≤ selectedTail ∧ selectedTail ≤ clearTail
        have decreased := Arithmetic.add_le_add_right_direct headBound (coveredTail + clearTail)
        exact ⟨(show (value item + coveredTail) + clearTail = value item + (coveredTail + clearTail) by ring1).le.trans
          (decreased.trans
            ((show 0 + (coveredTail + clearTail) = coveredTail + clearTail by ring1).le.trans tailBound.1)),
          tailBound.2⟩
    | true =>
      cases covered : boundary item with
      | false =>
        rw [show (!false) = true from rfl, ite_eq_left rfl, ite_eq_right reject, filter_cons select, selected,
          ite_eq_left rfl]
        change coveredTail + (value item + clearTail) ≤ value item + selectedTail ∧
          value item + selectedTail ≤ value item + clearTail
        exact ⟨(show coveredTail + (value item + clearTail) = value item + (coveredTail + clearTail) by ring1).le.trans
          (Arithmetic.add_le_add_direct (le_refl _) tailBound.1),
          Arithmetic.add_le_add_direct (le_refl _) tailBound.2⟩
      | true =>
        rw [show (!true) = false from rfl, ite_eq_right reject, ite_eq_left rfl]
        change (value item + coveredTail) + clearTail ≤ value item + selectedTail ∧
          value item + selectedTail ≤ clearTail
        exact ⟨(show (value item + coveredTail) + clearTail = value item + (coveredTail + clearTail) by ring1).le.trans
          (Arithmetic.add_le_add_direct (le_refl _) tailBound.1),
          (Arithmetic.add_le_add_right_direct headBound selectedTail).trans
            ((show 0 + selectedTail = selectedTail by ring1).le.trans tailBound.2)⟩

/-- A piece of the original clear word sums the same retained signed sample contributions. -/
@[expose] def clearPieceTotal (quarter : Quadrant) (cell : Fin 2)
    (clear : List (Mesh.Sample (signedReading quarter))) : Rational :=
  ((clear.filter fun sample => pieceMask quarter cell sample.tag.point).map Mesh.Sample.weighted).sum

/-- The original covered word pays the loss in either selected piece of the clear word.

The clear and covered words preserve the original tag, value, content weight
and occurrence order. Their retained filter readbacks suffice for the bound.
-/
theorem clearPieceTotal_bounds {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) (cell : Fin 2) (hit : Box → Bool)
    (clear covered : List (Mesh.Sample (signedReading quarter)))
    (clearOriginal : clear = observation.samples.filter fun sample => !hit sample.box)
    (coveredOriginal : covered = observation.samples.filter fun sample => hit sample.box) :
    (covered.map Mesh.Sample.weighted).sum + clearPieceTotal quarter cell clear ≤ pieceTotal observation cell ∧
      pieceTotal observation cell ≤ clearPieceTotal quarter cell clear := by
  rw [clearOriginal, coveredOriginal]
  apply selected_clear_bounds observation.samples (fun sample => pieceMask quarter cell sample.tag.point)
    (fun sample => hit sample.box) Mesh.Sample.weighted
  intro sample _
  have weightNonnegative : 0 ≤ sample.weight := sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg sample.box
  have valueNonpositive : sample.value ≤ 0 := (sample.value_eq).symm ▸ (signedReading_range quarter _).2
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct valueNonpositive weightNonnegative).trans_eq
    (by ring1)

/-- Filtering a head either uses its original weighted reading or contributes zero. -/
private theorem clearPieceTotal_cons (quarter : Quadrant) (cell : Fin 2)
    (sample : Mesh.Sample (signedReading quarter)) (rest : List (Mesh.Sample (signedReading quarter))) :
    clearPieceTotal quarter cell (sample :: rest) =
      (if pieceMask quarter cell sample.tag.point then sample.weighted else 0) + clearPieceTotal quarter cell rest := by
  unfold clearPieceTotal
  rw [filter_cons (fun item : Mesh.Sample (signedReading quarter) => pieceMask quarter cell item.tag.point)]
  cases selected : pieceMask quarter cell sample.tag.point with
  | false =>
    rw [ite_eq_right (show ¬ false = true by decide)]
    exact (Fraction.Field.zero_add _).symm
  | true =>
    rw [ite_eq_left rfl]
    rfl

/-- A Boolean mask swaps with multiplication by a fixed sample weight. -/
private theorem mask_mul (keep : Bool) (value weight : Rational) :
    (if keep then value * weight else 0) = (if keep then value else 0) * weight := by
  cases keep with
  | false => exact (Fraction.Field.zero_mul_direct _).symm
  | true => rfl

/-- A piece mask multiplies the original selected density by the exact same sample weight. -/
private theorem weighted_mask_eq {quarter : Quadrant} (sample : Mesh.Sample (signedReading quarter))
    (keep : Bool) (reading : Rational)
    (readback : reading = if keep then signedReading quarter sample.tag.point else 0) :
    (if keep then sample.weighted else 0) = reading * sample.weight := by
  have selected : (if keep then sample.value else 0) = (if keep then signedReading quarter sample.tag.point else 0) :=
    congrArg (fun value : Rational => if keep then value else 0) sample.value_eq
  exact (mask_mul keep sample.value sample.weight).trans
    (congrArg (fun value : Rational => value * sample.weight) (selected.trans readback.symm))

/-- The triangle mask selects the original signed triangle reading. -/
private theorem triangle_mask_reading (quarter : Quadrant) (point : Canonical) :
    triangleReading quarter point = if pieceMask quarter 0 point then signedReading quarter point else 0 := (rfl)

/-- The cap mask selects the original signed cap reading. -/
private theorem cap_mask_reading (quarter : Quadrant) (point : Canonical) :
    capReading quarter point = if pieceMask quarter 1 point then signedReading quarter point else 0 := (rfl)

/-- Away from the shared chord, the two original closed pieces partition a retained sample word.

The equality uses the supplied original tags, signed values and weights,
including zero readings outside the sector. It preserves the original
occurrence multiplicities in the two ordered sums.
-/
theorem clearPieceTotal_sum (quarter : Quadrant) (samples : List (Mesh.Sample (signedReading quarter)))
    (offChord : ∀ sample ∈ samples, sample.tag.point.re + sample.tag.point.im ≠ 1) :
    clearPieceTotal quarter 0 samples + clearPieceTotal quarter 1 samples = (samples.map Mesh.Sample.weighted).sum := by
  induction samples with
  | nil =>
    change (0 : Rational) + 0 = 0
    exact Fraction.Field.zero_add _
  | cons sample tail ih =>
    have original := pieceReading_sum quarter sample.tag.point
    unfold chordReading at original
    rw [ite_eq_right (offChord sample List.mem_cons_self)] at original
    have point : triangleReading quarter sample.tag.point + capReading quarter sample.tag.point = sample.value :=
      original.trans ((show signedReading quarter sample.tag.point + 0 = signedReading quarter sample.tag.point by
        ring1).trans sample.value_eq.symm)
    have triangle := weighted_mask_eq sample (pieceMask quarter 0 sample.tag.point)
      (triangleReading quarter sample.tag.point) (triangle_mask_reading quarter sample.tag.point)
    have cap := weighted_mask_eq sample (pieceMask quarter 1 sample.tag.point)
      (capReading quarter sample.tag.point) (cap_mask_reading quarter sample.tag.point)
    have tailSum := ih (fun other member => offChord other (List.mem_cons_of_mem sample member))
    rw [clearPieceTotal_cons quarter 0, clearPieceTotal_cons quarter 1, triangle, cap]
    calc
      _ = (triangleReading quarter sample.tag.point + capReading quarter sample.tag.point) * sample.weight +
          (clearPieceTotal quarter 0 tail + clearPieceTotal quarter 1 tail) := by ring1
      _ = _ := by rw [point, tailSum]; rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
