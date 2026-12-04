module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Geodesic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # Uniform signed turning bounds on an original implicit trim chart -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (mul mul_contains sub sub_contains)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}

set_option genInjectivity false in
/-- The actual bounded signed rates of one originally admitted implicit trim chart.

The original selected graph clock has a strict supported transverse sign.
Both retained ceilings are in full-turn units and hold on the entire
chart for independent period grids and either direction of traversal.
-/
public structure RateBounds (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock))) where
  /-- The uniform geodesic ceiling in full-turn units per original clock unit. -/
  geodesic : Rational
  /-- The uniform connection ceiling in the same original units. -/
  connection : Rational
  /-- The original geodesic ceiling is nonnegative. -/
  geodesic_nonneg : 0 ≤ geodesic
  /-- The original connection ceiling is nonnegative. -/
  connection_nonneg : 0 ≤ connection
  /-- Each original signed reading is bounded by its own retained ceiling. -/
  rates_le : ∀ point (inside : box.Contains point) (grid : Quadrature) (forward : Bool),
    let motion := differentialAt patch ranges firstJet lastJet clock signed point inside
    Fraction.abs (motion.periodGeodesic grid forward) ≤ geodesic ∧
      Fraction.abs (motion.periodConnection grid forward) ≤ connection

/-- A finite nonnegative magnitude bound for an actual reading. -/
private abbrev Magnitude {α : Type} (read : α → Rational) :=
  {upper : Rational // 0 ≤ upper ∧ ∀ tag, Fraction.abs (read tag) ≤ upper}

namespace Magnitude

variable {α : Type} {f g : α → Rational}

/-- Bound a reading by the magnitude of its own retained interval. -/
private def ofRange (range : Bounds) (enclosed : ∀ tag, range.Contains (f tag)) : Magnitude f :=
  ⟨range.magnitude, range.magnitude_nonneg, fun tag => Bounds.abs_le_magnitude (enclosed tag)⟩

/-- Bound the magnitude of a constant reading. -/
private def constant (value : Rational) : Magnitude (fun _ : α => value) :=
  ⟨Fraction.abs value, Arithmetic.abs_nonneg_direct value, fun _ => le_rfl⟩

/-- Reuse the exact magnitude for a pointwise equal reading. -/
private def read (bound : Magnitude f) (same : ∀ tag, f tag = g tag) : Magnitude g :=
  ⟨bound.val, bound.property.1, fun tag => same tag ▸ bound.property.2 tag⟩

/-- The two original magnitudes bound their sum. -/
private def add (a : Magnitude f) (b : Magnitude g) : Magnitude (fun tag => f tag + g tag) :=
  ⟨a.val + b.val, Arithmetic.add_le_add_direct a.property.1 b.property.1, fun tag =>
    (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (a.property.2 tag) (b.property.2 tag))⟩

/-- Negating a reading reuses its exact magnitude. -/
private def neg (a : Magnitude f) : Magnitude (fun tag => -(f tag)) :=
  ⟨a.val, a.property.1, fun tag => (abs_neg_direct _).le.trans (a.property.2 tag)⟩

/-- The two original magnitudes bound their difference. -/
private def sub (a : Magnitude f) (b : Magnitude g) : Magnitude (fun tag => f tag - g tag) :=
  (a.add b.neg).read (fun tag => by ring1)

/-- Multiply magnitudes for two readings at the same tag. -/
private def mul (a : Magnitude f) (b : Magnitude g) : Magnitude (fun tag => f tag * g tag) :=
  ⟨a.val * b.val, Arithmetic.mul_nonneg_direct a.property.1 b.property.1, fun tag => by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct (a.property.2 tag) (b.property.2 tag)
      (Arithmetic.abs_nonneg_direct _) a.property.1⟩

/-- Use an original nonzero denominator whose magnitude has a uniform positive floor. -/
private def div (a : Magnitude f) (floor : Rational) (positive : 0 < floor)
    (paid : ∀ tag, floor ≤ Fraction.abs (g tag)) : Magnitude (fun tag => f tag / g tag) := by
  refine ⟨a.val / floor, Field.div_nonneg_direct a.property.1 positive.le, ?_⟩
  intro tag
  have nonzero : g tag ≠ 0 := by
    intro zero
    have lower := paid tag
    rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel] at lower
    exact (positive.trans_le lower).false
  apply (Field.le_div_iff_pos positive).2
  calc
    _ ≤ Fraction.abs (f tag / g tag) * Fraction.abs (g tag) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (paid tag) (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs (f tag) := by
      rw [← abs_mul_direct, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    _ ≤ _ := a.property.2 tag

end Magnitude

set_option genInjectivity false in
/-- Keep separate ceilings for the three actual components. -/
private structure Spatial {α : Type} (read : α → Vector3 Rational) where
  /-- The first original graph coordinate ceiling. -/
  t : Magnitude (fun tag => (read tag).t)
  /-- The second original graph coordinate ceiling. -/
  r : Magnitude (fun tag => (read tag).r)
  /-- The original normal coordinate ceiling. -/
  s : Magnitude (fun tag => (read tag).s)

namespace Spatial

variable {α : Type} {f g : α → Vector3 Rational}

/-- Transfer the same three component bounds along an exact original identity. -/
private def read (a : Spatial f) (same : ∀ tag, f tag = g tag) : Spatial g :=
  ⟨a.t.read (fun tag => congrArg Vector3.t (same tag)),
    a.r.read (fun tag => congrArg Vector3.r (same tag)),
    a.s.read (fun tag => congrArg Vector3.s (same tag))⟩

/-- Read the actual selected graph clock component. -/
private def clock (a : Spatial f) (which : Bool) : Magnitude (fun tag => clockCoordinate which (f tag)) := by
  cases which
  · exact a.r
  · exact a.t

/-- Bound addition of two original vectors. -/
private def add (a : Spatial f) (b : Spatial g) : Spatial (fun tag => (f tag).add (g tag)) :=
  ⟨a.t.add b.t, a.r.add b.r, a.s.add b.s⟩

/-- Bound subtraction of two original vectors. -/
private def sub (a : Spatial f) (b : Spatial g) : Spatial (fun tag => (f tag).sub (g tag)) :=
  ⟨a.t.sub b.t, a.r.sub b.r, a.s.sub b.s⟩

/-- Bound the exact original cross product with componentwise products and differences. -/
private def cross (a : Spatial f) (b : Spatial g) : Spatial (fun tag => (f tag).cross (g tag)) :=
  ⟨(a.r.mul b.s).sub (b.r.mul a.s), (a.s.mul b.t).sub (b.s.mul a.t), (a.t.mul b.r).sub (b.t.mul a.r)⟩

/-- Bound the exact original vector pairing. -/
private def dot (a : Spatial f) (b : Spatial g) : Magnitude (fun tag => (f tag).dot (g tag)) :=
  ((a.t.mul b.t).add (a.r.mul b.r)).add (a.s.mul b.s)

/-- Bound multiplication by the same original scalar. -/
private def scale (a : Spatial f) {g : α → Rational} (b : Magnitude g) :
    Spatial (fun tag => (f tag).scale (g tag)) :=
  ⟨b.mul a.t, b.mul a.r, b.mul a.s⟩

/-- Bound division of each original component by the same checked signed divisor. -/
private def scaleInv (a : Spatial f) {g : α → Rational} (floor : Rational) (positive : 0 < floor)
    (paid : ∀ tag, floor ≤ Fraction.abs (g tag)) : Spatial (fun tag => (f tag).scale (g tag)⁻¹) := by
  have read (v d : Rational) : v / d = d⁻¹ * v := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_comm]
  exact ⟨(a.t.div floor positive paid).read (fun tag => read (f tag).t (g tag)),
    (a.r.div floor positive paid).read (fun tag => read (f tag).r (g tag)),
    (a.s.div floor positive paid).read (fun tag => read (f tag).s (g tag))⟩

/-- Use the exact constant value of the normalized clock component. -/
private def exactClock (a : Spatial f) (which : Bool) (value : Rational)
    (same : ∀ tag, clockCoordinate which (f tag) = value) : Spatial f := by
  cases which
  · exact ⟨a.t, (Magnitude.constant value).read (fun tag => (same tag).symm), a.s⟩
  · exact ⟨(Magnitude.constant value).read (fun tag => (same tag).symm), a.r, a.s⟩

end Spatial

/-- A vector of original physical tags certified to lie inside the same chart box. -/
private abbrev Tag (box : Box) := {point : Fin 3 → Rational // box.Contains point}

/-- Read the original three certified gradient ranges in graph order. -/
private def gradientMagnitudes {poly : Sparse Rational 3} (row : DerivativeRanges poly box) (normal : Fin 3) :
    Spatial (fun tag : Tag box => PolynomialJet.gradient row normal tag.val) :=
  let bound := PolynomialJet.gradientBounds row normal
  ⟨Magnitude.ofRange bound.t (fun tag => (PolynomialJet.gradient_mem row normal tag.property).1),
    Magnitude.ofRange bound.r (fun tag => (PolynomialJet.gradient_mem row normal tag.property).2.1),
    Magnitude.ofRange bound.s (fun tag => (PolynomialJet.gradient_mem row normal tag.property).2.2)⟩

/-- The signed interval minors of both original gradient rows, before choosing a clock. -/
private def crossRanges (f g : Vector3 Bounds) : Vector3 Bounds :=
  ⟨sub (mul f.r g.s) (mul g.r f.s), sub (mul f.s g.t) (mul g.s f.t), sub (mul f.t g.r) (mul g.t f.r)⟩

/-- Each signed raw minor interval encloses the exact corresponding cross product component. -/
private theorem crossRanges_contains (f g : Vector3 Bounds) (first last : Vector3 Rational)
    (hf : f.t.Contains first.t ∧ f.r.Contains first.r ∧ f.s.Contains first.s)
    (hg : g.t.Contains last.t ∧ g.r.Contains last.r ∧ g.s.Contains last.s) :
    (crossRanges f g).t.Contains (first.cross last).t ∧
      (crossRanges f g).r.Contains (first.cross last).r ∧
      (crossRanges f g).s.Contains (first.cross last).s := by
  obtain ⟨fx, fy, fz⟩ := hf
  obtain ⟨gx, gy, gz⟩ := hg
  exact ⟨sub_contains (mul_contains _ _ fy gz) (mul_contains _ _ gy fz),
    sub_contains (mul_contains _ _ fz gx) (mul_contains _ _ gz fx),
    sub_contains (mul_contains _ _ fx gy) (mul_contains _ _ gx fy)⟩

/-- A decisively signed raw interval can tighten the already accepted magnitude floor. -/
private def sharpenFloor {α : Type} {read : α → Rational} (range : Bounds)
    (inside : ∀ tag, range.Contains (read tag)) (floor : Rational) (positive : 0 < floor)
    (paid : ∀ tag, floor ≤ Fraction.abs (read tag)) :
    {stronger : Rational // 0 < stronger ∧ ∀ tag, stronger ≤ Fraction.abs (read tag)} :=
  match StrictSign.check range with
  | .signed signed => ⟨max floor signed.margin, positive.trans_le (Basic.le_max_left _ _),
      fun tag => Basic.max_le (paid tag) (signed.margin_le_abs (inside tag))⟩
  | .possible _ => ⟨floor, positive, paid⟩

/-- Multiply the actual original Hessian, using its retained nine derivative intervals. -/
private def hessianMultiply {poly : Sparse Rational 3} {row : DerivativeRanges poly box} (jet : PolynomialJet row)
    (normal : Fin 3) {velocity : Tag box → Vector3 Rational} (v : Spatial velocity) :
    Spatial (fun tag => (jet.hessian normal tag.val).rowMul (velocity tag)) :=
  let bound := jet.hessianBounds normal
  let enclosed (tag : Tag box) := jet.hessian_mem normal tag.property
  let columnT (tag : Tag box) : Vector3 Rational :=
    let h := jet.hessian normal tag.val
    ⟨h.tt, h.rt, h.st⟩
  let columnR (tag : Tag box) : Vector3 Rational :=
    let h := jet.hessian normal tag.val
    ⟨h.tr, h.rr, h.sr⟩
  let columnS (tag : Tag box) : Vector3 Rational :=
    let h := jet.hessian normal tag.val
    ⟨h.ts, h.rs, h.ss⟩
  let t : Spatial columnT :=
    ⟨Magnitude.ofRange bound.tt (fun tag => (enclosed tag).1),
      Magnitude.ofRange bound.rt (fun tag => (enclosed tag).2.2.2.1),
      Magnitude.ofRange bound.st (fun tag => (enclosed tag).2.2.2.2.2.2.1)⟩
  let r : Spatial columnR :=
    ⟨Magnitude.ofRange bound.tr (fun tag => (enclosed tag).2.1),
      Magnitude.ofRange bound.rr (fun tag => (enclosed tag).2.2.2.2.1),
      Magnitude.ofRange bound.sr (fun tag => (enclosed tag).2.2.2.2.2.2.2.1)⟩
  let s : Spatial columnS :=
    ⟨Magnitude.ofRange bound.ts (fun tag => (enclosed tag).2.2.1),
      Magnitude.ofRange bound.rs (fun tag => (enclosed tag).2.2.2.2.2.1),
      Magnitude.ofRange bound.ss (fun tag => (enclosed tag).2.2.2.2.2.2.2.2)⟩
  let columns : Spatial (fun tag => ⟨(velocity tag).dot (columnT tag),
    (velocity tag).dot (columnR tag), (velocity tag).dot (columnS tag)⟩) :=
    ⟨v.dot t, v.dot r, v.dot s⟩
  columns.read (fun tag => by
    let direction := velocity tag
    let matrix := jet.hessian normal tag.val
    change (⟨direction.dot ⟨matrix.tt, matrix.rt, matrix.st⟩,
      direction.dot ⟨matrix.tr, matrix.rr, matrix.sr⟩,
      direction.dot ⟨matrix.ts, matrix.rs, matrix.ss⟩⟩ : Vector3 Rational) = matrix.rowMul direction
    rfl)

/-- The rational period calibration has a uniform upper bound using the same determinant ceiling. -/
private theorem normalizedDensity_le (grid : Quadrature) {area ceiling : Rational} (floor : 1 ≤ area)
    (upper : area ≤ ceiling) : 0 ≤ grid.density area / grid.fullTurnDenominator ∧
      grid.density area / grid.fullTurnDenominator ≤ ceiling / 2 := by
  have onePos : (0 : Rational) < 1 := by decide +kernel
  have density := grid.density_bounds onePos le_rfl floor upper
  have fourPos : (0 : Rational) < 4 := by decide +kernel
  have turn := fourPos.trans_le grid.four_le_fullTurnDenominator
  have twoPos : (0 : Rational) < 2 := by decide +kernel
  have halfNonneg := Field.div_nonneg_direct (onePos.le.trans (floor.trans upper)) twoPos.le
  refine ⟨Field.div_nonneg_direct density.1 turn.le, (Field.div_le_iff_pos turn).2 ?_⟩
  have clear := Fraction.Field.div_mul_cancel_of_ne ceiling 2 twoPos.ne'
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct grid.four_le_fullTurnDenominator halfNonneg
  calc
    _ ≤ ceiling * ((1 : Rational) / 2)⁻¹ := density.2
    _ = (ceiling / 2) * 4 := by
      calc
        _ = 2 * ceiling := by rw [show ((1 : Rational) / 2)⁻¹ = 2 by decide +kernel]; ring1
        _ = (ceiling / 2 * 2) * 2 := by rw [clear]; ring1
        _ = _ := by ring1
    _ ≤ _ := bound

/-- Use the same magnitude in either exact orientation of the original clock. -/
private theorem abs_directed (forward : Bool) (rate : Rational) :
    Fraction.abs (Differential.directed forward rate) = Fraction.abs rate := by
  cases forward
  · exact abs_neg_direct rate
  · rfl

namespace RateBounds

/-- Compute both signed full-turn magnitude ceilings from the original derivative banks.

The strict original trim and normal ranges bound both normalization
divisors. The actual normalized clock values are used directly. Original
velocity quadrance and induced determinant floors are independent of
the quarter-period grid and require no square-root construction.
-/
public def ofJets (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock))) :
    RateBounds patch ranges firstJet lastJet clock signed := by
  let normalFloor := patch.orientation.margin
  let crossingFloor := normalFloor * signed.margin
  have crossingPositive : 0 < crossingFloor :=
    Arithmetic.mul_pos_direct patch.orientation.margin_pos signed.margin_pos
  have normalPaid (tag : Tag box) :
      normalFloor ≤ Fraction.abs (PolynomialJet.gradient first normal tag.val).s := by
    rw [PolynomialJet.gradient_pivot]
    exact patch.orientation.margin_le_abs ((patch.tests.secants normal).derivative_contains tag.property)
  let motion (tag : Tag box) := differentialAt patch ranges firstJet lastJet clock signed tag.val tag.property
  let f := gradientMagnitudes first normal
  let g := gradientMagnitudes last normal
  let firstRanges := PolynomialJet.gradientBounds first normal
  let lastRanges := PolynomialJet.gradientBounds last normal
  let minor := crossRanges firstRanges lastRanges
  let raw (tag : Tag box) :=
    (PolynomialJet.gradient first normal tag.val).cross (PolynomialJet.gradient last normal tag.val)
  have enclosed (tag : Tag box) := crossRanges_contains firstRanges lastRanges _ _
    (PolynomialJet.gradient_mem first normal tag.property) (PolynomialJet.gradient_mem last normal tag.property)
  let cross : Spatial raw :=
    ⟨Magnitude.ofRange minor.t (fun tag => (enclosed tag).1),
      Magnitude.ofRange minor.r (fun tag => (enclosed tag).2.1),
      Magnitude.ofRange minor.s (fun tag => (enclosed tag).2.2)⟩
  let pivotRange := if clock then minor.t else minor.r
  have pivotInside (tag : Tag box) : pivotRange.Contains (clockCoordinate clock (raw tag)) := by
    cases clock
    · exact (enclosed tag).2.1
    · exact (enclosed tag).1
  let pivot := sharpenFloor pivotRange pivotInside crossingFloor crossingPositive (fun tag =>
    crossing_margin (first := first) (last := last) patch ranges clock signed tag.property)
  let v : Spatial (fun tag => (motion tag).velocity) :=
    ((cross.scaleInv pivot.val pivot.property.1 pivot.property.2).read (fun tag =>
      (differentialAt_vectors patch ranges firstJet lastJet clock signed tag.val tag.property).1.symm)).exactClock
      clock 1 (fun tag => (motion tag).velocity_clock)
  let hv := hessianMultiply firstJet normal v
  let jv := hessianMultiply lastJet normal v
  let variation := (hv.cross g).add (f.cross jv)
  let removed := variation.sub (v.scale (variation.clock clock))
  let a : Spatial (fun tag => (motion tag).acceleration) :=
    ((removed.scaleInv pivot.val pivot.property.1 pivot.property.2).read (fun tag =>
      (differentialAt_vectors patch ranges firstJet lastJet clock signed tag.val tag.property).2.symm)).exactClock
      clock 0 (fun tag => (motion tag).acceleration_clock)
  let x := f.t.neg.div normalFloor patch.orientation.margin_pos normalPaid
  let y := f.r.neg.div normalFloor patch.orientation.margin_pos normalPaid
  let one : Magnitude (fun _ : Tag box => 1) := Magnitude.constant 1
  let firstCoefficient := one.add (x.mul x)
  let determinant : Magnitude (fun tag : Tag box =>
      Differential.areaDeterminant (PolynomialJet.gradient first normal tag.val)) :=
    (firstCoefficient.add (y.mul y)).read (fun tag => by
      rw [Differential.areaDeterminant, gram_determinant]
      unfold slope
      dsimp only
      ring1)
  have determinantFloor (tag : Tag box) : 1 ≤
      Differential.areaDeterminant (PolynomialJet.gradient first normal tag.val) := gram_determinant_floor _
  let height := (hv.dot v).neg.div normalFloor patch.orientation.margin_pos normalPaid
  have onePos : (0 : Rational) < 1 := by decide +kernel
  let shift := height.div 1 onePos (fun tag =>
    (determinantFloor tag).trans_eq (abs_of_nonnegative (onePos.le.trans (determinantFloor tag))).symm)
  let covX := a.t.add (x.mul shift)
  let covY := a.r.add (y.mul shift)
  have speedFloor (tag : Tag box) : 1 ≤ Fraction.abs (motion tag).velocity.quadrance :=
    ((motion tag).velocityQuadrance_floor).trans_eq
      (abs_of_nonnegative (onePos.le.trans (motion tag).velocityQuadrance_floor)).symm
  let geodesic : Magnitude (fun tag => (motion tag).geodesicRate) :=
    (((v.t.mul covY).sub (covX.mul v.r)).div 1 onePos speedFloor).read (fun tag => by
      unfold Differential.geodesicRate Differential.covariantAcceleration Differential.heightSecond
      dsimp only [positionDeterminant, Differential.planarVelocity, pairing, slope])
  let axis : Spatial (fun tag : Tag box => tangentX (slope (PolynomialJet.gradient first normal tag.val))) :=
    ⟨one, Magnitude.constant 0, x⟩
  let firstSlope := (hv.dot axis).neg.div normalFloor patch.orientation.margin_pos normalPaid
  have connectionFloor (tag : Tag box) :
      1 ≤ Fraction.abs (Differential.areaDeterminant (PolynomialJet.gradient first normal tag.val) *
        (1 + (slope (PolynomialJet.gradient first normal tag.val)).x ^ 2)) := by
    let sx := (slope (PolynomialJet.gradient first normal tag.val)).x
    have first : (1 : Rational) ≤ 1 + sx ^ 2 :=
      (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
    have paid := Arithmetic.mul_le_mul_direct (determinantFloor tag) first onePos.le
      (onePos.le.trans (determinantFloor tag))
    rw [Fraction.Field.one_mul] at paid
    exact paid.trans_eq (abs_of_nonnegative (onePos.le.trans paid)).symm
  let connection : Magnitude (fun tag => (motion tag).connectionRate) :=
    ((y.mul firstSlope).div 1 onePos connectionFloor).read (fun tag => by
      unfold Differential.connectionRate Differential.firstSlopeRate
      dsimp only [pairing, slope])
  let scale := determinant.val / 2
  have scaleNonneg : 0 ≤ scale := Field.div_nonneg_direct determinant.property.1 (by decide +kernel)
  refine ⟨geodesic.val * scale, connection.val * scale,
    Arithmetic.mul_nonneg_direct geodesic.property.1 scaleNonneg,
    Arithmetic.mul_nonneg_direct connection.property.1 scaleNonneg, ?_⟩
  intro point inside grid forward
  let tag : Tag box := ⟨point, inside⟩
  have upper := determinant.property.2 tag
  rw [abs_of_nonnegative (onePos.le.trans (determinantFloor tag))] at upper
  have density := normalizedDensity_le grid (determinantFloor tag) upper
  have weighted {read : Tag box → Rational} (rate : Magnitude read) :
      Fraction.abs (Differential.directed forward (read tag) *
        (grid.density (Differential.areaDeterminant (PolynomialJet.gradient first normal point)) /
          grid.fullTurnDenominator)) ≤ rate.val * scale := by
    rw [abs_mul_direct, abs_directed, abs_of_nonnegative density.1]
    exact Arithmetic.mul_le_mul_direct (rate.property.2 tag) density.2 density.1 rate.property.1
  exact ⟨(congrArg Fraction.abs ((motion tag).periodGeodesic_read grid forward)).le.trans (weighted geodesic),
    (congrArg Fraction.abs ((motion tag).periodConnection_read grid forward)).le.trans (weighted connection)⟩

end RateBounds

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
