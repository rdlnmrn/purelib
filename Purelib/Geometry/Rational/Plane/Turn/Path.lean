module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted
public import Purelib.Geometry.Rational.Plane.Turn.Path.CoordinateBound
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
public import Purelib.Data.Sign.Pair.Cut
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.L1
public import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Sign.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Turning along original polynomial paths

A finite cover retains a strict coordinate certificate over every whole
cell of the original polynomial path. Each cell lies in one open half-plane.
Its signed positive-real-cut crossings are read from that same half-plane
and its endpoint signs, independently of any Cauchy-index computation.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate -> StrictSign
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair

set_option genInjectivity false in
/-- A whole original polynomial cell retained inside an open coordinate half-plane. -/
inductive HalfPlane (edge : PolynomialEdge) (interval : Interval.Bounds) where
  /-- The original imaginary coordinate has one strict sign throughout this cell. -/
  | imaginary (certificate : StrictSign edge.imagPart interval)
  /-- The original real coordinate has one strict sign throughout this cell. -/
  | real (certificate : StrictSign edge.realPart interval)
  /-- The original imaginary coordinate has a retained positive whole-cell magnitude. -/
  | imaginaryBound (bound : CoordinateBound edge interval true)
  /-- The original real coordinate has a retained positive whole-cell magnitude. -/
  | realBound (bound : CoordinateBound edge interval false)

constructive_injectivity HalfPlane

namespace HalfPlane

/-- A strict whole-cell coordinate excludes the zero pair at every original parameter in that cell. -/
theorem eval_ne_zero {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) {time : Rational} (inside : interval.Contains time) :
    edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0 := by
  cases cell with
  | imaginary certificate => exact .inr (certificate.eval_ne_zero inside)
  | real certificate => exact .inl (certificate.eval_ne_zero inside)
  | imaginaryBound bound => exact .inr (bound.eval_ne_zero inside)
  | realBound bound => exact .inl (bound.eval_ne_zero inside)

/-- Compute the signed cut crossing from the retained whole-cell half-plane and its actual endpoint signs. -/
@[expose] def crossings {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) : Int :=
  match cell with
  | .imaginary _ => 0
  | .imaginaryBound _ => 0
  | .realBound _ => Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
      (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
      (Sign.ofCoordinate (edge.imagPart.eval interval.upper))
  | .real _ => Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
      (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
      (Sign.ofCoordinate (edge.imagPart.eval interval.upper))

end HalfPlane

set_option genInjectivity false in
/-- An ordered finite whole-cell half-plane cover of one original polynomial path interval.

Every split retains its actual rational interior parameter. Its children
reuse the same original polynomial owner and meet at that exact parameter.
-/
inductive Cover (edge : PolynomialEdge) : Interval.Bounds → Type where
  /-- One retained open half-plane covers the entire original interval. -/
  | cell {interval : Interval.Bounds} (halfPlane : HalfPlane edge interval) : Cover edge interval
  /-- Continue the original path through two consecutive covered cells. -/
  | split {interval : Interval.Bounds} (cut : Rational)
      (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
      (left : Cover edge ⟨interval.lower, cut, afterStart.le⟩)
      (right : Cover edge ⟨cut, interval.upper, beforeStop.le⟩) : Cover edge interval

constructive_injectivity Cover

namespace Cover

/-- Sum the signed crossings over the actual ordered whole-cell cover. -/
@[expose] def crossings {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) : Int :=
  match cover with
  | .cell halfPlane => halfPlane.crossings
  | .split _ _ _ left right => left.crossings + right.crossings

/-- Every parameter of the original covered path has a nonzero coordinate pair. -/
theorem eval_ne_zero {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) {time : Rational} (inside : interval.Contains time) :
    edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0 := by
  induction cover with
  | cell halfPlane => exact halfPlane.eval_ne_zero inside
  | split cut afterStart beforeStop left right leftIH rightIH =>
      by_cases beforeCut : time ≤ cut
      · exact leftIH ⟨inside.1, beforeCut⟩
      · exact rightIH ⟨(Order.Arithmetic.lt_of_not_ge_direct beforeCut).le, inside.2⟩

/-- A fixed actual imaginary sign on every covered parameter forces zero cut crossings in the same retained cover.

Each whole-cell certificate and original split is retained. Equal actual
endpoint signs cancel inside every real half-plane cell; imaginary cells
already avoid the positive cut. No winding value is supplied.
-/
theorem crossings_zero_of_imaginary_sign {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (sign : Sign)
    (same : ∀ time, interval.Contains time → Sign.ofCoordinate (edge.imagPart.eval time) = sign) :
    cover.crossings = 0 := by
  induction cover with
  | @cell interval halfPlane =>
      cases halfPlane with
      | imaginary certificate => rfl
      | imaginaryBound bound => rfl
      | real certificate =>
          change Cut.crossing _ .zero _ _ = 0
          rewrite [same interval.lower
            ⟨Order.Basic.le_refl _, interval.valid⟩,
            same interval.upper ⟨interval.valid, Order.Basic.le_refl _⟩]
          exact Cut.crossing_self _ _ _
      | realBound bound =>
          change Cut.crossing _ .zero _ _ = 0
          rewrite [same interval.lower
            ⟨Order.Basic.le_refl _, interval.valid⟩,
            same interval.upper ⟨interval.valid, Order.Basic.le_refl _⟩]
          exact Cut.crossing_self _ _ _
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      have first := leftIH (fun time inside => same time ⟨inside.1,
        Order.Basic.le_trans _ _ _ inside.2 beforeStop.le⟩)
      have second := rightIH (fun time inside => same time
        ⟨Order.Basic.le_trans _ _ _ afterStart.le inside.1, inside.2⟩)
      change left.crossings + right.crossings = 0
      rewrite [first, second]
      rfl

end Cover

/-- The original two polynomial values form a pair in the retained quadratic parameter. -/
@[expose] def value (edge : PolynomialEdge) (parameter time : Rational) : Pair Rational parameter :=
  ⟨edge.realPart.eval time, edge.imagPart.eval time⟩

/-- Whole-path zero exclusion supplies a nonzero original pair in every retained parameter. -/
theorem value_ne_zero {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (parameter : Rational) {time : Rational} (inside : interval.Contains time) :
    value edge parameter time ≠ 0 := by
  intro zero
  have coordinates := cover.eval_ne_zero inside
  rcases coordinates with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

set_option genInjectivity false in
/-- One cached direction sample retains its original parameter, polynomial value and normalization factor. -/
structure Sample (edge : PolynomialEdge) (parameter time : Rational) where
  /-- The original polynomial value is nonzero. -/
  nonzero : value edge parameter time ≠ 0
  /-- The actual original L1 norm used by this sample. -/
  length : Rational
  /-- The retained normalization factor is the original value's L1 norm. -/
  length_eq : length = (value edge parameter time).l1Norm
  /-- Positivity of that original normalization factor. -/
  positive : 0 < length
  /-- The cached canonical direction from that same original sample. -/
  direction : Direction parameter
  /-- Normalization retains the original value, rather than an endpoint-only replacement path. -/
  source_eq : value edge parameter time = Pair.scale length direction.value

constructive_injectivity Sample

namespace Sample

/-- Normalize one nonzero original value once with its retained original L1 norm. -/
@[expose] def ofNonzero (edge : PolynomialEdge) (parameter time : Rational)
    (nonzero : value edge parameter time ≠ 0) : Sample edge parameter time :=
  let original := value edge parameter time
  let length := original.l1Norm
  let direction := Direction.ofL1Norm original length rfl nonzero
  ⟨nonzero, length, rfl, original.l1Norm_pos nonzero, direction, Direction.ofPair_rescale original nonzero⟩

/-- Adopt a supplied original normalization cache across an actual positive scale of its path value.

The target path and parameter remain genuine original owners. Only the
cached normalization length is multiplied by the supplied positive factor;
the original direction is retained, and its actual source equation derives
every target Sample field without another value normalization.
-/
def ofScale {source target : PolynomialEdge} {parameter firstTime lastTime : Rational}
    (sample : Sample source parameter firstTime) (factor : Rational) (positive : 0 < factor)
    (same : value target parameter lastTime = Pair.scale factor (value source parameter firstTime)) :
    Sample target parameter lastTime := by
  have length_eq : factor * sample.length = (value target parameter lastTime).l1Norm :=
    (congrArg (fun length => factor * length) sample.length_eq).trans
      ((Pair.l1Norm_scale_of_nonneg factor positive.le _).symm.trans (congrArg Pair.l1Norm same.symm))
  have lengthPositive := Order.Arithmetic.mul_pos_direct positive sample.positive
  have nonzero : value target parameter lastTime ≠ 0 := by
    intro zero
    have impossible : (0 : Rational) < 0 := lengthPositive.trans_eq
      (length_eq.trans ((congrArg Pair.l1Norm zero).trans Pair.l1Norm_zero))
    exact lt_irrefl 0 impossible
  have source_eq : value target parameter lastTime = Pair.scale (factor * sample.length) sample.direction.value :=
    same.trans ((congrArg (Pair.scale factor) sample.source_eq).trans
      (Pair.scale_scale factor sample.length sample.direction.value))
  exact ⟨nonzero, factor * sample.length, length_eq, lengthPositive, sample.direction, source_eq⟩

/-- Positive value-scale adoption reads the same supplied factor times the original cached normalization length. -/
theorem ofScale_length {source target : PolynomialEdge} {parameter firstTime lastTime : Rational}
    (sample : Sample source parameter firstTime) (factor : Rational) (positive : 0 < factor)
    (same : value target parameter lastTime = Pair.scale factor (value source parameter firstTime)) :
    (sample.ofScale factor positive same).length = factor * sample.length := by
  exact Eq.trans (show (sample.ofScale factor positive same).length = factor * sample.length from rfl) (Eq.refl _)

/-- Positive value-scale adoption retains the exact original direction object without another normalization. -/
theorem ofScale_direction {source target : PolynomialEdge} {parameter firstTime lastTime : Rational}
    (sample : Sample source parameter firstTime) (factor : Rational) (positive : 0 < factor)
    (same : value target parameter lastTime = Pair.scale factor (value source parameter firstTime)) :
    (sample.ofScale factor positive same).direction = sample.direction := by
  exact Eq.trans (show (sample.ofScale factor positive same).direction = sample.direction from rfl) (Eq.refl _)

/-- Adopt zero exclusion from the original whole-path cover at the supplied parameter. -/
@[expose] def ofCover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (parameter time : Rational) (inside : interval.Contains time) :
    Sample edge parameter time := ofNonzero edge parameter time (value_ne_zero cover parameter inside)

/-- Adopt the same original sample caches in an endpoint-restricted view of its original polynomial edge. -/
@[expose] def withEndpoints {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) (start stop : Rational) :
    Sample (edge.restrict start stop) parameter time :=
  ⟨sample.nonzero, sample.length, sample.length_eq, sample.positive, sample.direction, sample.source_eq⟩

/-- The endpoint view retains the exact original normalization factor. -/
theorem withEndpoints_length {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) (start stop : Rational) :
    (sample.withEndpoints start stop).length = sample.length := rfl

/-- The endpoint view adopts the exact original normalized direction without computing another normalization. -/
theorem withEndpoints_direction {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) (start stop : Rational) :
    (sample.withEndpoints start stop).direction = sample.direction := rfl

/-- The actual retained normalization cache has the canonical direction of its original polynomial value. -/
theorem direction_eq {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) :
    Direction.ofPair (value edge parameter time) sample.nonzero = sample.direction := by
  have normalized := Direction.ofPair_scale sample.length sample.positive
    sample.direction.value sample.direction.nonzero
  have retained := congrArg Direction.value (normalized.trans (Direction.ofPair_value sample.direction))
  apply Direction.ext
  exact (congrArg Direction.normalizedPair sample.source_eq).trans retained

/-- A positive original value scale identifies the same retained sample direction with the supplied normalized ray.

The original normalization cache is consumed directly. The displayed value
equation and positive scalar identify its canonical direction without
constructing another sample or replacing the original path.
-/
theorem direction_eq_of_scale {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) (factor : Rational) (positive : 0 < factor)
    (direction : Direction parameter) (same : value edge parameter time = Pair.scale factor direction.value) :
    sample.direction = direction := by
  have original := congrArg Direction.value sample.direction_eq
  change Direction.normalizedPair (value edge parameter time) = sample.direction.value at original
  have scaled := (Direction.ofPair_scale factor positive direction.value direction.nonzero).trans
    (Direction.ofPair_value direction)
  exact Direction.ext (original.symm.trans ((congrArg Direction.normalizedPair same).trans
    (congrArg Direction.value scaled)))

/-- Positive normalization retains the actual real-coordinate sign used by the path cut. -/
theorem real_sign {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) :
    Sign.ofCoordinate (edge.realPart.eval time) = Sign.ofCoordinate sample.direction.value.re := by
  have coordinate := congrArg Pair.re sample.source_eq
  change edge.realPart.eval time = sample.length * sample.direction.value.re at coordinate
  rewrite [coordinate]
  exact Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ sample.positive

/-- Positive normalization retains the actual imaginary-coordinate sign, including either real-axis endpoint. -/
theorem imaginary_sign {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) :
    Sign.ofCoordinate (edge.imagPart.eval time) = Sign.ofCoordinate sample.direction.value.im := by
  have coordinate := congrArg Pair.im sample.source_eq
  change edge.imagPart.eval time = sample.length * sample.direction.value.im at coordinate
  rewrite [coordinate]
  exact Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ sample.positive

/-- The actual source determinant is the normalized determinant times both retained positive sample lengths.

Both original polynomial owners, parameters and normalization caches remain
supplied. Their exact source equations give the finite determinant scale;
no direction or path sample is reconstructed.
-/
theorem cross_source_eq {firstEdge secondEdge : PolynomialEdge} {parameter firstTime secondTime : Rational}
    (first : Sample firstEdge parameter firstTime) (second : Sample secondEdge parameter secondTime) :
    (value firstEdge parameter firstTime).re * (value secondEdge parameter secondTime).im -
        (value firstEdge parameter firstTime).im * (value secondEdge parameter secondTime).re =
      (first.length * second.length) * Direction.cross first.direction second.direction := by
  have firstReal := congrArg (fun source : Pair Rational parameter => source.re) first.source_eq
  have firstImaginary := congrArg (fun source : Pair Rational parameter => source.im) first.source_eq
  have secondReal := congrArg (fun source : Pair Rational parameter => source.re) second.source_eq
  have secondImaginary := congrArg (fun source : Pair Rational parameter => source.im) second.source_eq
  calc
    _ = (first.length * first.direction.value.re) * (second.length * second.direction.value.im) -
        (first.length * first.direction.value.im) * (second.length * second.direction.value.re) :=
      congrArg₂ (fun left right : Rational => left - right)
        (congrArg₂ (fun left right : Rational => left * right) firstReal secondImaginary)
        (congrArg₂ (fun left right : Rational => left * right) firstImaginary secondReal)
    _ = _ := by dsimp only [Direction.cross]; ring1

/-- Equal actual original pair readings give equal retained sample directions across distinct edge owners. -/
theorem direction_eq_of_source_eq {firstEdge secondEdge : PolynomialEdge} {parameter firstTime secondTime : Rational}
    (first : Sample firstEdge parameter firstTime) (second : Sample secondEdge parameter secondTime)
    (same : value firstEdge parameter firstTime = value secondEdge parameter secondTime) :
    first.direction = second.direction := by
  apply Direction.ext
  have firstNormalized := congrArg Direction.value first.direction_eq
  have secondNormalized := congrArg Direction.value second.direction_eq
  change Direction.normalizedPair (value firstEdge parameter firstTime) = first.direction.value at firstNormalized
  change Direction.normalizedPair (value secondEdge parameter secondTime) = second.direction.value at secondNormalized
  exact firstNormalized.symm.trans ((congrArg Direction.normalizedPair same).trans secondNormalized)

/-- Equal original polynomial values have equal retained canonical sample directions. -/
theorem direction_eq_of_value_eq {edge : PolynomialEdge} {parameter firstTime secondTime : Rational}
    (first : Sample edge parameter firstTime) (second : Sample edge parameter secondTime)
    (same : value edge parameter firstTime = value edge parameter secondTime) :
    first.direction = second.direction := by
  apply Direction.ext
  have firstNormalized := congrArg Direction.value first.direction_eq
  have secondNormalized := congrArg Direction.value second.direction_eq
  change Direction.normalizedPair (value edge parameter firstTime) = first.direction.value at firstNormalized
  change Direction.normalizedPair (value edge parameter secondTime) = second.direction.value at secondNormalized
  exact firstNormalized.symm.trans ((congrArg Direction.normalizedPair same).trans secondNormalized)

/-- Two original endpoint normalization caches recover the direction of their actual conjugate product.

The same source values and positive retained lengths determine the scale.
The supplied raw product nonvanishing belongs to those exact values; no
path winding, proposed turn or reconstructed normalization cache is used.
-/
theorem relative_direction {firstEdge secondEdge : PolynomialEdge} {parameter firstTime secondTime : Rational}
    (first : Sample firstEdge parameter firstTime) (second : Sample secondEdge parameter secondTime)
    (positive : 0 < parameter)
    (nonzero : (value firstEdge parameter firstTime).conjugate * value secondEdge parameter secondTime ≠ 0) :
    Direction.multiply positive first.direction.conjugate second.direction =
      Direction.ofPair ((value firstEdge parameter firstTime).conjugate * value secondEdge parameter secondTime)
        nonzero := by
  change Direction.ofPair (first.direction.value.conjugate * second.direction.value) _ = _
  apply (Direction.ofPair_eq_iff _ _ _ _).mpr
  refine ⟨first.length * second.length,
    Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_direct first.positive second.positive, ?_⟩
  have conjugated : (Pair.scale first.length first.direction.value).conjugate =
      Pair.scale first.length first.direction.value.conjugate := by
    apply Pair.ext
    · rfl
    · change -(first.length * first.direction.value.im) = first.length * -first.direction.value.im
      ring1
  rewrite [first.source_eq, second.source_eq, conjugated, Pair.scale_mul_scale]
  rfl

/-- Adopt the same original value and normalization caches at another quadratic parameter.

The polynomial edge, time, L1 length and normalized ray coordinates are
retained. Only their parameter indices change; no polynomial evaluation,
length calculation or normalization factory is replayed.
-/
def withParameter {edge : PolynomialEdge} {source time : Rational}
    (sample : Sample edge source time) (target : Rational) : Sample edge target time := by
  have nonzero : value edge target time ≠ 0 := by
    intro zero
    exact sample.nonzero (Pair.ext
      (congrArg (fun pair : Pair Rational target => pair.re) zero)
      (congrArg (fun pair : Pair Rational target => pair.im) zero))
  have sourceEq : value edge target time = Pair.scale sample.length (sample.direction.withParameter target).value := by
    rewrite [Direction.withParameter_value]
    exact Pair.ext (congrArg (fun pair : Pair Rational source => pair.re) sample.source_eq)
      (congrArg (fun pair : Pair Rational source => pair.im) sample.source_eq)
  exact ⟨nonzero, sample.length, sample.length_eq, sample.positive, sample.direction.withParameter target, sourceEq⟩

/-- Parameter adoption retains the same original length and coordinate-adopted normalized direction. -/
private theorem withParameter_caches_proof {edge : PolynomialEdge} {source time : Rational}
    (sample : Sample edge source time) (target : Rational) :
    (sample.withParameter target).length = sample.length ∧
      (sample.withParameter target).direction = sample.direction.withParameter target := ⟨rfl, rfl⟩

/-- Retain the original sample length and its actual coordinate-adopted direction. -/
theorem withParameter_caches {edge : PolynomialEdge} {source time : Rational}
    (sample : Sample edge source time) (target : Rational) :
    (sample.withParameter target).length = sample.length ∧
      (sample.withParameter target).direction = sample.direction.withParameter target :=
  withParameter_caches_proof sample target

/-- Adoption at the original parameter preserves the complete original sample. -/
private theorem withParameter_self_proof {edge : PolynomialEdge} {source time : Rational}
    (sample : Sample edge source time) :
    sample.withParameter source = sample := by
  have align (first last : Sample edge source time) (lengths : first.length = last.length)
      (directions : first.direction = last.direction) : first = last := by
    cases first
    cases last
    cases lengths
    cases directions
    rfl
  exact align _ sample (Sample.withParameter_caches sample source).1
    ((Sample.withParameter_caches sample source).2.trans (Direction.withParameter_self sample.direction))

/-- Adoption at the original parameter retains the complete original sample. -/
theorem withParameter_self {edge : PolynomialEdge} {source time : Rational} (sample : Sample edge source time) :
    sample.withParameter source = sample :=
  withParameter_self_proof sample

end Sample

set_option genInjectivity false in
/-- A lifted traversal of an original covered polynomial path with its endpoint normalization caches.

The cover supplies the whole-path winding information; the two endpoint
samples retain the original polynomial evaluations and normalization scales.
The signed crossing sum is cached independently of a Cauchy-index reading.
-/
structure Traversal (edge : PolynomialEdge) (parameter : Rational) (interval : Interval.Bounds) where
  /-- The retained quadratic parameter is positive. -/
  positive : 0 < parameter
  /-- Every whole original path cell has a strict half-plane certificate. -/
  cover : Cover edge interval
  /-- The original initial value and its actual normalization cache. -/
  initial : Sample edge parameter interval.lower
  /-- The original terminal value and its actual normalization cache. -/
  terminal : Sample edge parameter interval.upper
  /-- The cached signed crossings of that same original path cover. -/
  crossings : Int
  /-- The cached crossings come from the retained cover. -/
  crossings_eq : crossings = cover.crossings

constructive_injectivity Traversal

namespace Traversal

/-- Adopt an actual whole-path cover and materialize its two normalization caches and crossing sum once. -/
@[expose] def ofCover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (positive : 0 < parameter) (cover : Cover edge interval) : Traversal edge parameter interval :=
  let initial := Sample.ofCover cover parameter interval.lower ⟨Order.Basic.le_refl _,
    interval.valid⟩
  let terminal := Sample.ofCover cover parameter interval.upper ⟨interval.valid,
    Order.Basic.le_refl _⟩
  let crossings := cover.crossings
  ⟨positive, cover, initial, terminal, crossings, rfl⟩

/-- Adopt supplied original endpoint samples and compute the same original cover's signed crossings once.

Both endpoint normalization caches are used directly. Their correctness-bearing
indices require the same actual original edge, parameter and cover endpoints.
-/
@[expose] def ofSamples {edge : PolynomialEdge} {interval : Interval.Bounds}
    (positive : 0 < parameter) (cover : Cover edge interval)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    Traversal edge parameter interval :=
  let crossings := cover.crossings
  ⟨positive, cover, initial, terminal, crossings, rfl⟩

/-- The signed lifted displacement retains the original endpoints and the whole-path cut crossing count. -/
@[expose] def turn {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) : Lifted parameter :=
  Lifted.compose
    (Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction).inverse
      (Lifted.positiveTurn path.positive path.terminal.direction))
    (Lifted.integerTurns path.positive path.crossings)

/-- Applying the path displacement to its actual initial lift gives its actual terminal lift and signed crossings. -/
theorem initial_compose_turn {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) :
    Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction) path.turn =
      Lifted.compose (Lifted.positiveTurn path.positive path.terminal.direction)
        (Lifted.integerTurns path.positive path.crossings) := by
  dsimp only [turn]
  rewrite [← Lifted.compose_assoc, ← Lifted.compose_assoc, Lifted.compose_inverse, Lifted.zero_compose]
  rfl

/-- The actual final absolute lift has the whole original path's signed crossing count. -/
theorem final_winding {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) :
    (Lifted.compose (Lifted.positiveTurn path.positive path.initial.direction) path.turn).winding = path.crossings := by
  rewrite [initial_compose_turn, Lifted.compose_winding]
  change 0 + path.crossings + Direction.carry path.positive path.terminal.direction Direction.one = path.crossings
  rewrite [Direction.carry_one_right]
  omega0

/-- A path with coincident actual endpoint directions retains exactly its whole-path integer lift. -/
theorem turn_of_closed {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) (closed : path.terminal.direction = path.initial.direction) :
    path.turn = Lifted.integerTurns path.positive path.crossings := by
  dsimp only [turn]
  rewrite [closed, Lifted.inverse_compose, Lifted.zero_compose]
  rfl

/-- Coincident original polynomial endpoint values yield the actual whole-path integer turn. -/
theorem turn_of_closed_values {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval)
    (closed : value edge parameter interval.upper = value edge parameter interval.lower) :
    path.turn = Lifted.integerTurns path.positive path.crossings :=
  path.turn_of_closed (Sample.direction_eq_of_value_eq path.terminal path.initial closed)

/-- Adopt a retained whole-path traversal at a new positive quadratic parameter.

The exact whole cover and already computed crossing integer remain the
original fields. Both endpoint samples adopt their retained lengths and
ray coordinates; no scan, cover fold or endpoint normalization is rerun.
-/
def withParameter {edge : PolynomialEdge} {interval : Interval.Bounds} {source target : Rational}
    (path : Traversal edge source interval) (positive : 0 < target) : Traversal edge target interval :=
  ⟨positive, path.cover, path.initial.withParameter target, path.terminal.withParameter target,
    path.crossings, path.crossings_eq⟩

/-- Parameter adoption retains the cover, both endpoints and the exact cached signed count. -/
private theorem withParameter_caches_proof {edge : PolynomialEdge} {interval : Interval.Bounds}
    {source target : Rational}
    (path : Traversal edge source interval) (positive : 0 < target) :
    (path.withParameter positive).cover = path.cover ∧
      (path.withParameter positive).initial = path.initial.withParameter target ∧
      (path.withParameter positive).terminal = path.terminal.withParameter target ∧
      (path.withParameter positive).crossings = path.crossings := ⟨rfl, rfl, rfl, rfl⟩

/-- Retain the original whole cover, both endpoint samples and cached crossing integer. -/
theorem withParameter_caches {edge : PolynomialEdge} {interval : Interval.Bounds} {source target : Rational}
    (path : Traversal edge source interval) (positive : 0 < target) :
    (path.withParameter positive).cover = path.cover ∧
      (path.withParameter positive).initial = path.initial.withParameter target ∧
      (path.withParameter positive).terminal = path.terminal.withParameter target ∧
      (path.withParameter positive).crossings = path.crossings :=
  withParameter_caches_proof path positive

/-- Adoption at the original positive parameter retains the complete original traversal. -/
private theorem withParameter_self_proof {edge : PolynomialEdge} {interval : Interval.Bounds} {source : Rational}
    (path : Traversal edge source interval) (positive : 0 < source) : path.withParameter positive = path := by
  cases path with
  | mk oldPositive cover initial terminal crossings crossings_eq =>
    dsimp only [withParameter]
    rewrite [Sample.withParameter_self, Sample.withParameter_self]
    rfl

/-- Adoption at the original positive parameter retains the complete original traversal. -/
theorem withParameter_self {edge : PolynomialEdge} {interval : Interval.Bounds} {source : Rational}
    (path : Traversal edge source interval) (positive : 0 < source) : path.withParameter positive = path :=
  withParameter_self_proof path positive

/-- The target displacement retains both adopted endpoint phases and the original signed count.

This is the target parameter's genuine lifted displacement. No
multiplicative relation between the source and target lifts is asserted.
-/
private theorem withParameter_turn_proof {edge : PolynomialEdge} {interval : Interval.Bounds} {source target : Rational}
    (path : Traversal edge source interval) (positive : 0 < target) :
    (path.withParameter positive).turn = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive (path.initial.direction.withParameter target)).inverse
        (Lifted.positiveTurn positive (path.terminal.direction.withParameter target)))
      (Lifted.integerTurns positive path.crossings) := rfl

/-- The target displacement keeps both adopted endpoint phases and the original signed count. -/
theorem withParameter_turn {edge : PolynomialEdge} {interval : Interval.Bounds} {source target : Rational}
    (path : Traversal edge source interval) (positive : 0 < target) :
    (path.withParameter positive).turn = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive (path.initial.direction.withParameter target)).inverse
        (Lifted.positiveTurn positive (path.terminal.direction.withParameter target)))
      (Lifted.integerTurns positive path.crossings) :=
  withParameter_turn_proof path positive

end Traversal

end Purelib.Geometry.Rational.Plane.Turn.Path
