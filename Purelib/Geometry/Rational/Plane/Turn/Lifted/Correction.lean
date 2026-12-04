module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Signed complete-turn corrections

A correction retains its original source and target lifts as indices. Equal
projected directions determine a unique computed signed integer, with the
target-minus-source convention. Product corrections adopt an already retained
lifted product and account for its actual positive-real branch carry.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational}

/-- Adding signed complete turns preserves the original direction and translates the retained winding. -/
theorem compose_integerTurns (source : Lifted parameter) (count : Int) :
    compose source (integerTurns source.positive count) =
      ⟨source.positive, source.direction, source.winding + count⟩ := by
  apply ext
  · exact Direction.multiply_one source.positive source.direction
  · change source.winding + count + Direction.carry source.positive source.direction Direction.one =
      source.winding + count
    rewrite [Direction.carry_one_right]
    omega0

set_option genInjectivity false in
/-- The computed signed complete-turn difference between two original lifts with equal projected directions.

The integer uses target minus source. Its soundness equation identifies the
actual target lift, including winding; projected equality alone supplies no
claim that the integer is zero.
-/
structure Correction (source target : Lifted parameter) where
  /-- The two original lifts have the same actual projected direction. -/
  direction_eq : source.direction = target.direction
  /-- The retained computed signed number of complete turns. -/
  value : Int
  /-- The retained integer reads the same original two winding caches. -/
  value_eq : value = target.winding - source.winding
  /-- Adding that retained complete-turn correction gives the actual target. -/
  sound : compose source (integerTurns source.positive value) = target

constructive_injectivity Correction

namespace Correction

variable {source target : Lifted parameter}

/-- Compute a signed correction from equal original projected directions, reading both windings once. -/
@[expose] def ofDirections (source target : Lifted parameter)
    (direction_eq : source.direction = target.direction) : Correction source target :=
  let value := target.winding - source.winding
  ⟨direction_eq, value, rfl, by
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact direction_eq
    · change source.winding + (target.winding - source.winding) = target.winding
      omega0⟩

/-- Every proposed complete-turn correction of the same two lifts equals the retained computed integer. -/
theorem unique (correction : Correction source target) (count : Int)
    (sound : compose source (integerTurns source.positive count) = target) : count = correction.value := by
  have winding := congrArg Lifted.winding sound
  rewrite [compose_integerTurns] at winding
  change source.winding + count = target.winding at winding
  have retained := correction.value_eq
  omega0

/-- The computed correction vanishes exactly when both original lifted turns agree. -/
theorem value_eq_zero_iff (correction : Correction source target) : correction.value = 0 ↔ source = target := by
  constructor
  · intro zero
    have sound := correction.sound
    rewrite [zero] at sound
    exact (compose_zero source.positive source).symm.trans sound
  · intro same
    have retained := correction.value_eq
    have winding := congrArg Lifted.winding same
    omega0

/-- The original lift has a zero correction to itself. -/
@[expose] def self (source : Lifted parameter) : Correction source source := ofDirections source source rfl

/-- Reverse the original source and target while retaining the negated computed correction. -/
@[expose] def reverse (correction : Correction source target) : Correction target source :=
  let value := -correction.value
  ⟨correction.direction_eq.symm, value, by
    have retained := correction.value_eq
    omega0, by
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact correction.direction_eq.symm
    · have retained := correction.value_eq
      change target.winding + -correction.value = source.winding
      omega0⟩

/-- Compose corrections through the same original middle lift, retaining their signed sum. -/
@[expose] def compose {middle : Lifted parameter}
    (first : Correction source middle) (second : Correction middle target) : Correction source target :=
  let value := first.value + second.value
  ⟨first.direction_eq.trans second.direction_eq, value, by
    have firstValue := first.value_eq
    have secondValue := second.value_eq
    omega0, by
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact first.direction_eq.trans second.direction_eq
    · have firstValue := first.value_eq
      have secondValue := second.value_eq
      change source.winding + (first.value + second.value) = target.winding
      omega0⟩

/-- Signed inversion of both original lifts negates their retained correction, including the branch endpoint term. -/
@[expose] def inverse (correction : Correction source target) : Correction source.inverse target.inverse :=
  let direction_eq := congrArg Direction.conjugate correction.direction_eq
  let value := -correction.value
  ⟨direction_eq, value, by
    have retained := correction.value_eq
    change -correction.value =
      (-target.winding - Direction.branchCarry target.direction Direction.one) -
        (-source.winding - Direction.branchCarry source.direction Direction.one)
    rewrite [correction.direction_eq]
    omega0, by
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact direction_eq
    · have retained := correction.value_eq
      change (-source.winding - Direction.branchCarry source.direction Direction.one) + -correction.value =
        -target.winding - Direction.branchCarry target.direction Direction.one
      rewrite [correction.direction_eq]
      omega0⟩

end Correction

set_option genInjectivity false in
/-- A signed product correction retaining the original input lifts, actual product and selected product branch.

The product is an index rather than a newly executed composition. Its stored
identity ties that exact cache to both original input owners, and the signed
correction identifies the selected branch including all complete turns.
-/
structure ProductCorrection (left right product target : Lifted parameter) where
  /-- The retained actual product belongs to the same two original input lifts. -/
  product_eq : product = Lifted.compose left right
  /-- The computed signed correction from that product to the selected branch. -/
  correction : Correction product target

constructive_injectivity ProductCorrection

namespace ProductCorrection

/-- Read the same signed integer retained by the original product's correction certificate. -/
@[expose] def value {left right product target : Lifted parameter}
    (certificate : ProductCorrection left right product target) : Int := certificate.correction.value

/-- Adopt an actual retained lifted product and compute its correction to the supplied original product branch.

The supplied product identity ties the cache to the original two inputs.
The constructor reads that cache; it does not execute their composition again.
-/
@[expose] def ofProduct (left right product target : Lifted parameter)
    (product_eq : product = Lifted.compose left right)
    (direction_eq : product.direction = target.direction) : ProductCorrection left right product target :=
  ⟨product_eq, Correction.ofDirections product target direction_eq⟩

/-- The selected product branch is the same actual retained product plus its computed complete-turn correction. -/
theorem sound {left right product target : Lifted parameter}
    (certificate : ProductCorrection left right product target) :
    Lifted.compose product (integerTurns product.positive certificate.value) = target := certificate.correction.sound

/-- A retained product correction vanishes exactly when the selected branch equals the actual product lift. -/
theorem value_eq_zero_iff {left right product target : Lifted parameter}
    (certificate : ProductCorrection left right product target) : certificate.value = 0 ↔ product = target :=
  certificate.correction.value_eq_zero_iff

/-- The original product-branch correction includes both input windings and their actual computed carry. -/
theorem ofProduct_value (left right product target : Lifted parameter)
    (product_eq : product = Lifted.compose left right) (direction_eq : product.direction = target.direction) :
    (ofProduct left right product target product_eq direction_eq).value =
      target.winding -
        (left.winding + right.winding + Direction.carry left.positive left.direction right.direction) := by
  change target.winding - product.winding = _
  rewrite [product_eq, Lifted.compose_winding]
  rfl

/-- Canonical positive branches have product correction equal to the negative actual branch carry. -/
theorem canonical_product_value (positive : 0 < parameter) (left right : Direction parameter)
    (product : Lifted parameter)
    (product_eq : product = Lifted.compose (positiveTurn positive left) (positiveTurn positive right)) :
    (ofProduct (positiveTurn positive left) (positiveTurn positive right) product
      (positiveTurn positive product.direction) product_eq rfl).value = -Direction.carry positive left right := by
  refine (ofProduct_value (positiveTurn positive left) (positiveTurn positive right) product
    (positiveTurn positive product.direction) product_eq rfl).trans ?_
  change 0 - (0 + 0 + Direction.carry positive left right) = -Direction.carry positive left right
  omega0

/-- The canonical product correction vanishes exactly when its actual projected product does not cross the cut. -/
theorem canonical_product_zero_iff (positive : 0 < parameter) (left right : Direction parameter)
    (product : Lifted parameter)
    (product_eq : product = Lifted.compose (positiveTurn positive left) (positiveTurn positive right)) :
    (ofProduct (positiveTurn positive left) (positiveTurn positive right) product
      (positiveTurn positive product.direction) product_eq rfl).value = 0 ↔
        ¬ Direction.Before product.direction left := by
  rewrite [canonical_product_value positive left right product product_eq]
  have projected : product.direction = Direction.multiply positive left right :=
    congrArg Lifted.direction product_eq
  have crossing := Direction.carry_of_product positive left right product.direction projected
  rewrite [crossing]
  constructor
  · intro zero
    apply (Direction.branchCarry_eq_zero_iff left product.direction).mp
    omega0
  · intro noCrossing
    have zero := (Direction.branchCarry_eq_zero_iff left product.direction).mpr noCrossing
    omega0

section Corrections

variable {left right product target nextLeft nextRight nextTarget : Lifted parameter}
variable (initial : ProductCorrection left right product target)
variable (leftCorrection : Correction left nextLeft) (rightCorrection : Correction right nextRight)
variable (targetCorrection : Correction target nextTarget)
variable (nextProduct : Lifted parameter) (nextProductOriginal : nextProduct = Lifted.compose nextLeft nextRight)

/-- Transport an original product correction through three genuine same-phase branch corrections.

Genuine corrections connect both original factors and the target to
their supplied next lifts. The next product is an already-computed cache
with its original
composition equation. Its projected direction is derived from those
witnesses; the original product-correction constructor reads that cache
without recomputing either lifted product.
-/
def ofCorrections : ProductCorrection nextLeft nextRight nextProduct nextTarget :=
  ofProduct nextLeft nextRight nextProduct nextTarget nextProductOriginal (by
    have factors : (Lifted.compose nextLeft nextRight).direction = (Lifted.compose left right).direction := by
      rewrite [Lifted.compose_direction, Lifted.compose_direction,
        ← leftCorrection.direction_eq, ← rightCorrection.direction_eq]
      rfl
    exact (congrArg Lifted.direction nextProductOriginal).trans (factors.trans
      ((congrArg Lifted.direction initial.product_eq).symm.trans
        (initial.correction.direction_eq.trans targetCorrection.direction_eq))))

/-- The transported product-minus-input-sum correction keeps its initial discrepancy and all three signed changes.

The two actual product equations and original winding readbacks identify
both computed product corrections. Same-phase factor corrections preserve
the genuine branch carry, so the target change is added while both factor
changes are subtracted. No exponential or proposed integer is used.
-/
theorem ofCorrections_value :
    (ofCorrections initial leftCorrection rightCorrection targetCorrection nextProduct nextProductOriginal).value =
      initial.value + targetCorrection.value - leftCorrection.value - rightCorrection.value := by
  have first := initial.correction.value_eq
  have last := (ofCorrections initial leftCorrection rightCorrection targetCorrection
    nextProduct nextProductOriginal).correction.value_eq
  change initial.value = target.winding - product.winding at first
  change (ofCorrections initial leftCorrection rightCorrection targetCorrection
    nextProduct nextProductOriginal).value = nextTarget.winding - nextProduct.winding at last
  have leftValue := leftCorrection.value_eq
  have rightValue := rightCorrection.value_eq
  have targetValue := targetCorrection.value_eq
  have firstProduct := congrArg Lifted.winding initial.product_eq
  have lastProduct := congrArg Lifted.winding nextProductOriginal
  rewrite [Lifted.compose_winding] at firstProduct lastProduct
  have sameCarry : Direction.carry left.positive left.direction right.direction =
      Direction.carry nextLeft.positive nextLeft.direction nextRight.direction := by
    rewrite [← leftCorrection.direction_eq, ← rightCorrection.direction_eq]
    rfl
  omega0

/-- The transported product correction vanishes exactly when its signed changes cancel the initial discrepancy. -/
theorem ofCorrections_zero_iff :
    (ofCorrections initial leftCorrection rightCorrection targetCorrection nextProduct nextProductOriginal).value = 0 ↔
      initial.value + targetCorrection.value - leftCorrection.value - rightCorrection.value = 0 := by
  have reading := ofCorrections_value initial leftCorrection rightCorrection targetCorrection
    nextProduct nextProductOriginal
  constructor
  · intro zero
    exact reading.symm.trans zero
  · intro zero
    exact reading.trans zero

end Corrections

end ProductCorrection

set_option genInjectivity false in
/-- A lifted branch transported from `initial` along a retained turn and signed crossing count. -/
structure Branch {parameter : Rational} (initial : Lifted parameter)
    (source terminal : Direction parameter) (turn : Lifted parameter) (crossings : Int) where
  /-- The supplied initial lift projects to the cached source direction. -/
  initial_eq : initial.direction = source
  /-- The retained actual final lifted branch. -/
  final : Lifted parameter
  /-- The final branch is computed from the same initial lift and cached turn. -/
  final_eq : final = Lifted.compose initial turn
  /-- The final branch projects to the cached terminal direction. -/
  terminal_eq : final.direction = terminal
  /-- The final signed winding adds the cached signed crossing sum. -/
  winding_eq : final.winding = initial.winding + crossings

constructive_injectivity Branch

end Purelib.Geometry.Rational.Plane.Turn.Lifted
