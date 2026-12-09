module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Algebra.Quadratic.Pair.L1
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Genuine canonical source prefixes for original normalized directions

The same supplied direction determines one actual closed quadrant and a
unit-side endpoint. Its inherited original curve preparation, rational
coefficient and admitted program are retained once. Endpoint geometry is
derived from the direction's original L1 normalization; no source reading,
turn equality or numerical winding is a premise.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- A closed quadrant reads unit local coordinate sum from the same original direction's L1 normalization. -/
private theorem local_sum (phase : Direction parameter) (entry : Quadrant)
    (contains : Quadrant.Contains entry ⟨phase.value.re, phase.value.im⟩) :
    (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).x +
      (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y = 1 := by
  have invariant : Fraction.abs (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).x +
      Fraction.abs (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y =
      Fraction.abs phase.value.re + Fraction.abs phase.value.im := by
    have cases : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases cases entry with rfl | rfl | rfl | rfl <;>
      simp only [-eq_self, -iff_self, Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two,
        Quadrant.unrotate_three, Bounds.Abs.abs_neg_direct] <;> ring1
  rewrite [Bounds.Abs.abs_of_nonnegative contains.1, Bounds.Abs.abs_of_nonnegative contains.2] at invariant
  exact invariant.trans phase.normalized

/-- The local second coordinate is the actual unit-side endpoint, including both original axis cases. -/
theorem local_bounds (phase : Direction parameter) (entry : Quadrant)
    (contains : Quadrant.Contains entry ⟨phase.value.re, phase.value.im⟩) :
    0 ≤ (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y ∧
      (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y ≤ 1 := by
  refine ⟨contains.2, ?_⟩
  have shifted := Arithmetic.add_le_add_direct contains.1
    (Basic.le_refl (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y)
  rewrite [Fraction.zero_add, local_sum phase entry contains] at shifted
  exact shifted

/-- Reassemble the two actual coordinates of equal points as equal Gaussian values. -/
private theorem gaussian_eq_of_point_eq (first last : Canonical)
    (actual : (⟨first.re, first.im⟩ : Point Rational) = ⟨last.re, last.im⟩) : first = last :=
  congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) actual

/-- Original direction normalization identifies the same inherited diamond side's actual endpoint. -/
theorem local_endpoint (source : Source parameter) (phase : Direction parameter) (entry : Quadrant)
    (contains : Quadrant.Contains entry ⟨phase.value.re, phase.value.im⟩) (time : Rational)
    (original : time = (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y) :
    (source.curves entry).point time = ⟨phase.value.re, phase.value.im⟩ := by
  have coordinates := diamondSide_local entry time
  have target : (⟨1 - time, time⟩ : Point Rational) =
      Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩ := by
    rewrite [original]
    apply Point.ext
    · calc
        1 - (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y =
            ((Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).x +
              (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y) -
                (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y :=
          congrArg (fun value : Rational => value -
            (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y) (local_sum phase entry contains).symm
      _ = _ := by ring1
    · rfl
  have actual := (Quadrant.rotate_unrotate entry
    ⟨((diamondSide entry).point time).re, ((diamondSide entry).point time).im⟩).symm.trans
      ((congrArg (Quadrant.rotate entry) (coordinates.trans target)).trans
        (Quadrant.rotate_unrotate entry ⟨phase.value.re, phase.value.im⟩))
  rewrite [source.curves_eq entry]
  exact gaussian_eq_of_point_eq ((diamondSide entry).point time) ⟨phase.value.re, phase.value.im⟩ actual

set_option genInjectivity false in
/-- Selection, unit-interval, differential-provenance and admission laws of a canonical prefix. -/
structure PrefixLaws (source : Source parameter) (phase : Direction parameter) (quadrant : Quadrant) (time : Rational)
    (prepared : Prepared (source.curves quadrant) 0 time) (expression : RationalPolynomial)
    (program : RefinementProgram) : Prop where
  /-- The actual quadrant was selected from the same original normalized direction. -/
  quadrant_eq : quadrant = (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val
  /-- The original direction's actual inverse-rotated second coordinate is the retained side parameter. -/
  time_eq : time = (Quadrant.unrotate quadrant ⟨phase.value.re, phase.value.im⟩).y
  /-- The original retained side endpoint belongs to the genuine closed unit interval. -/
  bounds : 0 ≤ time ∧ time ≤ 1
  /-- The actual prefix directly inherits the original source preparation's retained differential bank. -/
  differential_eq : prepared.differential = (source.preparations.get quadrant).differential
  /-- The actual coefficient table is computed from the same original source side and retained endpoint. -/
  expression_eq : expression = source.intervalExpression quadrant 0 time
  /-- The actual original prefix program admits its supplied retained preparation's genuine turning coefficient. -/
  admitted : program.Admits (prepared.turningCoefficient parameter)

set_option genInjectivity false in
/-- A canonical prefix retains existing original preparation, expression and program owners for the same direction.

The nominal structure adds only their genuine geometric selection,
inherited differential provenance and whole-cell admission. It contains no
output equality, desired integral, comparison or selected winding.
-/
structure Prefix (source : Source parameter) (phase : Direction parameter) where
  /-- The same original bounded quadrant occurrence. -/
  quadrant : Quadrant
  /-- The retained actual unit-side endpoint. -/
  time : Rational
  /-- The same inherited original curve, differential and cleared-edge preparation. -/
  prepared : Prepared (source.curves quadrant) 0 time
  /-- The original actual rational coefficient table. -/
  expression : RationalPolynomial
  /-- The same once-constructed original admitted program. -/
  program : RefinementProgram
  /-- Selection, interval, differential-provenance and admission laws for the retained caches. -/
  laws : PrefixLaws source phase quadrant time prepared expression program

namespace Prefix

variable {source : Source parameter} {phase : Direction parameter}

/-- The actual quadrant was selected from the same original normalized direction. -/
theorem quadrant_eq (actual : Prefix source phase) :
    actual.quadrant = (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val :=
  actual.laws.quadrant_eq

/-- The original direction's actual inverse-rotated second coordinate is the retained side parameter. -/
theorem time_eq (actual : Prefix source phase) :
    actual.time = (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y :=
  actual.laws.time_eq

/-- The original retained side endpoint belongs to the genuine closed unit interval. -/
theorem bounds (actual : Prefix source phase) : 0 ≤ actual.time ∧ actual.time ≤ 1 :=
  actual.laws.bounds

/-- The actual prefix directly inherits the original source preparation's retained differential bank. -/
theorem differential_eq (actual : Prefix source phase) :
    actual.prepared.differential = (source.preparations.get actual.quadrant).differential :=
  actual.laws.differential_eq

/-- The actual coefficient table is computed from the same original source side and retained endpoint. -/
theorem expression_eq (actual : Prefix source phase) :
    actual.expression = source.intervalExpression actual.quadrant 0 actual.time :=
  actual.laws.expression_eq

/-- The actual original prefix program admits its supplied retained preparation's genuine turning coefficient. -/
theorem admitted (actual : Prefix source phase) :
    actual.program.Admits (actual.prepared.turningCoefficient parameter) :=
  actual.laws.admitted

/-- The actual selected original quadrant contains the same normalized direction point. -/
theorem contains (actual : Prefix source phase) :
    Quadrant.Contains actual.quadrant ⟨phase.value.re, phase.value.im⟩ := by
  rewrite [actual.quadrant_eq]
  exact Quadrant.select_contains _

/-- The actual local radial denominator is exactly one by the same original direction normalization. -/
theorem radius_eq_one (actual : Prefix source phase) :
    (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).x +
      (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y = 1 :=
  local_sum phase actual.quadrant actual.contains

/-- The retained actual side parameter is the same original radial fraction with its genuine nonzero denominator. -/
theorem parameter_eq (actual : Prefix source phase) :
    actual.time = (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y /
      ((Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).x +
        (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y) := by
  rewrite [actual.radius_eq_one, Fraction.Field.div_eq_mul_inv_direct,
    show (1 : Rational)⁻¹ = 1 by decide, Fraction.Field.mul_one_direct]
  exact actual.time_eq

/-- The same original direction point is nonzero, independently of any numerical reading. -/
theorem point_nonzero (_actual : Prefix source phase) :
    (⟨phase.value.re, phase.value.im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  intro same
  exact phase.nonzero (Purelib.Algebra.Quadratic.Pair.ext
    (congrArg Point.x same) (congrArg Point.y same))

/-- The selected original closed quadrant also contains the same genuine unnormalized nonzero pair.

The supplied normalized-pair readback retains the original pair rather
than replacing it with the phase. Its actual positive L1 length recovers
the original coordinates and transports the same closed-quadrant signs.
-/
theorem contains_pair (actual : Prefix source phase) (value : Pair Rational parameter) (nonzero : value ≠ 0)
    (original : phase.value = Direction.normalizedPair value) :
    Quadrant.Contains actual.quadrant ⟨value.re, value.im⟩ := by
  have rescale := Direction.ofPair_rescale value nonzero
  change value = Pair.scale value.l1Norm (Direction.normalizedPair value) at rescale
  rewrite [← original] at rescale
  have coordinates : (⟨value.re, value.im⟩ : Point Rational) =
      Point.Vector.scale value.l1Norm ⟨phase.value.re, phase.value.im⟩ :=
    Point.ext (congrArg Pair.re rescale) (congrArg Pair.im rescale)
  rewrite [coordinates]
  exact Quadrant.contains_scale actual.quadrant _ actual.contains value.l1Norm (value.l1Norm_pos nonzero).le

/-- The retained prefix parameter is the actual radial fraction of its same original nonzero pair.

The actual positive L1 scale cancels from the two inverse-rotated
coordinates. This readback includes axes and retains both original raw
and normalized coordinate owners; it assumes no source or turn identity.
-/
theorem parameter_eq_pair (actual : Prefix source phase) (value : Pair Rational parameter) (nonzero : value ≠ 0)
    (original : phase.value = Direction.normalizedPair value) :
    actual.time = (Quadrant.unrotate actual.quadrant ⟨value.re, value.im⟩).y /
      ((Quadrant.unrotate actual.quadrant ⟨value.re, value.im⟩).x +
        (Quadrant.unrotate actual.quadrant ⟨value.re, value.im⟩).y) := by
  have rescale := Direction.ofPair_rescale value nonzero
  change value = Pair.scale value.l1Norm (Direction.normalizedPair value) at rescale
  rewrite [← original] at rescale
  have coordinates : (⟨value.re, value.im⟩ : Point Rational) =
      Point.Vector.scale value.l1Norm ⟨phase.value.re, phase.value.im⟩ :=
    Point.ext (congrArg Pair.re rescale) (congrArg Pair.im rescale)
  rewrite [coordinates, Quadrant.unrotate_scale]
  change actual.time = value.l1Norm * (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y /
    (value.l1Norm * (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).x +
      value.l1Norm * (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y)
  rewrite [show value.l1Norm * (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).x +
      value.l1Norm * (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y =
    value.l1Norm * ((Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).x +
      (Quadrant.unrotate actual.quadrant ⟨phase.value.re, phase.value.im⟩).y) by ring1,
    Fraction.Field.mul_div_mul_left_direct _ _ _ (value.l1Norm_pos nonzero).ne']
  exact actual.parameter_eq

/-- The actually selected lower-right prefix never includes the terminal positive-axis presentation.

At that endpoint the original L1 coordinate and local-sum readbacks would
force the phase to be the positive real unit point, whose actual selector
chooses quadrant zero. Other quadrant views of the positive axis remain
valid inputs to the general endpoint operation.
-/
theorem time_ne_one_of_last (actual : Prefix source phase) (last : actual.quadrant = 3) : actual.time ≠ 1 := by
  intro terminal
  have time := actual.time_eq
  rewrite [last, Quadrant.unrotate_three] at time
  change actual.time = phase.value.re at time
  have real : phase.value.re = 1 := time.symm.trans terminal
  have sum := actual.radius_eq_one
  rewrite [last, Quadrant.unrotate_three] at sum
  change -phase.value.im + phase.value.re = 1 at sum
  have imaginary : phase.value.im = 0 := by
    calc
      phase.value.im = phase.value.re - (-phase.value.im + phase.value.re) := by ring1
      _ = 1 - 1 := congrArg₂ (fun first second : Rational => first - second) real sum
      _ = 0 := by ring1
  have selected := actual.quadrant_eq
  rewrite [real, imaginary] at selected
  have zero : actual.quadrant = 0 := selected.trans (by decide)
  exact (by decide : (3 : Quadrant) ≠ 0) (last.symm.trans zero)

/-- The retained original side endpoint is precisely the same original normalized direction coordinates. -/
theorem point_eq (actual : Prefix source phase) :
    (source.curves actual.quadrant).point actual.time = ⟨phase.value.re, phase.value.im⟩ := by
  have contains : Quadrant.Contains actual.quadrant ⟨phase.value.re, phase.value.im⟩ := by
    rewrite [actual.quadrant_eq]
    exact Quadrant.select_contains _
  exact local_endpoint source phase actual.quadrant contains actual.time actual.time_eq

/-- Adopt actual original prefix caches with genuine selection, differential provenance and whole-cell admission.

Selection and parameter equations identify executable geometric operations.
Endpoint agreement follows from the original direction normalization;
clients do not supply a desired turn or integral comparison.
-/
def ofCaches (source : Source parameter) (phase : Direction parameter)
    (entry : Quadrant) (selected : entry = (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val)
    (time : Rational) (time_original : time = (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y)
    (prepared : Prepared (source.curves entry) 0 time)
    (inherited : prepared.differential = (source.preparations.get entry).differential)
    (expression : RationalPolynomial) (expression_original : expression = source.intervalExpression entry 0 time)
    (program : RefinementProgram) (admitted : program.Admits (prepared.turningCoefficient parameter)) :
    Prefix source phase := by
  have contains : Quadrant.Contains entry ⟨phase.value.re, phase.value.im⟩ := by
    rewrite [selected]
    exact Quadrant.select_contains _
  have inside := local_bounds phase entry contains
  rewrite [← time_original] at inside
  exact ⟨entry, time, prepared, expression, program,
    ⟨selected, time_original, inside, inherited, expression_original, admitted⟩⟩

section

variable (source : Source parameter) (phase : Direction parameter)
  (entry : Quadrant) (selected : entry = (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val)
  (time : Rational) (time_original : time = (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y)
  (prepared : Prepared (source.curves entry) 0 time)
  (inherited : prepared.differential = (source.preparations.get entry).differential)
  (expression : RationalPolynomial) (expression_original : expression = source.intervalExpression entry 0 time)
  (program : RefinementProgram) (admission : program.Admits (prepared.turningCoefficient parameter))

/-- Constructor projection proof for the five same original supplied cache owners. -/
private theorem ofCaches_readback_proof :
    let actual := ofCaches source phase entry selected time time_original prepared inherited
      expression expression_original program admission
    actual.quadrant = entry ∧ actual.time = time ∧ HEq actual.prepared prepared ∧
      actual.expression = expression ∧ actual.program = program := ⟨rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- The cache adopter retains the supplied quadrant, endpoint, complete preparation, expression and program.

Dependent preparation indices are retained by heterogeneous equality; no
original derivative or program is replaced by another equal construction.
-/
theorem ofCaches_readback :
    let actual := ofCaches source phase entry selected time time_original prepared inherited
      expression expression_original program admission
    actual.quadrant = entry ∧ actual.time = time ∧ HEq actual.prepared prepared ∧
      actual.expression = expression ∧ actual.program = program :=
  ofCaches_readback_proof source phase entry selected time time_original prepared inherited
    expression expression_original program admission

end

/-- Construct each original canonical prefix cache once while inheriting the same source's actual preparation.

The original quadrant selector runs once, followed by one endpoint read,
one preparation restriction, one rational expression and one admitted
program sharing the source's existing reciprocal and contraction caches.
-/
def ofDirection (source : Source parameter) (phase : Direction parameter) : Prefix source phase :=
  let selected := Quadrant.select ⟨phase.value.re, phase.value.im⟩
  let entry := selected.val
  let time := (Quadrant.unrotate entry ⟨phase.value.re, phase.value.im⟩).y
  let inside := local_bounds phase entry selected.property
  let prepared := (source.preparations.get entry).restrict 0 time
  let expression := source.intervalExpression entry 0 time
  let program := source.intervalProgram entry 0 time ⟨by decide, by decide⟩ inside prepared expression rfl
  ofCaches source phase entry rfl time rfl prepared rfl expression rfl program
    (source.interval_admitted entry 0 time ⟨by decide, by decide⟩ inside prepared expression rfl)

/-- Recover the original pair from the retained prefix point and its supplied original L1 length.

The same normalized direction and original length determine the genuine
positive endpoint weight. No radial point, programme or source observation
is reconstructed by this readback.
-/
theorem point_rescale (actual : Prefix source phase) (value : Pair Rational parameter)
    (nonzero : value ≠ 0) (original : phase.value = Direction.normalizedPair value)
    (length : Rational) (length_original : length = value.l1Norm) :
    (⟨value.re, value.im⟩ : Canonical) =
      ⟨length * ((source.curves actual.quadrant).point actual.time).re,
        length * ((source.curves actual.quadrant).point actual.time).im⟩ := by
  have rescale := Direction.ofPair_rescale value nonzero
  change value = Pair.scale value.l1Norm (Direction.normalizedPair value) at rescale
  rewrite [← original, ← length_original] at rescale
  rewrite [actual.point_eq]
  exact Purelib.Data.Gaussian.Basic.ext (congrArg Pair.re rescale) (congrArg Pair.im rescale)

/-- Read the retained quadrant directly from the same original unnormalized pair.

Strict positivity of its original L1 length preserves the selector's two
coordinate-sign tests, including the included positive-real cut.
-/
theorem quadrant_eq_pair (actual : Prefix source phase) (value : Pair Rational parameter)
    (nonzero : value ≠ 0) (original : phase.value = Direction.normalizedPair value) :
    actual.quadrant = (Quadrant.select ⟨value.re, value.im⟩).val := by
  have rescale := Direction.ofPair_rescale value nonzero
  change value = Pair.scale value.l1Norm (Direction.normalizedPair value) at rescale
  rewrite [← original] at rescale
  have coordinates : (⟨value.re, value.im⟩ : Point Rational) =
      ⟨value.l1Norm * phase.value.re, value.l1Norm * phase.value.im⟩ :=
    Point.ext (congrArg Pair.re rescale) (congrArg Pair.im rescale)
  rewrite [coordinates]
  exact actual.quadrant_eq.trans
    (Quadrant.select_diagonal ⟨phase.value.re, phase.value.im⟩ value.l1Norm value.l1Norm
      (value.l1Norm_pos nonzero) (value.l1Norm_pos nonzero)).symm

end Prefix

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
