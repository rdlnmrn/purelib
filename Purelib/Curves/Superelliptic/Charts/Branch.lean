module

public import Purelib.Curves.Superelliptic.Branches
import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
public import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
public import Purelib.RootIsolation.Track.Inverse
public import Purelib.Data.Vector.Dependent
public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
public import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Bezout
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Coordinate neighborhoods of the original superelliptic branch occurrences

The complete original branch-root result remains the owner of this family.
Its exact linear terminal supplies an affine inverse; higher degrees reuse
the original indexed winding boxes and one retained derivative certificate.
Every coordinate neighborhood contains zero and solves the actual curve
equation using the original polynomial and sheet count.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The original curve's derivative-separation certificate on its original root-isolation ambient square. -/
@[expose] def Curve.branchSeparation {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial
      (largeSquareBox curve.polynomial) :=
  Dense.Gaussian.Derivative.Separation.Bezout.ofSquarefree curve.squarefree
    (largeSquareBox curve.polynomial)

namespace Branches

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  (curve : Curve sheets DegreeShape)

/-- The retained original numerical preparation belonging to a complete branch-root result.

The affine terminal needs no inverse separation. Higher-degree families
keep the original enclosing box and derivative certificate as executable
data, with literal identities to their original computed values.
-/
@[expose] def Preparation : FTA.Positive.CCL.Basic.PositiveResult curve.polynomial → Type
  | .terminal _ _ => PUnit
  | .higher _ _ =>
      (_ambient : {ambient : Box // ambient = largeSquareBox curve.polynomial}) ×
        {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial
          (largeSquareBox curve.polynomial) //
          separation = curve.branchSeparation}

namespace Preparation

/-- Cache the original enclosing box and derivative certificate once for the same original higher-degree root family.

The exact affine terminal retains no unnecessary numerical preparation.
Every higher-degree inverse and its later coordinate requests consume the
same actual certificate, preserving its original polynomial and box.
-/
@[expose] def ofRoots : (roots : FTA.Positive.CCL.Basic.PositiveResult curve.polynomial) → Preparation curve roots
  | .terminal _ _ => .unit
  | .higher _ _ =>
      let ambient := largeSquareBox curve.polynomial
      let separation := Dense.Gaussian.Derivative.Separation.Bezout.ofSquarefree curve.squarefree ambient
      ⟨⟨ambient, rfl⟩, separation, rfl⟩

end Preparation

/-- The retained coordinate data belonging to the original complete branch-root result.

The linear case retains the original exact coefficient record through a
universe lift. The higher-degree case stores a materialized dependent vector
of the original track neighborhoods, with their original ambient derivative
and Taylor bounds. Lookup does not reconstruct that vector.
-/
@[expose] def Realization : (roots : FTA.Positive.CCL.Basic.PositiveResult curve.polynomial) →
    Preparation curve roots → Type 1
  | .terminal _ _, _ => ULift (Dense.Gaussian.Roots.Linear.RootData curve.polynomial)
  | .higher roots _, preparation => Data.Vector.DependentVector fun index : Fin curve.polynomial.natDegree =>
      Track.Inverse.Neighborhood (roots.trackAt index) preparation.2.val

namespace Realization

/-- Construct branch inverse neighborhoods from the exact original complete root result.

The original root result, ambient derivative certificate and Taylor bound
are retained outside the entry-producing function. Each original track
refines its own occurrence once to pay that same inverse Taylor budget.
-/
@[expose] def ofRoots : (roots : FTA.Positive.CCL.Basic.PositiveResult curve.polynomial) →
    (preparation : Preparation curve roots) → Realization curve roots preparation
  | .terminal _ degree, _ => ⟨Dense.Gaussian.Roots.Linear.rootData degree⟩
  | .higher roots degree, preparation =>
      let ambient := preparation.1.val
      let retained := preparation.2.val
      let remainder := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial ambient
      have remainder_eq : remainder = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial
          (largeSquareBox curve.polynomial) :=
        congrArg (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial) preparation.1.property
      have ambient_eq : ambient = largeSquareBox curve.polynomial :=
        preparation.1.property
      let prepare := ambient_eq ▸ (@Track.Inverse.Neighborhood.ofBound curve.polynomial ambient)
      Data.Vector.DependentVector.ofFn fun index =>
        prepare (roots.trackAt index) curve.nonzero degree retained remainder remainder_eq

end Realization

set_option genInjectivity false in
/-- The complete original branch-root family equipped with its own coordinate neighborhoods.

The original positive-degree root result is retained as a field. Its actual
constructor determines the realization type, preserving the exact terminal
or complete indexed winding family rather than substituting new owners.
-/
structure Neighborhoods where
  /-- The original positive sheet count admits its retained power coordinate. -/
  sheetsPositive : 0 < sheets
  /-- The original complete branch-root result of the same curve polynomial. -/
  roots : FTA.Positive.CCL.Basic.PositiveResult curve.polynomial
  /-- The original common enclosing box and derivative certificate retained outside all inverse requests. -/
  preparation : Preparation curve roots
  /-- Coordinate data belonging to those same retained branches and cached original derivative certificate. -/
  realization : Realization curve roots preparation

constructive_injectivity Neighborhoods

namespace Neighborhoods

variable {curve}

/-- Read the same cached root-isolation ambient of an original higher-degree branch family. -/
@[expose] def ambient (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) : Box := by
  cases neighborhoods with
  | mk _positive roots preparation _realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact preparation.1.val

/-- The retained higher-degree ambient has the original polynomial's exact coefficient-bound identity. -/
theorem ambient_eq (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    neighborhoods.ambient higher = largeSquareBox curve.polynomial := by
  cases neighborhoods with
  | mk _positive roots preparation _realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact preparation.1.property

/-- Read the original cached derivative-separation certificate of a higher-degree branch family.

The retained complete root result determines this same preparation before
any branch inverse is built. Reading it preserves the original polynomial
and ambient owner and performs no new separation computation.
-/
@[expose] def separation (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial
      (largeSquareBox curve.polynomial) := by
  cases neighborhoods with
  | mk _positive roots preparation _realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact preparation.2.val

/-- The retained higher-degree separation is the original curve's complete cached certificate. -/
theorem separation_eq (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    neighborhoods.separation higher = curve.branchSeparation := by
  cases neighborhoods with
  | mk _positive roots preparation _realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact preparation.2.property

/-- Read the original cached ambient Taylor coefficient of one retained higher-degree branch inverse.

The complete original realization stores this coefficient before its
source is refined. Reading it preserves that same branch occurrence and
performs no polynomial coefficient fold or root preparation.
-/
@[expose] def sourceTaylor (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) : Fraction.Rational := by
  cases neighborhoods with
  | mk _positive roots _preparation realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact (realization.get index).remainder

/-- The retained source Taylor coefficient is the original fold on the same curve polynomial and ambient. -/
theorem sourceTaylor_eq (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) :
    neighborhoods.sourceTaylor higher index =
      Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial
        (largeSquareBox curve.polynomial) := by
  cases neighborhoods with
  | mk _positive roots _preparation realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact (realization.get index).remainder_eq

/-- Every original higher-degree branch retains a positive ambient Taylor coefficient. -/
theorem sourceTaylor_positive (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) : 0 < neighborhoods.sourceTaylor higher index := by
  rewrite [neighborhoods.sourceTaylor_eq higher index]
  exact Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _

/-- The fixed positive coordinate square used by an exact affine branch inverse. -/
@[expose] def linearBox : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 (1 / 4) (by decide)

/-- The actual positive coordinate square of one original indexed branch occurrence. -/
@[expose] def box (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) : Box :=
  match neighborhoods with
  | ⟨_, .terminal _ _, _, _⟩ => linearBox
  | ⟨_, .higher _ _, _, realization⟩ => (realization.get index).fibre.powerBox

/-- Every original branch coordinate neighborhood is proper. -/
theorem box_proper (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    (neighborhoods.box index).Proper := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact Box.Square.Centered.centeredSquare_proper 0 (by decide)
      | higher _ _ => exact (realization.get index).fibre.powerBox_proper

/-- The ramification coordinate zero lies inside every retained branch neighborhood. -/
theorem zero_inside (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    (neighborhoods.box index).Contains 0 := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le (by decide)
          rw [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_zero]
          exact Arithmetic.sq_nonneg_direct _
      | higher _ _ => exact (realization.get index).fibre.powerBox_zero_inside

/-- The retained half-width of one original branch parameter square. -/
@[expose] def radius (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational :=
  match neighborhoods with
  | ⟨_, .terminal _ _, _, _⟩ => 1 / 4
  | ⟨_, .higher _ _, _, realization⟩ => (realization.get index).fibre.radius / 2

/-- Every retained branch parameter half-width is strictly positive. -/
theorem radius_positive (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    0 < neighborhoods.radius index := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => change (0 : Fraction.Rational) < 1 / 4; decide
      | higher _ _ =>
          exact Fraction.Order.Field.div_pos_direct (realization.get index).fibre.radius_positive (by decide)

/-- The original branch box is the centered square with its same retained half-width. -/
theorem box_eq_centeredBox (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    neighborhoods.box index = Box.Square.Centered.BoxTransport.centeredBox 0 (neighborhoods.radius index)
      (neighborhoods.radius_positive index).le := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => rfl
      | higher _ _ => rfl

/-- A sufficiently small actual sheet power places its parameter in the original branch chart.

The norm bound uses the original positive sheet count and the retained
parameter half-width. Comparing positive rational powers recovers the
parameter quadrance without selecting a root or another branch owner.
-/
theorem contains_of_power_normSq_le (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    {parameter : Gaussian.Basic.Canonical}
    (bounded : Gaussian.Norm.Basic.normSq (parameter ^ sheets) ≤ (neighborhoods.radius index ^ 2) ^ sheets) :
    (neighborhoods.box index).Contains parameter := by
  rw [neighborhoods.box_eq_centeredBox index]
  exact Box.Square.Centered.centeredBox_contains_of_power_normSq_le
    neighborhoods.sheetsPositive (neighborhoods.radius_positive index).le bounded

/-- The positive residual allowance for both a branch's polynomial value and its sampled sheet-power error. -/
@[expose] def powerAllowance (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := (neighborhoods.radius index ^ 2) ^ sheets / 4

/-- Every original branch power-error allowance is strictly positive. -/
theorem powerAllowance_positive (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    0 < neighborhoods.powerAllowance index :=
  Fraction.Order.Field.div_pos_direct
    (Arithmetic.pow_pos_direct
      (Arithmetic.pow_pos_direct (neighborhoods.radius_positive index) 2) sheets) (by decide)

/-- Every original branch power allowance pays the retained derivative-separation threshold.

The positive parameter radius is half the same inverse target radius.
Its squared positive power and division by four can only decrease that
radius, whose original preparation already pays the derivative threshold.
-/
theorem powerAllowance_le_threshold (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (index : Fin curve.polynomial.natDegree) :
    neighborhoods.powerAllowance index ≤ (neighborhoods.separation higher).threshold := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ =>
          let retained := (realization.get index).fibre
          have halfNonnegative : 0 ≤ retained.radius / 2 :=
            (Fraction.Order.Field.div_pos_direct retained.radius_positive (by decide)).le
          have halfLe := Fraction.Order.Field.divide_le_self retained.radius_positive.le
            (by decide : (1 : Fraction.Rational) ≤ 2)
          have halfLeOne := halfLe.trans (retained.radius_quarter.trans (by decide : (1 / 4 : Fraction.Rational) ≤ 1))
          have squareLe := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
            halfNonnegative halfLeOne (by decide : 0 < 2)
          have powered := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
            (Arithmetic.sq_nonneg_direct (retained.radius / 2))
            (squareLe.trans halfLeOne) positive
          have divided := Fraction.Order.Field.divide_le_self
            (Arithmetic.pow_nonneg_direct
              (Arithmetic.sq_nonneg_direct (retained.radius / 2)) sheets)
            (by decide : (1 : Fraction.Rational) ≤ 4)
          exact divided.trans (powered.trans (squareLe.trans (halfLe.trans
            (retained.radius_derivative.trans (Fraction.Order.Field.divide_le_self
              preparation.2.val.threshold_pos.le (by decide : (1 : Fraction.Rational) ≤ 8))))))

/-- A bounded polynomial target and paid sheet-power residual place a sample in its original branch chart.

Both quadrance bounds use the same retained allowance. Their scalar sum
bounds the actual sheet power by the original parameter radius raised to
that power; the positive sheet count then recovers parameter containment.
-/
theorem contains_of_residual_le (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    {parameter target : Gaussian.Basic.Canonical}
    (targetBound : Gaussian.Norm.Basic.normSq target ≤ neighborhoods.powerAllowance index)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - target) ≤ neighborhoods.powerAllowance index) :
    (neighborhoods.box index).Contains parameter := by
  rw [neighborhoods.box_eq_centeredBox index]
  exact Box.Square.Centered.centeredBox_contains_of_power_residual_le
    neighborhoods.sheetsPositive (neighborhoods.radius_positive index).le targetBound residual

/-- Read the actual original branch inverse at the displayed coordinate and original sheet power. -/
@[expose] def value (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains point) : CoherentNamed := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact CoherentNamed.Coherence.exact (realization.down.inverseAt terminal.point (point ^ sheets))
      | higher _ _ => exact (realization.get index).fibre.powerValue ⟨sheets, positive⟩ point inside

/-- The retained inverse in every branch neighborhood satisfies the actual original superelliptic curve equation. -/
@[expose] def value_equation (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval curve.polynomial (neighborhoods.value index point inside)).name
      (Name.Basic.Named.exact (point ^ sheets)) := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          have equation := Horner.polynomialEval_exact curve.polynomial
            (realization.down.inverseAt terminal.point (point ^ sheets))
          rw [realization.down.eval_inverseAt terminal.point terminal.eval_point] at equation
          exact equation
      | higher _ _ => exact (realization.get index).fibre.powerValue_equation ⟨sheets, positive⟩ point inside

/-- The original retained coordinate data at one branch point.

A higher-degree occurrence uses its exact original fibre coordinate, including
its cached samples and prepared derivative. The affine terminal needs no
additional root computation: its original center and coefficient are already
retained by the neighborhood family.
-/
@[expose] def CoordinateData (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains point) : Type 1 := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact PUnit
      | higher _ _ =>
          exact Owner.Local.Fibre.Neighborhood.Coordinate (realization.get index).fibre (point ^ sheets)
            ((realization.get index).fibre.power_inside ⟨sheets, positive⟩ point inside)

set_option genInjectivity false in
/-- One original branch inverse coordinate retaining its complete original data.

The original neighborhood family, branch index and point remain indices.
Higher-degree coordinates retain their original sample cache and prepared
source derivative. The affine terminal uses the original center and leading
coefficient already retained by that same family.
-/
structure Coordinate (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains point) where
  /-- Complete coordinate data belonging to the same original branch occurrence. -/
  original : CoordinateData neighborhoods index point inside

constructive_injectivity Coordinate

namespace Coordinate

variable {neighborhoods : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {point : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains point}

/-- Read the inverse name from the same retained original branch coordinate. -/
@[expose] def value (coordinate : Coordinate neighborhoods index point inside) : CoherentNamed := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact CoherentNamed.Coherence.exact (realization.down.inverseAt terminal.point (point ^ sheets))
      | higher _ _ => exact coordinate.original.value

/-- The retained coordinate has the family's original inverse name. -/
theorem value_eq (coordinate : Coordinate neighborhoods index point inside) :
    coordinate.value = neighborhoods.value index point inside := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => rfl
      | higher _ _ =>
          exact Owner.Local.Fibre.Neighborhood.Coordinate.value_eq
            (neighborhood := (realization.get index).fibre)
            (inside := (realization.get index).fibre.power_inside ⟨sheets, _positive⟩ point inside) coordinate.original

/-- The same retained original inverse satisfies its actual positive-sheet curve equation. -/
@[expose] def value_equation (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent (Horner.polynomialEval curve.polynomial coordinate.value).name
      (Name.Basic.Named.exact (point ^ sheets)) := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          have equation := Horner.polynomialEval_exact curve.polynomial
            (realization.down.inverseAt terminal.point (point ^ sheets))
          rw [realization.down.eval_inverseAt terminal.point terminal.eval_point] at equation
          exact equation
      | higher _ _ =>
          exact Owner.Local.Fibre.Neighborhood.Coordinate.value_equation
            (neighborhood := (realization.get index).fibre)
            (inside := (realization.get index).fibre.power_inside ⟨sheets, _positive⟩ point inside) coordinate.original

/-- Read the prepared actual curve derivative from the same original retained coordinate. -/
@[expose] def derivative (coordinate : Coordinate neighborhoods index point inside) : CoherentNamed := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact CoherentNamed.Coherence.exact realization.down.leading
      | higher _ _ => exact coordinate.original.derivative

/-- The original retained derivative has division-safe whole-ball apartness. -/
@[expose] def apart (coordinate : Coordinate neighborhoods index point inside) :
    Name.Basic.Named.Apart coordinate.derivative.name := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact Name.Apart.Exact.exactApart realization.down.leading realization.down.leadingNonzero
      | higher _ _ => exact coordinate.original.apart

/-- The same prepared derivative agrees with actual curve-derivative evaluation at the retained inverse. -/
@[expose] def derivative_equation (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent (Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial)
      coordinate.value).name coordinate.derivative.name := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          have equation := Horner.polynomialEval_exact (Dense.Gaussian.GCD.derivative curve.polynomial)
            (realization.down.inverseAt terminal.point (point ^ sheets))
          rw [realization.down.derivative_eval] at equation
          exact equation
      | higher _ _ =>
          exact Owner.Local.Fibre.Neighborhood.Coordinate.derivative_equation
            (neighborhood := (realization.get index).fibre)
            (inside := (realization.get index).fibre.power_inside ⟨sheets, _positive⟩ point inside) coordinate.original

/-- Form the reciprocal of the actual derivative at the same original branch inverse coordinate. -/
@[expose] def inverseDerivative (coordinate : Coordinate neighborhoods index point inside) : CoherentNamed :=
  CoherentNamed.div (CoherentNamed.Coherence.exact 1) coordinate.derivative coordinate.apart

/-- The reciprocal cancels actual original curve-derivative evaluation at the retained branch coordinate. -/
@[expose] def inverseDerivative_mul_eval (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent
      (CoherentNamed.mul coordinate.inverseDerivative
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.value)).name
      (Name.Basic.Named.exact 1) :=
  (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects coordinate.inverseDerivative
    coordinate.inverseDerivative (Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial)
      coordinate.value) coordinate.derivative (NamedEquivalent.refl coordinate.inverseDerivative.name)
      coordinate.derivative_equation).trans
        (Division.Cancellation.reciprocal_mul_cancel coordinate.derivative coordinate.apart)

end Coordinate

/-- Prepare one original branch inverse and its derivative, including the exact degree-one terminal.

Higher-degree coordinates retain their complete original persistent sample
cache and prepared derivative together. The affine terminal consumes its
original center and nonzero leading coefficient without another isolation.
-/
@[expose] def coordinate (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains point) :
    Coordinate neighborhoods index point inside := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact ⟨.unit⟩
      | higher _ _ => exact ⟨(realization.get index).fibre.powerCoordinate ⟨sheets, positive⟩ point inside⟩

/-- Construct branch-coordinate neighborhoods on the original curve with its original degree-shape evidence.

The positive-degree and sheet-count witnesses justify the same finite root
construction for both unrestricted power curves and retained genus-indexed
double covers. The original curve remains the nominal family parent.
-/
@[expose] def ofCurve (curve : Curve sheets DegreeShape) (degreePositive : 0 < curve.polynomial.natDegree)
    (sheetsPositive : 0 < sheets) : Neighborhoods curve :=
  let roots := curve.branchRoots degreePositive
  let preparation := Preparation.ofRoots curve roots
  { sheetsPositive := sheetsPositive
    roots := roots
    preparation := preparation
    realization := Realization.ofRoots curve roots preparation }

/-- The shared constructor retains the exact original complete branch-root result and its supplied degree evidence. -/
theorem ofCurve_roots (curve : Curve sheets DegreeShape) (degreePositive : 0 < curve.polynomial.natDegree)
    (sheetsPositive : 0 < sheets) :
    (ofCurve curve degreePositive sheetsPositive).roots = curve.branchRoots degreePositive := rfl

end Neighborhoods

end Branches

/-- Construct coordinate neighborhoods for all original branches using only the retained curve input.

The original complete root-isolation result is computed once and retained.
The exact linear terminal and higher-degree source occurrences pass through
the same indexed neighborhood interface and original curve equation.
-/
@[expose] def Curve.branchNeighborhoods {sheets : Nat} (curve : Curve sheets) : Branches.Neighborhoods curve :=
  Branches.Neighborhoods.ofCurve curve curve.degreePositive curve.rootDegree.positive

/-- The constructed neighborhood family retains the exact original automatic branch-root result. -/
theorem Curve.branchNeighborhoods_roots {sheets : Nat} (curve : Curve sheets) :
    curve.branchNeighborhoods.roots = curve.branchRoots curve.degreePositive := rfl

end Purelib.Curves.Superelliptic
