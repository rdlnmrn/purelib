module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
import Purelib.Curves.Superelliptic.Charts.Infinity.Injectivity
public import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Finite collars of actual infinity-chart boundaries

Four positive-width parameter strips cover the entire retained boundary.
They refine the same original unit bank and share a positive quadrance
floor. Contained coherent streams therefore construct their actual affine
x and y programs, using that bank's retained caches and automatic division
preparation. The coprime infinity map identifies parameters from both channels.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}

/-- A finite square collar with its original inner radius and strict containment in the retained infinity bank. -/
@[expose] def Collar (boundary : Boundary curve sheet) : Type :=
  { geometry : Box.Square.Collar // geometry.radius = boundary.radius ∧ geometry.outerRadius < boundary.bank.radius }

namespace Collar

variable {boundary : Boundary curve sheet}

/-- The actual four-strip geometry retained by the boundary collar. -/
@[expose] def geometry (collar : Collar boundary) : Box.Square.Collar := collar.val

/-- Construct the finite collar from the retained boundary's strict source margin.

The midpoint of the original boundary and bank radii provides an outer
square strictly between them. Its four rectangular strips share the same
original inner boundary and bank; no new inverse preparation is made.
-/
def ofBoundary (boundary : Boundary curve sheet) (strict : boundary.box.StrictInterior boundary.bank.box) :
    Collar boundary := by
  have small : boundary.radius < boundary.bank.radius := strict.right.trans_eq (Fraction.Field.zero_add _)
  let outer := (boundary.radius + boundary.bank.radius) / 2
  have innerSmall : boundary.radius < outer := by
    apply (Fraction.Order.Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    have same : boundary.radius * 2 = boundary.radius + boundary.radius := by ring1
    exact same.trans_lt (Fraction.Order.Arithmetic.add_lt_add_left_direct small boundary.radius)
  have outerSmall : outer < boundary.bank.radius := by
    apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    have same : boundary.bank.radius + boundary.bank.radius = boundary.bank.radius * 2 := by ring1
    exact (Fraction.Order.Arithmetic.add_lt_add_right_direct small boundary.bank.radius).trans_eq same
  exact ⟨⟨boundary.radius, outer, boundary.radius_positive, innerSmall⟩, rfl, outerSmall⟩

/-- The constructed collar's outer radius is the midpoint of the boundary and original bank radii. -/
theorem ofBoundary_outerRadius (boundary : Boundary curve sheet)
    (strict : boundary.box.StrictInterior boundary.bank.box) :
    (ofBoundary boundary strict).geometry.outerRadius = (boundary.radius + boundary.bank.radius) / 2 := by
  rfl

/-- The retained strip in the original positive bottom-right-top-left boundary order. -/
@[expose] def box (collar : Collar boundary) (index : Fin 4) : Box := collar.geometry.box index

/-- Every retained strip has strictly positive width in both directions. -/
theorem box_proper (collar : Collar boundary) (index : Fin 4) : (collar.box index).Proper :=
  collar.geometry.box_proper index

/-- The collar's inner square is the same actual retained infinity boundary square. -/
theorem inner_eq (collar : Collar boundary) : collar.geometry.innerBox = boundary.box := by
  apply Box.ext
  · exact congrArg (fun radius => -radius) collar.property.1
  · exact collar.property.1
  · exact congrArg (fun radius => -radius) collar.property.1
  · exact collar.property.1

/-- The four retained positive-width strips cover the whole actual boundary, including its corners. -/
theorem covers (collar : Collar boundary) {point : Gaussian.Basic.Canonical}
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) :
    ∃ index : Fin 4, (collar.box index).StrictContains point :=
  collar.geometry.covers
    (Eq.mpr (congrArg (fun box => Box.Boundary.OnBoxBoundary box point) collar.inner_eq) onBoundary)

/-- Select an original strip and certify whole-width interior containment of an actual boundary point. -/
def locate (collar : Collar boundary) (point : Gaussian.Basic.Canonical)
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) :
    { index : Fin 4 // (collar.box index).StrictContains point } :=
  collar.geometry.locate point
    (Eq.mpr (congrArg (fun box => Box.Boundary.OnBoxBoundary box point) collar.inner_eq) onBoundary)

/-- The outer parameter boundary reuses the same original inverse bank at the retained larger radius. -/
@[expose] def outerBoundary (collar : Collar boundary) : Boundary curve sheet :=
  Boundary.ofBank boundary.bank boundary.bank_eq collar.geometry.outerRadius collar.geometry.outer_positive
    collar.property.2.le

/-- The actual outer boundary square is the retained collar's outer square. -/
theorem outer_box (collar : Collar boundary) : collar.outerBoundary.box = collar.geometry.outerBox := rfl

/-- Every strip parameter belongs to the same retained executable unit bank. -/
theorem bank_inside (collar : Collar boundary) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : boundary.bank.box.Contains point :=
  collar.outerBoundary.refines_bank.contains ((collar.geometry.refines_outer index).contains inside)

/-- Every strip parameter lies strictly inside the original infinity source. -/
theorem source_strict (collar : Collar boundary) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : (curve.infinityInverseCoordinates sheet).box.StrictContains point :=
  collar.outerBoundary.source_strict (collar.outerBoundary.strict_bank collar.property.2)
    ((collar.geometry.refines_outer index).contains inside)

/-- Contained parameter streams retain the same original source inclusion. -/
theorem source_inside (collar : Collar boundary) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : (curve.infinityInverseCoordinates sheet).box.Contains point :=
  (collar.source_strict index inside).contains

/-- Every point in every strip meets the same retained positive quadrance floor. -/
theorem parameter_lower (collar : Collar boundary) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : collar.geometry.neck ^ 2 ≤ Gaussian.Norm.Basic.normSq point :=
  collar.geometry.parameter_lower index inside

/-- Every retained strip parameter is nonzero by its actual uniform quadrance floor. -/
theorem parameter_nonzero (collar : Collar boundary) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : point ≠ 0 := by
  intro zero
  have bound := collar.parameter_lower index inside
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at bound
  exact (Fraction.Order.Arithmetic.pow_pos_direct collar.geometry.neck_positive 2).not_ge bound

/-- The original unit cache family and candidate apartness of one contained collar stream. -/
@[expose] def Prepared (collar : Collar boundary) (index : Fin 4) (input : GeometricApproximation)
    (inside : ∀ position, (collar.box index).Contains (input.sample position)) : Type 1 :=
  (_coordinate : boundary.bank.Progressive input (fun position => collar.bank_inside index (inside position))) ×
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process

/-- Prepare both affine channels on a whole retained strip using its common floor and the original unit bank.

The unit cache is constructed once for the actual incoming stream. Its
uniform quadrance floor prepares the same stream for repeated division;
the original bank is retained outside this request and is reused.
-/
def prepare (collar : Collar boundary) (index : Fin 4) (input : GeometricApproximation)
    (inside : ∀ position, (collar.box index).Contains (input.sample position)) : Prepared collar index input inside :=
  let coordinate := Progressive.ofInput boundary.bank input (fun position => collar.bank_inside index (inside position))
  let apart := input.possibleApart (collar.geometry.neck ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct collar.geometry.neck_positive 2)
    (fun position => collar.parameter_lower index (inside position))
  ⟨coordinate, apart⟩

/-- Compute the actual original ordinary owner at any rational point of a retained strip.

The same infinity bank supplies its original exact-point unit cache. The
point selector computes the corresponding affine fibre occurrence and both
channel comparisons without supplied ordinary labels or containments.
-/
def atPoint (collar : Collar boundary) (index : Fin 4) (point : Gaussian.Basic.Canonical)
    (inside : (collar.box index).Contains point) :
    Overlap.AtPoint curve sheet point (collar.source_inside index inside) (collar.parameter_nonzero index inside) :=
  let coordinate := Progressive.ofInput boundary.bank (GeometricApproximation.exact point)
    (fun _ => collar.bank_inside index inside)
  let original := coordinate.castCoordinates boundary.bank_eq
  (Overlap.AtPoint.prepare curve sheet point (collar.source_inside index inside)
    (collar.parameter_nonzero index inside) original 0).val

/-- The actual ordinary owner of each strip point has a positive shared neighborhood inside the same infinity source. -/
def ordinaryNeighborhood (collar : Collar boundary) (index : Fin 4) (point : Gaussian.Basic.Canonical)
    (inside : (collar.box index).Contains point) :
    (anchor : Overlap.AtPoint curve sheet point (collar.source_inside index inside)
      (collar.parameter_nonzero index inside)) × Overlap.Neighborhood anchor :=
  let anchor := collar.atPoint index point inside
  ⟨anchor, Overlap.Neighborhood.ofPoint anchor (collar.source_strict index inside)⟩

namespace Prepared

variable {collar : Collar boundary} {index : Fin 4} {input : GeometricApproximation}
  {inside : ∀ position, (collar.box index).Contains (input.sample position)}

/-- The same retained incoming-stream cache transported to its original curve preparation. -/
@[expose] def coordinate (prepared : Prepared collar index input inside) :
    (curve.infinityInverseCoordinates sheet).Progressive input
      (fun position => collar.source_inside index (inside position)) :=
  prepared.1.castCoordinates boundary.bank_eq

/-- The original stream's retained division preparation, paid by the entire strip. -/
@[expose] def apart (prepared : Prepared collar index input inside) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process :=
  prepared.2

/-- Reuse the complete original cache and division certificate after transport to an equal input in another strip.

Equality identifies the full incoming geometric program. The new strip's
containment proofs change only its certified view; both retained data fields
come directly from the original preparation, without rebuilding either one.
-/
@[expose] def castInput (prepared : Prepared collar index input inside) (otherIndex : Fin 4)
    (otherInput : GeometricApproximation) (same : input = otherInput)
    (otherInside : ∀ position, (collar.box otherIndex).Contains (otherInput.sample position)) :
    Prepared collar otherIndex otherInput otherInside := by
  cases same
  exact ⟨prepared.1, prepared.2⟩

/-- Reframing the same input in another strip retains the complete original progressive cache. -/
theorem castInput_cache (prepared : Prepared collar index input inside) (otherIndex : Fin 4)
    (otherInside : ∀ position, (collar.box otherIndex).Contains (input.sample position)) :
    (prepared.castInput otherIndex input rfl otherInside).1 = prepared.1 := rfl

/-- Equal-input transport preserves the full original progressive cache, including its dependent input index. -/
theorem castInput_cache_heq (prepared : Prepared collar index input inside) (otherIndex : Fin 4)
    (otherInput : GeometricApproximation) (same : input = otherInput)
    (otherInside : ∀ position, (collar.box otherIndex).Contains (otherInput.sample position)) :
    HEq (prepared.castInput otherIndex otherInput same otherInside).1 prepared.1 := by
  cases same
  rfl

/-- Reframing the same input in another strip retains its actual division certificate. -/
theorem castInput_apart (prepared : Prepared collar index input inside) (otherIndex : Fin 4)
    (otherInside : ∀ position, (collar.box otherIndex).Contains (input.sample position)) :
    (prepared.castInput otherIndex input rfl otherInside).apart = prepared.apart := rfl

/-- The actual affine x program of the original retained parameter stream. -/
@[expose] def base (prepared : Prepared collar index input inside) : CoherentNamed :=
  progressiveBase curve input prepared.apart

/-- The actual affine y program using the same retained unit cache and parameter stream. -/
@[expose] def value (prepared : Prepared collar index input inside) : CoherentNamed :=
  progressiveValue curve sheet input (fun position => collar.source_inside index (inside position))
    prepared.coordinate prepared.apart

/-- The whole-strip affine programs satisfy the original displayed curve equation. -/
def equation (prepared : Prepared collar index input inside) :
    NamedEquivalent (Power.positivePower prepared.value (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial prepared.base).name :=
  progressiveEquation curve sheet input (fun position => collar.source_inside index (inside position))
    prepared.coordinate prepared.apart

/-- Equivalent collar streams preserve both actual affine channels and the original infinity owner bank. -/
def respects (first : Prepared collar index input inside)
    {otherCollar : Collar boundary} {otherIndex : Fin 4} {otherInput : GeometricApproximation}
    {otherInside : ∀ position, (otherCollar.box otherIndex).Contains (otherInput.sample position)}
    (second : Prepared otherCollar otherIndex otherInput otherInside)
    (parameters : Equivalent input.toApproximation otherInput.toApproximation) :
    NamedEquivalent first.base.name second.base.name × NamedEquivalent first.value.name second.value.name :=
  ⟨progressiveBase_respects curve input otherInput first.apart second.apart parameters,
    progressiveValue_respects curve sheet input otherInput first.coordinate second.coordinate
      first.apart second.apart parameters⟩

end Prepared

/-- Both actual affine channels identify the original parameters even when they belong to different retained strips. -/
def parameters_equivalent {curve : CoprimeCurve sheets} {boundary : Boundary curve.toCurve sheet}
    {firstCollar secondCollar : Collar boundary} {firstIndex secondIndex : Fin 4}
    {firstInput secondInput : GeometricApproximation}
    {firstInside : ∀ position, (firstCollar.box firstIndex).Contains (firstInput.sample position)}
    {secondInside : ∀ position, (secondCollar.box secondIndex).Contains (secondInput.sample position)}
    (first : Prepared firstCollar firstIndex firstInput firstInside)
    (second : Prepared secondCollar secondIndex secondInput secondInside)
    (bases : NamedEquivalent first.base.name second.base.name)
    (values : NamedEquivalent first.value.name second.value.name) :
    Equivalent firstInput.toApproximation secondInput.toApproximation :=
  parameters_equivalent_of_affine curve.toCurve sheet firstInput secondInput first.coordinate second.coordinate
    first.apart second.apart bases values

end Collar

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
