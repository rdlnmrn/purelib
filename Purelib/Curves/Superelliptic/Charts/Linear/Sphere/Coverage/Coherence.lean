module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Coverage
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Curves.Superelliptic.Charts.Linear.Images
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic

/-! Comparisons of independently retained linear atlas point queries and named-point requests. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Projective.Line.Gaussian.Proj (affine_hasNonzeroCoordinate equivalent_trans)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree}

namespace PointQuery

variable {point : Canonical}

/-- The original two affine image names of the selected face.

A finite point reads its retained terminal. A fan point reads its
original inverse affine images and their own retained arithmetic states.
-/
@[expose] def affineImages (query : saved.PointQuery point) : CoherentNamed × CoherentNamed :=
  Sum.elim (fun (branch : FiniteBranch saved point) => branch.terminal.image)
    (fun (branch : FanBranch saved point) => branch.2.2.val.images.names.image) query

/-- Both face images agree with the same terminal retained by the original point query. -/
def affineImages_equivalent_terminal (query : saved.PointQuery point) :
    NamedEquivalent query.affineImages.1.name query.terminal.image.1.name ×
      NamedEquivalent query.affineImages.2.name query.terminal.image.2.name :=
  Sum.rec (motive := fun actual : saved.PointQuery point =>
      NamedEquivalent actual.affineImages.1.name actual.terminal.image.1.name ×
        NamedEquivalent actual.affineImages.2.name actual.terminal.image.2.name)
    (fun (_branch : FiniteBranch saved point) => ⟨NamedEquivalent.refl _, NamedEquivalent.refl _⟩)
    (fun (branch : FanBranch saved point) => branch.2.2.val.equivalent) query

/-- The selected face's actual projective ordinate represents the supplied affine point.

The fan case uses the supplied original input apartness and the saved
reciprocal readback, so the comparison retains its physical projective
coordinate without dividing at the apex.
-/
theorem faceOrdinate_equivalent_affine (query : saved.PointQuery point) :
    (saved.faceOrdinate query.faceIndex query.faceClocks).Equivalent (Proj.affine point) := by
  change Sum (FiniteBranch saved point) (FanBranch saved point) at query
  cases query with
  | inl branch =>
    let selected := branch.1
    let reading := branch.2.val
    have physical := reading.point_eq.symm.trans branch.2.property
    change (saved.faceOrdinate (Sphere.finiteIndex selected.1) (finiteClocks selected)).Equivalent (Proj.affine point)
    rewrite [saved.faceOrdinate_finite, physical]
    exact Proj.Equivalent.refl _
  | inr branch =>
    let selected := branch.1
    let reading := branch.2.1.val
    have reciprocal : saved.fanPoint selected.1 (fanClocks selected).1 (fanClocks selected).2 = point⁻¹ :=
      reading.point_eq.symm.trans branch.2.1.property
    have inputRead : reading.input.sample 0 = point⁻¹ :=
      (reading.input_sample 0).trans branch.2.1.property
    have nonzero : point ≠ 0 := fun zero =>
      reading.input.sample_nonzero branch.2.2.val.sourceApart 0 (inputRead.trans
        ((congrArg (fun value : Canonical => value⁻¹) zero).trans
          ((Gaussian.Field.inv_eq 0).trans Gaussian.Field.inv_zero)))
    change (saved.faceOrdinate (Sphere.infinityIndex selected.1) (fanClocks selected)).Equivalent (Proj.affine point)
    rewrite [saved.faceOrdinate_fan, reciprocal]
    change (1 : Canonical) * 1 = point * point⁻¹
    exact (Gaussian.Basic.one_mul 1).trans (Canonical.mul_inv_cancel point nonzero).symm

variable {firstPoint secondPoint : Canonical}

/-- Compare both original native images of two retained queries at the same affine point.

The retained terminals supply the independent-clock comparison. Each
original face image is compared to its own terminal and keeps its own
source and arithmetic state.
-/
def affineImages_equivalent (first : saved.PointQuery firstPoint) (second : saved.PointQuery secondPoint)
    (same : firstPoint = secondPoint) :
    NamedEquivalent first.affineImages.1.name second.affineImages.1.name ×
      NamedEquivalent first.affineImages.2.name second.affineImages.2.name :=
  let firstImages := first.affineImages_equivalent_terminal
  let secondImages := second.affineImages_equivalent_terminal
  let terminals := Progressive.Terminal.equivalent_of_samples
    (data := saved.data) (center := saved.data.point) (exponent := sheets)
    first.input second.input first.terminal second.terminal
    (fun stage => (first.input_sample stage).trans (same.trans (second.input_sample stage).symm))
  ⟨firstImages.1.trans (terminals.1.trans secondImages.1.symm),
    firstImages.2.trans (terminals.2.trans secondImages.2.symm)⟩

section SharedSide

variable (occurrence : Fin 6 × Fin 3) (time : UnitParameter)
  (first : saved.PointQuery firstPoint) (second : saved.PointQuery secondPoint)

variable (firstFace : first.faceIndex = occurrence.1)
  (firstClocks : first.faceClocks = sideClocks occurrence.2 time)
  (secondFace : let route := Sphere.sidePair occurrence
    second.faceIndex = (Sphere.pairOccurrence route.1 (!route.2)).1)
  (secondClocks : let route := Sphere.sidePair occurrence
    let mate := Sphere.pairOccurrence route.1 (!route.2)
    second.faceClocks = sideClocks mate.2 (reverseTime time))

include occurrence time first second firstFace firstClocks secondFace secondClocks in
/-- Two actual selected affine queries at opposite native side clocks represent the same physical point.

The proof uses the original signed side router and the affine and
reciprocal reads of the supplied queries. It consumes only their selected
face and clock identities, deriving the equality of their ordinates.
-/
theorem point_eq_of_side : firstPoint = secondPoint := by
  have original := SphereContact.sideOrdinate_equivalent saved occurrence time
  have source := congrArg₂ saved.faceOrdinate firstFace firstClocks
  have mate := congrArg₂ saved.faceOrdinate secondFace secondClocks
  have same : (saved.faceOrdinate first.faceIndex first.faceClocks).Equivalent
      (saved.faceOrdinate second.faceIndex second.faceClocks) :=
    Eq.mpr (congrArg₂ Proj.Equivalent source mate) original
  have firstRead := first.faceOrdinate_equivalent_affine
  have secondRead := second.faceOrdinate_equivalent_affine
  have firstValid := saved.faceOrdinate_valid first.faceIndex first.faceClocks
  have secondValid := saved.faceOrdinate_valid second.faceIndex second.faceClocks
  have compared := equivalent_trans
    (equivalent_trans (Proj.Equivalent.symm firstRead) same firstValid secondValid)
    secondRead secondValid (affine_hasNonzeroCoordinate secondPoint)
  change firstPoint * 1 = secondPoint * 1 at compared
  exact (Gaussian.Basic.mul_one firstPoint).symm.trans
    (compared.trans (Gaussian.Basic.mul_one secondPoint))

include occurrence time firstFace firstClocks secondFace secondClocks in
/-- Compare both native image names of the two retained affine queries across their original signed contact.

The first query keeps its supplied local clock. The second query keeps the
other occurrence at the reversed local clock. The image comparison
consumes their existing outputs and derives the physical point agreement
from those clock and face readbacks.
-/
def affineImages_equivalent_of_side :
    NamedEquivalent first.affineImages.1.name second.affineImages.1.name ×
      NamedEquivalent first.affineImages.2.name second.affineImages.2.name :=
  first.affineImages_equivalent second
    (point_eq_of_side occurrence time first second firstFace firstClocks secondFace secondClocks)

end SharedSide

end PointQuery

/-- The original fan apex reads the genuine projective point at infinity. -/
theorem faceOrdinate_apex (saved : LinearCharts curve degree) (side : Fin 4) (inner : UnitParameter) :
    saved.faceOrdinate (Sphere.infinityIndex side) (apexClock, inner) = Proj.omega :=
  (saved.faceOrdinate_fan side (apexClock, inner)).trans
    (congrArg (fun value : Canonical => (⟨1, value⟩ : GaussianLine)) (saved.fan_apex side inner))

namespace PointRequest

variable {x y : CoherentNamed}
  {firstMin firstInputLeft firstInputRight secondMin secondInputLeft secondInputRight : Nat}
  {firstTarget secondTarget : Rational}
  {firstXLeft firstXRight firstYLeft firstYRight secondXLeft secondXRight secondYLeft secondYRight : Nat}

/-- The actual terminals selected by two paid requests for the same named point compare in both channels.

The two requests may select different faces and different numerical
ordinates. Their original comparisons use the same x and y names as
middle programs, preserving both actual selected terminal samplers and
outer starts. The two tolerances remain independent.
-/
def compareTerminals
    (first : saved.PointRequest x y firstMin firstInputLeft firstInputRight firstTarget
      firstXLeft firstXRight firstYLeft firstYRight)
    (second : saved.PointRequest x y secondMin secondInputLeft secondInputRight secondTarget
      secondXLeft secondXRight secondYLeft secondYRight) :
    Comparison (Name.Sampling.approximation first.query.terminal.image.1.name)
      (Name.Sampling.approximation second.query.terminal.image.1.name)
      firstXLeft secondXLeft (2 * (firstTarget + secondTarget)) ×
    Comparison (Name.Sampling.approximation first.query.terminal.image.2.name)
      (Name.Sampling.approximation second.query.terminal.image.2.name)
      firstYLeft secondYLeft (2 * (firstTarget + secondTarget)) :=
  let left := first.affineComparisons
  let right := second.affineComparisons
  ⟨left.1.trans right.1.symm, left.2.trans right.2.symm⟩

end PointRequest

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
