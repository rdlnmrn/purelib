module

import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Charts.Linear.Images
public import Purelib.Geometry.Rational.Box.Square.Collar.Reciprocal
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# The original finite terminal on a reciprocal infinity boundary

One retained finite sheet stream supplies its original unit-clock square
readings and finite linear terminal. Its boundary quadrance pays a reciprocal
stream in the original infinity collar. The same saved inverse and paired
image compare to both channels of that finite terminal, through the actual
twice-reciprocal stream and the original linear polynomial equation.
An independently sampled finite input can instead be compared operationally
to the same saved source, retaining both original image channels.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Geometry.Rational
open Branches.Neighborhoods (Progressive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
  {prepared : RootProducts curve}

/-- The original per-stage unit clocks reading one fixed side of the reciprocal source square.

The subtype retains the supplied clock function itself. Its scalar readback
identifies each actual sheet observation with the original square side;
there is no selected completed point or additional sheet family.
-/
@[expose] def BoundarySource (collar : Box.Square.Collar) (side : Fin 4)
    (source : GeometricApproximation) : Type :=
  {clocks : Nat → {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1} //
    ∀ stage, source.sample stage = Box.Square.edgePoint collar.reciprocalRadius side (clocks stage).val}

namespace BoundarySource

variable {collar : Box.Square.Collar} {side : Fin 4} {source : GeometricApproximation}

/-- Read the same supplied unit-clock function. -/
@[expose] def clocks (boundary : BoundarySource collar side source) :
    Nat → {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1} := boundary.val

/-- Each saved source observation is the original edge point at its same unit clock. -/
theorem sample (boundary : BoundarySource collar side source) (stage : Nat) :
    source.sample stage = Box.Square.edgePoint collar.reciprocalRadius side (boundary.clocks stage).val :=
  boundary.property stage

/-- The original square-boundary quadrance supplies apartness for every same-source candidate.

The positive floor is the squared reciprocal collar radius. The original
boundary norm theorem is transported only along the scalar sample readback;
no second observation, root isolation or finite request search is performed.
-/
private def prepareApart (collar : Box.Square.Collar) (source : GeometricApproximation)
    (boundary : BoundarySource collar side source) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process :=
  source.possibleApart (collar.reciprocalRadius ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct collar.reciprocalRadius_positive 2) (by
      intro stage
      have onBoundary := Box.Square.edgePoint_onBoundary collar.reciprocalRadius_positive.le side
        (boundary.clocks stage).property
      have lower := (Box.Square.Symmetric.Norm.symmetric_boundary_norm_bounds
        collar.reciprocalRadius_positive.le onBoundary).1
      exact Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical =>
        collar.reciprocalRadius ^ 2 ≤ Gaussian.Norm.Basic.normSq point) (boundary.sample stage)) lower)

/-- The saved reciprocal source samples lie in their original signed infinity-collar strip.

The reciprocal program is an actual supplied value with its defining cache
identity. The original reciprocal-edge theorem is transported through the
source readback, preserving the same side and independent stage clocks.
-/
theorem reciprocal_inside (boundary : BoundarySource collar side source)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process)
    (reciprocal : {value : GeometricApproximation // value = source.reciprocal apart}) (stage : Nat) :
    (collar.box (Box.Square.Collar.reciprocalSide side)).Contains (reciprocal.val.sample stage) := by
  have actual : reciprocal.val.sample stage =
      (Box.Square.edgePoint collar.reciprocalRadius side (boundary.clocks stage).val)⁻¹ :=
    ((congrArg (fun value : GeometricApproximation => value.sample stage) reciprocal.property).trans
      (source.reciprocal_sample_inv apart stage)).trans
        (congrArg (fun point : Gaussian.Basic.Canonical => point⁻¹) (boundary.sample stage))
  exact Eq.mpr (congrArg (collar.box (Box.Square.Collar.reciprocalSide side)).Contains actual)
    (collar.reciprocal_edge_inside side (boundary.clocks stage).property)

end BoundarySource

variable {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial}
  {collar : {value : Box.Square.Collar // value = charts.inverseCollar component data}}
  {side : Fin 4} {source : GeometricApproximation}

set_option genInjectivity false in
/-- The original source floor, reciprocal cache, collar inverse and paired image of one saved boundary.

All executable data are the original owners. The dependent structure retains
one reciprocal source and the one original inverse and image preparations;
its collar-strip proof is derived internally from the saved boundary clocks.
-/
structure BoundaryInverse (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data})
    (side : Fin 4) (source : GeometricApproximation) (boundary : BoundarySource collar.val side source) :
    Type 1 where
  /-- The same retained original source floor. -/
  sourceApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation source.toApproximation).name.process
  /-- The one retained reciprocal of the original source stream with its defining identity. -/
  reciprocalCache : {value : GeometricApproximation // value = source.reciprocal sourceApart}
  /-- The same saved original collar inverse and component-return preparations. -/
  inverse : CollarInverse charts component data collar (Box.Square.Collar.reciprocalSide side)
    reciprocalCache.val (boundary.reciprocal_inside sourceApart reciprocalCache)
  /-- The same original paired image and its existing reciprocal and terminal caches. -/
  images : InverseImages inverse.inverse inverse.inputApart inverse.parameterApart

namespace BoundaryInverse

variable {boundary : BoundarySource collar.val side source}

/-- Read the one retained reciprocal of the original source stream. -/
@[expose] def reciprocal (saved : BoundaryInverse charts component data collar side source boundary) :
    GeometricApproximation := saved.reciprocalCache.val

/-- The reciprocal cache is the original operation on the same source and retained floor. -/
theorem reciprocal_eq (saved : BoundaryInverse charts component data collar side source boundary) :
    saved.reciprocal = source.reciprocal saved.sourceApart := saved.reciprocalCache.property

/-- Each retained reciprocal reading is the exact quotient into the same source reading. -/
theorem reciprocal_sample (saved : BoundaryInverse charts component data collar side source boundary)
    (stage : Nat) : saved.reciprocal.sample stage = 1 / source.sample stage :=
  (congrArg (fun value : GeometricApproximation => value.sample stage) saved.reciprocal_eq).trans
    (source.reciprocal_sample saved.sourceApart stage)

/-- The actual saved reciprocal of the reciprocal stream agrees with the original source.

Both reciprocal sample programs are supplied retained values. The original
involution comparison uses their scalar sample laws and the original source
floor; it constructs neither another reciprocal nor another finite terminal.
-/
def source_equivalent (saved : BoundaryInverse charts component data collar side source boundary) :
    NamedEquivalent saved.images.samples.reciprocal.toApproximation.toNamed source.toApproximation.toNamed :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (source.reciprocal_involution_of_samples saved.sourceApart saved.reciprocal saved.images.samples.reciprocal
      saved.reciprocal_sample saved.images.samples.reciprocal_sample)

end BoundaryInverse

/-- The actual finite terminal and boundary clocks with their one retained inverse-image preparation.

The terminal subtype keeps the supplied finite terminal itself and its
identity readback. The nested inverse view contains only the original
source, reciprocal, component inverse and paired-image caches.
-/
@[expose] def BoundaryImages (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data})
    (side : Fin 4) (source : GeometricApproximation)
    (finite : Progressive.Terminal data data.point sheets source) : Type 1 :=
  (boundary : BoundarySource collar.val side source) ×
  (_terminal : {value : Progressive.Terminal data data.point sheets source // value = finite}) ×
    BoundaryInverse charts component data collar side source boundary

/-- Prepare the original reciprocal boundary inverse and its images around the supplied finite terminal.

The source floor, reciprocal stream, collar inverse and inverse-image data
are each constructed once. The supplied finite terminal is stored directly;
its original power and affine output are not reconstructed by this operation.
-/
def prepareBoundaryImages (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data})
    (side : Fin 4) (source : GeometricApproximation)
    (finite : Progressive.Terminal data data.point sheets source)
    (boundary : BoundarySource collar.val side source) :
    BoundaryImages charts component data collar side source finite :=
  let apart := BoundarySource.prepareApart collar.val source boundary
  let reciprocal := source.reciprocal apart
  let cached := (⟨reciprocal, rfl⟩ : {value : GeometricApproximation // value = source.reciprocal apart})
  let inverse := charts.prepareCollarInverse component data collar (Box.Square.Collar.reciprocalSide side)
    reciprocal (boundary.reciprocal_inside apart cached)
  let images := prepareInverseImages inverse
  ⟨boundary, ⟨finite, rfl⟩,
    { sourceApart := apart
      reciprocalCache := cached
      inverse := inverse
      images := images }⟩

namespace BoundaryImages

variable {finite : Progressive.Terminal data data.point sheets source}

/-- Read the same original square-side clock function and its scalar source readback. -/
@[expose] def boundary (saved : BoundaryImages charts component data collar side source finite) :
    BoundarySource collar.val side source := saved.1

/-- Read the supplied finite terminal retained without a second affine preparation. -/
@[expose] def terminal (saved : BoundaryImages charts component data collar side source finite) :
    Progressive.Terminal data data.point sheets source := saved.2.1.val

/-- The retained finite terminal is exactly the supplied original terminal. -/
theorem terminal_eq (saved : BoundaryImages charts component data collar side source finite) :
    saved.terminal = finite := saved.2.1.property

/-- Read the original reciprocal boundary inverse and paired-image caches. -/
@[expose] def inverseData (saved : BoundaryImages charts component data collar side source finite) :
    BoundaryInverse charts component data collar side source saved.boundary := saved.2.2

/-- The original infinity image and supplied finite terminal agree in both actual channels.

One twice-reciprocal comparison transports the saved terminal power to the
original finite power. Its linear equation and affine uniqueness compare
x; the same reciprocal comparison compares y. Stateful quotient and Horner
programs remain independent, with their original comparison payments.
-/
def image_equivalent (saved : BoundaryImages charts component data collar side source finite)
    (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent saved.inverseData.images.names.image.1.name finite.image.1.name ×
      NamedEquivalent saved.inverseData.images.names.image.2.name finite.image.2.name := by
  let original := saved.inverseData
  let images := original.images
  let returned := images.samples.terminal
  let finiteTerminal := saved.terminal
  let sourceComparison := original.source_equivalent
  let powers := returned.power_equivalent.trans
    ((Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation images.samples.reciprocal.toApproximation)
      (CoherentNamed.ofApproximation source.toApproximation) sourceComparison sheets).trans
        finiteTerminal.power_equivalent.symm)
  let equation := (returned.equation data.root).trans powers
  let terminalComparison := finiteTerminal.equivalent_of_equation data.root returned.value returned.geometric
    (NamedEquivalent.refl _) equation
  let baseComparison := terminalComparison.trans (images.terminal_equivalent degree)
  let sheetComparison := (images.sheet_equivalent degree).trans sourceComparison
  have actual :
      NamedEquivalent images.names.image.1.name finiteTerminal.image.1.name ×
        NamedEquivalent images.names.image.2.name finiteTerminal.image.2.name :=
    ⟨baseComparison.symm, sheetComparison⟩
  exact Eq.mp (congrArg (fun terminal : Progressive.Terminal data data.point sheets source =>
    NamedEquivalent images.names.image.1.name terminal.image.1.name ×
      NamedEquivalent images.names.image.2.name terminal.image.2.name) saved.terminal_eq) actual

/-- Compare the saved reciprocal boundary image with an independently supplied finite input program.

The original source and both reciprocal caches supply their actual input
agreement internally. The extra comparison relates that original source
to the supplied finite program; the same saved inverse image and terminal
then retain both output channels with independent observation clocks.
-/
def image_equivalent_of_inputs (saved : BoundaryImages charts component data collar side source finite)
    (degree : curve.polynomial.natDegree = 1) (finiteInput : GeometricApproximation)
    (other : Progressive.Terminal data data.point sheets finiteInput)
    (inputs : Equivalent source.toApproximation finiteInput.toApproximation) :
    NamedEquivalent saved.inverseData.images.names.image.1.name other.image.1.name ×
      NamedEquivalent saved.inverseData.images.names.image.2.name other.image.2.name := by
  let original := saved.inverseData
  let images := original.images
  let reciprocalInputs := source.reciprocal_involution_of_samples
    original.sourceApart original.reciprocal images.samples.reciprocal
    original.reciprocal_sample images.samples.reciprocal_sample
  exact InverseImages.equivalent_of_inputs images degree finiteInput other (reciprocalInputs.trans inputs)

end BoundaryImages

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
