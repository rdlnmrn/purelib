module

import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Data.Gaussian.Scale
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Charts.Linear.Images
import Purelib.Curves.Superelliptic.Charts.Linear.Boundary
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Filling
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoopTransverse.Diamond
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Affine
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Junction
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.RimRoute
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Square.Collar.Reciprocal
import Purelib.Curves.Superelliptic.Periods.DegreeOne
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Topology.Surface.Sewing.AreaChainTests
import Purelib.Data.List.OfFn.Basic
import Purelib.Curves.Superelliptic.Ramification.Linear
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Tail
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Paired affine images of the original linear infinity inverse

The original three-sheet linear curve constructs its complete root products
and component inverse banks. One exact collar-corner input supplies the same
retained inverse and both original image channels. Each channel pays a finite
comparison with unequal starts and independently later observations.

The same saved banks also prepare one true reciprocal boundary. An actual
constant square-side sheet stream constructs its finite terminal once;
both inverse-image channels pay independent requests against that terminal.

The two actual finite terminals also compare through a retained input tail
and its original canonical resampling program, with both channels paid at
independent starts and later clocks. The same actual infinity image also
compares directly with that retained resampled-tail terminal.

The original genus-zero double cover follows the same complete construction
with its unchanged hyperelliptic degree-shape index and two physical sheets.

The actual six-face chart preparation retains its original finite equation
and decoded face positions. The double curve keeps its original degree-shape
index. Independent apex and radial queries compare their saved source and
returned inverses; an outer contact preserves the actual zero-or-affine
decision and both paid image channels against the same finite terminal.

The original three-sheet curve also prepares the same atlas with checked
vertex links, empty period and cycle families, and canonical normalization.
The square-side loop reads its retained signed integer face correction.
Three native midpoint-to-midpoint pieces cross from the first finite
half to the two adjacent fan faces. Their signed model fills in the same
atlas, and a moving finite-to-fan mate compares both original images.

Automatic point queries on the same saved chart banks retain finite and
exterior scalar solutions and recover both actual terminal readings. The
double query keeps the original hyperelliptic degree-shape index.

One actual signed closing fan side is routed to its wraparound contact.
The returned inverse comparison pays independent starts and later readings.

Automatic tail selection also consumes an actual zero three-sheet program
and the saved far double-cover corner. Their original selected chart equations
pay independent starts and later observations without evaluating the banks.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.Linear

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Branches.Neighborhoods (Progressive)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (CoordinateSamples)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent NamedEquivalent)
open TestPurelib.Curves.Superelliptic.Inputs
open LinearCharts (UnitParameter)
open Purelib.Data.Fin.Cyclic

/-- The original linear polynomial has its retained positive degree one. -/
private theorem degree : linearCurve.polynomial.natDegree = 1 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨1, by decide⟩

/-- Construct the original leading-root products, unit loop and complete component matching. -/
private def products : RootProducts linearCurve.toCurve := RootProducts.ofCurve linearCurve.toCurve

/-- The saved original decomposition has exactly one actual infinity component. -/
private theorem component_count : products.components.components.length = 1 :=
  products.components.components_length.trans
    (linearCurve.toCurve.ramificationDivisor_eq_one_of_degree_one degree)

/-- Select the bounded first component from its original retained count law. -/
private def component : Fin products.components.components.length :=
  ⟨0, Eq.mpr (congrArg (fun count : Nat => 0 < count) component_count) (by decide)⟩

/-- Construct the original inverse-coordinate banks on those same retained component products. -/
private def charts : RootProducts.ComponentCoordinates products :=
  RootProducts.ComponentCoordinates.ofProducts products

/-- Compute the original exact linear root data from its scalar degree certificate. -/
private def data : Roots.Linear.RootData linearCurve.polynomial := Roots.Linear.rootData degree

/-- Retain the automatically paid original reciprocal-sheet collar. -/
private def collar : {value : Box.Square.Collar // value = charts.inverseCollar component data} :=
  ⟨charts.inverseCollar component data, rfl⟩

/-- Use the actual positive outer corner of the saved collar as the fixed rational input. -/
private def point : Canonical := ⟨collar.val.outerRadius, collar.val.outerRadius⟩

/-- The saved outer corner belongs to the original right-hand collar strip.

The original neck and outer-radius inequalities prove containment without
evaluating the computed root or component radii. The same collar value
supplies every bound and the exact input coordinates.
-/
private theorem point_inside : (collar.val.box (1 : Fin 4)).Contains point := by
  change collar.val.neck ≤ collar.val.outerRadius ∧ collar.val.outerRadius ≤ collar.val.outerRadius ∧
    -collar.val.outerRadius ≤ collar.val.outerRadius ∧ collar.val.outerRadius ≤ collar.val.outerRadius
  exact ⟨collar.val.neck_lt_outer.le, Fraction.Order.Basic.le_refl _,
    collar.val.negative_lt_outer.le, Fraction.Order.Basic.le_refl _⟩

/-- Retain one exact geometric stream at that same actual collar point. -/
private def input : GeometricApproximation := GeometricApproximation.exact point

/-- Every observation of the same exact input remains in the saved original strip. -/
private theorem input_inside (index : Nat) : (collar.val.box (1 : Fin 4)).Contains (input.sample index) :=
  Eq.mpr (congrArg (collar.val.box (1 : Fin 4)).Contains
    (GeometricApproximation.exact_sample point index)) point_inside

/-- Construct the original collar inverse and all three candidate-apartness values internally.

The actual input containment derives input apartness, the original inverse
source derives unit apartness, and their saved product derives parameter
apartness. No supplied root bank or analytic matching certificate is used.
-/
private def inverse : CollarInverse charts component data collar (1 : Fin 4) input input_inside :=
  charts.prepareCollarInverse component data collar (1 : Fin 4) input input_inside

/-- Retain both actual named image channels and the saved unrestricted terminal once. -/
private def images : InverseImages inverse.inverse inverse.inputApart inverse.parameterApart :=
  prepareInverseImages (charts := charts) (component := component) (data := data)
    (collar := collar) (strip := (1 : Fin 4)) (input := input) (inside := input_inside) inverse

/-- Retain both original operational comparisons of the saved paired image.

The original degree-one law identifies the actual quotient channels with
the same unrestricted terminal. Both channels retain their independent
arithmetic states and later observation schedules.
-/
private def channels := images.image_equivalent degree

/-- The fixed positive tolerance uses the original direct natural-cast law. -/
private theorem target_positive : (0 : Fraction.Rational) < 1 / 64 :=
  Fraction.Order.Field.div_pos_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

/-- Retain the actual x-channel payment at its distinct original starts. -/
private def xPayment :
    Comparison (Sampling.approximation images.names.image.1.name)
      (Sampling.approximation images.samples.terminal.image.1.name) 3 7 (1 / 64) :=
  channels.1.compare 3 7 (1 / 64) target_positive

/-- Retain the actual y-channel payment with a separate pair of starts. -/
private def yPayment :
    Comparison (Sampling.approximation images.names.image.2.name)
      (Sampling.approximation images.samples.terminal.image.2.name) 5 11 (1 / 64) :=
  channels.2.compare 5 11 (1 / 64) target_positive

/-- Both retained x observations preserve their independently requested floors. -/
private theorem x_floors : 3 ≤ xPayment.leftIndex ∧ 7 ≤ xPayment.rightIndex :=
  ⟨xPayment.left_ge, xPayment.right_ge⟩

/-- Both retained y observations preserve their different independently requested floors. -/
private theorem y_floors : 5 ≤ yPayment.leftIndex ∧ 11 ≤ yPayment.rightIndex :=
  ⟨yPayment.left_ge, yPayment.right_ge⟩

/-- Independently later x readings use the actual original quotient and saved terminal programs. -/
private theorem x_later :
    normSq ((Sampling.approximation images.names.image.1.name).sample (xPayment.leftIndex + 2) -
      (Sampling.approximation images.samples.terminal.image.1.name).sample (xPayment.rightIndex + 4)) < 1 / 64 :=
  xPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Independently later y readings use the same original returned images and their saved payment. -/
private theorem y_later :
    normSq ((Sampling.approximation images.names.image.2.name).sample (yPayment.leftIndex + 3) -
      (Sampling.approximation images.samples.terminal.image.2.name).sample (yPayment.rightIndex + 6)) < 1 / 64 :=
  yPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Retain one exact unit clock at the midpoint of the original bottom source side. -/
private def boundaryClock : {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1} :=
  ⟨1 / 2, by decide⟩

/-- Read the actual bottom-side source point from the same retained reciprocal collar radius. -/
private def boundaryPoint : Canonical :=
  Box.Square.edgePoint collar.val.reciprocalRadius (0 : Fin 4) boundaryClock.val

/-- Retain the actual finite sheet stream at that original source-side point. -/
private def boundarySource : GeometricApproximation := GeometricApproximation.exact boundaryPoint

/-- The original per-stage unit clocks read the same retained source observations.

Every stage uses the supplied midpoint clock and exact source stream.
The scalar readback is the original exact-sample theorem, so no containment,
root matching or analytic gluing certificate is supplied.
-/
private def boundaryReadings : BoundarySource collar.val (0 : Fin 4) boundarySource :=
  ⟨fun _ => boundaryClock, fun stage => GeometricApproximation.exact_sample boundaryPoint stage⟩

/-- Construct the original finite terminal once from that same actual sheet stream. -/
private def boundaryTerminal : Progressive.Terminal data data.point 3 boundarySource :=
  Progressive.Terminal.ofInput data data.point 3 boundarySource

/-- Retain the original reciprocal boundary inverse and its images beside the supplied finite terminal.

The existing saved root products, coordinate banks, component, root data and
collar are reused. The production operation derives the source floor and
signed reciprocal-strip containment internally before preparing its images.
-/
private def boundaryImages : BoundaryImages charts component data collar (0 : Fin 4)
    boundarySource boundaryTerminal :=
  charts.prepareBoundaryImages component data collar (0 : Fin 4) boundarySource boundaryTerminal boundaryReadings

/-- Retain both actual boundary-image comparisons to the same supplied finite terminal. -/
private def boundaryChannels := boundaryImages.image_equivalent degree

/-- Pay the actual boundary x comparison at two independently requested finite starts. -/
private def boundaryXPayment :
    Comparison (Sampling.approximation boundaryImages.inverseData.images.names.image.1.name)
      (Sampling.approximation boundaryTerminal.image.1.name) 11 17 (1 / 64) :=
  boundaryChannels.1.compare 11 17 (1 / 64) target_positive

/-- Pay the actual boundary y comparison at another independent pair of starts. -/
private def boundaryYPayment :
    Comparison (Sampling.approximation boundaryImages.inverseData.images.names.image.2.name)
      (Sampling.approximation boundaryTerminal.image.2.name) 13 19 (1 / 64) :=
  boundaryChannels.2.compare 13 19 (1 / 64) target_positive

/-- Both boundary x observations preserve their own requested floors. -/
private theorem boundary_x_floors : 11 ≤ boundaryXPayment.leftIndex ∧ 17 ≤ boundaryXPayment.rightIndex :=
  ⟨boundaryXPayment.left_ge, boundaryXPayment.right_ge⟩

/-- Both boundary y observations preserve their distinct requested floors. -/
private theorem boundary_y_floors : 13 ≤ boundaryYPayment.leftIndex ∧ 19 ≤ boundaryYPayment.rightIndex :=
  ⟨boundaryYPayment.left_ge, boundaryYPayment.right_ge⟩

/-- Independently later boundary x samples compare the actual infinity quotient and original finite terminal. -/
private theorem boundary_x_later :
    normSq ((Sampling.approximation boundaryImages.inverseData.images.names.image.1.name).sample
        (boundaryXPayment.leftIndex + 1) -
      (Sampling.approximation boundaryTerminal.image.1.name).sample (boundaryXPayment.rightIndex + 5)) < 1 / 64 :=
  boundaryXPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Independently later boundary y samples compare the actual infinity quotient and same supplied finite sheet. -/
private theorem boundary_y_later :
    normSq ((Sampling.approximation boundaryImages.inverseData.images.names.image.2.name).sample
        (boundaryYPayment.leftIndex + 4) -
      (Sampling.approximation boundaryTerminal.image.2.name).sample (boundaryYPayment.rightIndex + 9)) < 1 / 64 :=
  boundaryYPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- The boundary preparation retains the exact supplied finite terminal cache. -/
private theorem boundary_terminal_retained : boundaryImages.terminal = boundaryTerminal :=
  boundaryImages.terminal_eq

/-- Retain a finite tail of the original actual boundary sheet input.

The same approximation is reused through the original clamped-tail
operation. Its samples, refinement procedure and finite base remain data.
-/
private def boundaryTail : Sequence.ApproximationData := boundarySource.toApproximation.tail 5

/-- Use the original canonical geometric sampler of that same retained tail name. -/
private def boundaryTailInput : GeometricApproximation := GeometricApproximation.ofNamed boundaryTail.toNamed

/-- Prepare the second original affine terminal on the retained tail's actual resampling program. -/
private def boundaryTailTerminal : Progressive.Terminal data data.point 3 boundaryTailInput :=
  Progressive.Terminal.ofInput data data.point 3 boundaryTailInput

/-- The two actual boundary input programs agree by original tail and resampling comparisons.

No equality of their displayed samples is supplied. Both operational
comparison steps retain the original approximation and tail owners.
-/
private def boundaryTailInputs : Equivalent boundarySource.toApproximation boundaryTailInput.toApproximation :=
  GeometricApproximation.equivalent_of_named boundarySource boundaryTailInput
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.ApproximationData.tail_equivalent boundarySource.toApproximation 5)).trans
        (GeometricApproximation.ofNamed_equivalent boundaryTail.toNamed).symm)

/-- Compare both retained terminal images using the actual operational input comparison. -/
private def boundaryTailComparisons :=
  Progressive.Terminal.equivalent_of_inputs boundarySource boundaryTailInput
    boundaryTerminal boundaryTailTerminal boundaryTailInputs

/-- Pay both actual terminal channels from four independent observation starts. -/
private def boundaryTailPayments :=
  (boundaryTailComparisons.1.compare 13 29 (1 / 64) target_positive,
    boundaryTailComparisons.2.compare 17 31 (1 / 64) target_positive)

/-- Both retained terminal payments preserve all four requested observation floors. -/
private theorem boundary_tail_floors :
    (13 ≤ boundaryTailPayments.1.leftIndex ∧ 29 ≤ boundaryTailPayments.1.rightIndex) ∧
      (17 ≤ boundaryTailPayments.2.leftIndex ∧ 31 ≤ boundaryTailPayments.2.rightIndex) :=
  ⟨⟨boundaryTailPayments.1.left_ge, boundaryTailPayments.1.right_ge⟩,
    ⟨boundaryTailPayments.2.left_ge, boundaryTailPayments.2.right_ge⟩⟩

/-- Both original terminal images agree at independently later paid observations.

The x request advances its two clocks by two and seven stages. The y
request advances by five and eleven, retaining the distinct original
boundary and resampled-tail names in both comparisons.
-/
private theorem boundary_tail_later :
    normSq ((Sampling.approximation boundaryTerminal.image.1.name).sample
        (boundaryTailPayments.1.leftIndex + 2) -
      (Sampling.approximation boundaryTailTerminal.image.1.name).sample
        (boundaryTailPayments.1.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation boundaryTerminal.image.2.name).sample
        (boundaryTailPayments.2.leftIndex + 5) -
      (Sampling.approximation boundaryTailTerminal.image.2.name).sample
        (boundaryTailPayments.2.rightIndex + 11)) < 1 / 64 :=
  ⟨boundaryTailPayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    boundaryTailPayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Compare the same retained infinity image with the actual finite resampled-tail terminal.

The saved boundary operation derives its twice-reciprocal input agreement
and composes the actual original tail comparison. Both inverse-image and terminal values
are existing caches; no new root, inverse, reciprocal or terminal is built.
-/
private def boundaryTailImageComparisons :=
  BoundaryImages.image_equivalent_of_inputs boundaryImages degree boundaryTailInput boundaryTailTerminal
    boundaryTailInputs

/-- Pay both actual infinity-to-tail channels from their separate requested starts. -/
private def boundaryTailImagePayments :=
  (boundaryTailImageComparisons.1.compare 7 23 (1 / 64) target_positive,
    boundaryTailImageComparisons.2.compare 11 31 (1 / 64) target_positive)

/-- The actual inverse-image comparisons retain all four independently requested floors. -/
private theorem boundary_tail_image_floors :
    (7 ≤ boundaryTailImagePayments.1.leftIndex ∧ 23 ≤ boundaryTailImagePayments.1.rightIndex) ∧
      (11 ≤ boundaryTailImagePayments.2.leftIndex ∧ 31 ≤ boundaryTailImagePayments.2.rightIndex) :=
  ⟨⟨boundaryTailImagePayments.1.left_ge, boundaryTailImagePayments.1.right_ge⟩,
    ⟨boundaryTailImagePayments.2.left_ge, boundaryTailImagePayments.2.right_ge⟩⟩

/-- Both original infinity channels agree with the resampled-tail terminal at independent later observations. -/
private theorem boundary_tail_image_later :
    normSq ((Sampling.approximation boundaryImages.inverseData.images.names.image.1.name).sample
        (boundaryTailImagePayments.1.leftIndex + 2) -
      (Sampling.approximation boundaryTailTerminal.image.1.name).sample
        (boundaryTailImagePayments.1.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation boundaryImages.inverseData.images.names.image.2.name).sample
        (boundaryTailImagePayments.2.leftIndex + 5) -
      (Sampling.approximation boundaryTailTerminal.image.2.name).sample
        (boundaryTailImagePayments.2.rightIndex + 11)) < 1 / 64 :=
  ⟨boundaryTailImagePayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    boundaryTailImagePayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- The original genus-zero double cover retains its exact linear polynomial. -/
private theorem doubleDegree : linearDoubleCurve.polynomial.natDegree = 1 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨1, by decide⟩

/-- Construct products on the actual original genus-indexed double curve. -/
private def doubleProducts : RootProducts linearDoubleCurve :=
  RootProducts.ofCurve linearDoubleCurve

/-- Count the actual retained component from the same original degree-one law. -/
private theorem doubleComponentCount : doubleProducts.components.components.length = 1 :=
  doubleProducts.components.components_length.trans
    (linearDoubleCurve.ramificationDivisor_eq_one_of_degree_one doubleDegree)

/-- Select the actual first component with its original bounded occurrence. -/
private def doubleComponent : Fin doubleProducts.components.components.length :=
  ⟨0, Eq.mpr (congrArg (fun count : Nat => 0 < count) doubleComponentCount) (by decide)⟩

/-- Construct the original component banks on those same saved double-cover products. -/
private def doubleCharts : RootProducts.ComponentCoordinates doubleProducts :=
  RootProducts.ComponentCoordinates.ofProducts doubleProducts

/-- Compute the same original linear coefficient/root data of the double curve. -/
private def doubleData : Roots.Linear.RootData linearDoubleCurve.polynomial := Roots.Linear.rootData doubleDegree

/-- Retain the original automatic collar on that same component and root data. -/
private def doubleCollar : {value : Box.Square.Collar //
    value = doubleCharts.inverseCollar doubleComponent doubleData} :=
  ⟨doubleCharts.inverseCollar doubleComponent doubleData, rfl⟩

/-- Read the original midpoint of its actual reciprocal bottom side. -/
private def doublePoint : Canonical :=
  Box.Square.edgePoint doubleCollar.val.reciprocalRadius (0 : Fin 4) boundaryClock.val

/-- Retain the original finite sheet stream at the actual double-cover boundary point. -/
private def doubleSource : GeometricApproximation := GeometricApproximation.exact doublePoint

/-- The original unit-clock source readbacks preserve the same actual boundary point. -/
private def doubleBoundary : BoundarySource doubleCollar.val (0 : Fin 4) doubleSource :=
  ⟨fun _ => boundaryClock, fun stage => GeometricApproximation.exact_sample doublePoint stage⟩

/-- Construct one original two-sheet finite terminal on that same source stream. -/
private def doubleTerminal : Progressive.Terminal doubleData doubleData.point 2 doubleSource :=
  Progressive.Terminal.ofInput doubleData doubleData.point 2 doubleSource

/-- Construct paired boundary images with the same original double curve and finite terminal. -/
private def doubleBoundaryImages : BoundaryImages doubleCharts doubleComponent doubleData doubleCollar
    (0 : Fin 4) doubleSource doubleTerminal :=
  doubleCharts.prepareBoundaryImages doubleComponent doubleData doubleCollar (0 : Fin 4)
    doubleSource doubleTerminal doubleBoundary

/-- Retain both original double-cover channel comparisons. -/
private def doubleChannels := doubleBoundaryImages.image_equivalent doubleDegree

/-- Pay the actual double-cover x comparison at independently requested starts. -/
private def doubleXPayment :
    Comparison (Sampling.approximation doubleBoundaryImages.inverseData.images.names.image.1.name)
      (Sampling.approximation doubleTerminal.image.1.name) 23 29 (1 / 64) :=
  doubleChannels.1.compare 23 29 (1 / 64) target_positive

/-- Pay the actual double-cover y comparison at another independent pair of starts. -/
private def doubleYPayment :
    Comparison (Sampling.approximation doubleBoundaryImages.inverseData.images.names.image.2.name)
      (Sampling.approximation doubleTerminal.image.2.name) 31 37 (1 / 64) :=
  doubleChannels.2.compare 31 37 (1 / 64) target_positive

/-- Both actual double-cover channels support independently later finite observations. -/
private theorem double_later :
    normSq ((Sampling.approximation doubleBoundaryImages.inverseData.images.names.image.1.name).sample
        (doubleXPayment.leftIndex + 2) -
      (Sampling.approximation doubleTerminal.image.1.name).sample (doubleXPayment.rightIndex + 5)) < 1 / 64 ∧
    normSq ((Sampling.approximation doubleBoundaryImages.inverseData.images.names.image.2.name).sample
        (doubleYPayment.leftIndex + 3) -
      (Sampling.approximation doubleTerminal.image.2.name).sample (doubleYPayment.rightIndex + 7)) < 1 / 64 :=
  ⟨doubleXPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    doubleYPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Prepare the original three-sheet linear curve's atlas and empty period normalization. -/
private def linearPeriods := linearCurve.toCurve.prepareDegreeOnePeriods degree

/-- Read the same six-face atlas supplied by that curve-only preparation. -/
private def sphereCharts : LinearCharts linearCurve.toCurve degree :=
  linearPeriods.1

/-- Materializing a family over the original linear differential indices yields no entries. -/
private theorem linear_rows_empty {Item : Type _}
    (read : Fin linearCurve.toCurve.differentialDimension → Item) : List.ofFn read = [] :=
  List.eq_nil_of_length_eq_zero
    ((Data.List.OfFn.Basic.length_ofFn (function := read)).trans
      (linearCurve.toCurve.differentialDimension_eq_zero_of_degree_one degree))

/-- The actual A and B lifted cycle families returned by the linear theorem are empty. -/
private theorem linear_cycles_empty :
    List.ofFn linearPeriods.2.cycles.aCycle = [] ∧ List.ofFn linearPeriods.2.cycles.bCycle = [] :=
  ⟨linear_rows_empty _, linear_rows_empty _⟩

/-- All three actual period matrices have no rows in the original empty dimension. -/
private theorem linear_matrices_empty :
    List.ofFn (fun row => linearPeriods.2.aMatrix row) = [] ∧
      List.ofFn (fun row => linearPeriods.2.bMatrix row) = [] ∧
      List.ofFn (fun row => linearPeriods.2.omega row) = [] :=
  ⟨linear_rows_empty _, linear_rows_empty _, linear_rows_empty _⟩

open Purelib.Riemann.Periods in
/-- The normalized cache uses the same A, B, and certified inverse, with its positive scalar floor. -/
private theorem linear_normalization :
    linearPeriods.2.omega =
      PeriodMatrix.normalize linearPeriods.2.aMatrix linearPeriods.2.bMatrix linearPeriods.2.inverse ∧
      0 < linearPeriods.2.inverse.scalarPossibleApart.lowerSq :=
  ⟨linearPeriods.2.omega_eq, linearPeriods.2.inverse.scalarPossibleApart.positive⟩

open Purelib.Riemann.Periods in
/-- Read the actual normalized matrix's operational symmetry certificate. -/
private def linearSymmetry :
    PeriodMatrix.MatrixEquivalent linearPeriods.2.omega (PeriodMatrix.transpose linearPeriods.2.omega) :=
  linearPeriods.2.symmetry

section ClosedReadings

open Purelib.Geometry.Rational.Box.Square
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)

/-- An exact potential of one at the second original corner and zero at the other vertices. -/
private def cornerPotential (index : Fin 5) : Canonical :=
  if index = Sphere.vertex 1 then 1 else 0

/-- The directed edge reading given by the same original corner potential. -/
private def cornerReading (edge : OrientedEdge 5) : Canonical :=
  cornerPotential edge.finish - cornerPotential edge.start

/-- The original edge reversal changes the sign of the corner reading. -/
private theorem cornerReading_reverse (edge : OrientedEdge 5) :
    cornerReading edge.reverse = -cornerReading edge := by
  change cornerPotential edge.start - cornerPotential edge.finish =
    -(cornerPotential edge.finish - cornerPotential edge.start)
  ring1

/-- The corner reading closes on each of the actual saved faces. -/
private theorem cornerReading_face (face : Fin 6) : wordValue cornerReading (sphereCharts.face face).boundary = 0 := by
  let triangle := sphereCharts.face face
  change (cornerPotential triangle.second - cornerPotential triangle.first) +
    ((cornerPotential triangle.third - cornerPotential triangle.second) +
      ((cornerPotential triangle.first - cornerPotential triangle.third) + 0)) = 0
  ring1

/-- The original directed square side used for the path comparison. -/
private def squareSide : List (OrientedEdge 5) := [⟨Sphere.vertex 0, Sphere.vertex 1⟩]

/-- The same two endpoints connected through the original reciprocal apex. -/
private def apexRoute : List (OrientedEdge 5) :=
  [⟨Sphere.vertex 0, Sphere.apex⟩, ⟨Sphere.apex, Sphere.vertex 1⟩]

/-- The square side starts and finishes at the two original finite corners. -/
private theorem squareSide_endpoints :
    PathEndpoints OrientedEdge.start OrientedEdge.finish squareSide (Sphere.vertex 0) (Sphere.vertex 1) :=
  .cons (.nil _)

/-- The radial route has those same two original endpoints. -/
private theorem apexRoute_endpoints :
    PathEndpoints OrientedEdge.start OrientedEdge.finish apexRoute (Sphere.vertex 0) (Sphere.vertex 1) :=
  PathEndpoints.cons (edge := (⟨Sphere.vertex 0, Sphere.apex⟩ : OrientedEdge 5))
    (PathEndpoints.cons (edge := (⟨Sphere.apex, Sphere.vertex 1⟩ : OrientedEdge 5)) (.nil (Sphere.vertex 1)))

/-- The original finite side occurs in the retained face boundaries. -/
private theorem squareSide_supported : CutPath.Supported Sphere.sourceEdges squareSide := by
  intro edge member
  unfold squareSide at member
  rcases List.Membership.mem_cons.mp member with same | absent
  · cases same
    exact Or.inl (by decide)
  · exact (List.not_mem_nil absent).elim

/-- Both original radial edges occur in the retained face boundaries. -/
private theorem apexRoute_supported : CutPath.Supported Sphere.sourceEdges apexRoute := by
  intro edge member
  unfold apexRoute at member
  rcases List.Membership.mem_cons.mp member with same | tail
  · cases same
    exact Or.inl (by decide)
  · rcases List.Membership.mem_cons.mp tail with same | absent
    · cases same
      exact Or.inl (by decide)
    · exact (List.not_mem_nil absent).elim

/-- The original square side and the path through the reciprocal apex have the same reading. -/
private theorem side_eq_apexReading :
    wordValue cornerReading squareSide = wordValue cornerReading apexRoute :=
  sphereCharts.path_readings_eq squareSide_endpoints apexRoute_endpoints
    squareSide_supported apexRoute_supported cornerReading cornerReading_reverse cornerReading_face

/-- The closed loop follows the same square side and reverses the original apex path. -/
private def sideLoop : List (OrientedEdge 5) := squareSide ++ CutPath.reverse apexRoute

/-- The exact side loop retains its original finite anchor. -/
private theorem sideLoop_closed :
    PathEndpoints OrientedEdge.start OrientedEdge.finish sideLoop (Sphere.vertex 0) (Sphere.vertex 0) :=
  squareSide_endpoints.append (CutPath.reverse_endpoints apexRoute_endpoints)

/-- Every occurrence of the same original side loop is supported. -/
private theorem sideLoop_supported : CutPath.Supported Sphere.sourceEdges sideLoop :=
  CutPath.supported_append squareSide_supported (CutPath.supported_reverse apexRoute_supported)

/-- The actual retained face correction reads minus one in the reverse square orientation. -/
private theorem sideLoop_integer_fill :
    AreaChainTests.faceCoefficient sphereCharts.face ⟨Sphere.vertex 1, Sphere.vertex 0⟩
      (sphereCharts.fill sideLoop sideLoop_supported sideLoop_closed).correction = -1 :=
  (sphereCharts.closedWord_coefficient_eq_correction sideLoop sideLoop_supported sideLoop_closed
    ⟨Sphere.vertex 1, Sphere.vertex 0⟩).symm.trans (by decide)

/-- The actual linear three-sheet chart triangulation has Euler characteristic two. -/
private theorem sphere_euler : sphereCharts.indexed.triangulation.eulerCharacteristic = 2 :=
  sphereCharts.eulerCharacteristic_eq_two

/-- The actual apex link retained by the period preparation is closed. -/
private theorem sphere_apex_link_closed : (linearPeriods.2.topology.2.val Sphere.apex).closed = true := by
  rewrite [linearPeriods.2.topology_eq]
  exact sphereCharts.prepareTopology_link_closed Sphere.apex

/-- The last original fan face is sewn to the actual first fan face across the closing radial side. -/
private theorem sphere_closing_radial_mate :
    sphereCharts.prepareTopology.2.property.incidence.mate
      (sphereCharts.chartCorner (Sphere.infinityIndex 3, 0)) =
    some (sphereCharts.chartCorner (Sphere.infinityIndex 0, 2)) :=
  sphereCharts.prepareTopology_pair_mate (.inr (.inl 3)) false

end ClosedReadings

section NativeChartPath

open LinearCharts.ChartPath
open Purelib.Geometry.Rational.Box.Square
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

/-- The midpoint of the original exterior contact shared with fan one. -/
private def nativeStart : Contact := ⟨.inr (.inr 1), boundaryClock⟩

/-- The midpoint of the original exterior contact from the first square half into fan zero. -/
private def nativeOuter : Contact := ⟨.inr (.inr 0), boundaryClock⟩

/-- The midpoint of the original radial contact between fan zero and fan one. -/
private def nativeRadial : Contact := ⟨.inr (.inl 0), boundaryClock⟩

/-- The original finite half connects the two exterior midpoint occurrences. -/
private def nativeFinitePiece : Piece sphereCharts nativeStart nativeOuter :=
  Piece.affine sphereCharts nativeStart nativeOuter false false rfl

/-- The first original fan joins its exterior midpoint to its radial midpoint. -/
private def nativeFirstFanPiece : Piece sphereCharts nativeOuter nativeRadial :=
  Piece.affine sphereCharts nativeOuter nativeRadial true false rfl

/-- The next original fan returns from that same radial midpoint to the starting exterior contact. -/
private def nativeSecondFanPiece : Piece sphereCharts nativeRadial nativeStart :=
  Piece.affine sphereCharts nativeRadial nativeStart true true rfl

/-- The exact three native pieces form one retained loop on the original linear atlas. -/
private def nativeLoop : NativePath sphereCharts nativeStart [nativeOuter, nativeRadial, nativeStart] :=
  .cons nativeFinitePiece (.cons nativeFirstFanPiece (.cons nativeSecondFanPiece (.nil nativeStart True.intro)))

/-- Fill the actual supported signed model of all three retained original pieces. -/
private def nativeLoopFill := fillClosed sphereCharts nativeLoop rfl

/-- One directed original edge coefficient reads the exact signed filling correction of the loop. -/
private theorem native_loop_filling_value :
    let selected : OrientedEdge 5 := ⟨Sphere.vertex 0, Sphere.vertex 1⟩
    AreaChainTests.coefficient selected (word sphereCharts nativeLoop) =
      AreaChainTests.coefficient selected nativeLoopFill.path +
        AreaChainTests.faceCoefficient sphereCharts.face selected nativeLoopFill.correction :=
  AreaChainTests.route_coefficient nativeLoopFill _

/-- The first retained junction crosses the actual finite-to-fan mate with its reversed local sign. -/
private theorem native_exit_mate : nativeFirstFanPiece.entering = !nativeFinitePiece.leaving := by
  have entering := congrArg Prod.fst (Piece.affine_signs sphereCharts nativeOuter nativeRadial true false rfl)
  have leaving := congrArg Prod.snd (Piece.affine_signs sphereCharts nativeStart nativeOuter false false rfl)
  exact entering.trans (congrArg Bool.not leaving).symm

/-- The same two varied face queries feed the actual shifted exterior contact comparison. -/
private def nativeJunction :=
  Piece.compareDeformedJoin sphereCharts nativeFinitePiece nativeFirstFanPiece native_exit_mate boundaryClock

/-- Both original images of the shifted interior contact pay independent request floors. -/
private def nativeJunctionPayments :=
  (nativeJunction.2.2.1.compare 5 8 (1 / 64) target_positive,
    nativeJunction.2.2.2.compare 7 11 (1 / 64) target_positive)

/-- The two actual channel payments retain their requested left and right indices. -/
private theorem native_junction_floors :
    (5 ≤ nativeJunctionPayments.1.leftIndex ∧ 8 ≤ nativeJunctionPayments.1.rightIndex) ∧
    (7 ≤ nativeJunctionPayments.2.leftIndex ∧ 11 ≤ nativeJunctionPayments.2.rightIndex) :=
  ⟨⟨nativeJunctionPayments.1.left_ge, nativeJunctionPayments.1.right_ge⟩,
    ⟨nativeJunctionPayments.2.left_ge, nativeJunctionPayments.2.right_ge⟩⟩

open LinearCharts.FanPolygonLoop.Transverse

/-- The four actual straight reciprocal edges cross their radial cuts at interior midpoints. -/
private def reciprocalDiamond := Diamond.prepare sphereCharts

/-- Fill the native signed loop retained by that same actual reciprocal diamond. -/
private def reciprocalDiamondFill := Diamond.fill sphereCharts reciprocalDiamond

/-- One signed coefficient reads back the actual model correction for the retained diamond. -/
private theorem reciprocal_diamond_filling_value :
    let selected : OrientedEdge 5 := ⟨Sphere.vertex 0, Sphere.vertex 1⟩
    AreaChainTests.coefficient selected (word sphereCharts reciprocalDiamond.2.2.val) =
      AreaChainTests.coefficient selected reciprocalDiamondFill.path +
        AreaChainTests.faceCoefficient sphereCharts.face selected reciprocalDiamondFill.correction :=
  AreaChainTests.route_coefficient reciprocalDiamondFill _

/-- Retain a genuine finite chord and reciprocal ray through their original outer seam. -/
private def mixedRimRoute := RimRoute.prepare sphereCharts

/-- Read the native finite-to-fan route from those same two prepared pieces. -/
private def mixedRimPath : NativePath sphereCharts RimRoute.start [RimRoute.rim, RimRoute.finish] :=
  RimRoute.nativePath sphereCharts mixedRimRoute

/-- Pay both actual rim image channels at independent finite and reciprocal starts. -/
private def mixedRimPayments :=
  let channels := mixedRimRoute.comparison.2
  (channels.1.compare 5 13 (1 / 64) target_positive,
    channels.2.compare 7 19 (1 / 64) target_positive)

/-- The actual mixed rim comparisons retain all four original independent request floors. -/
private theorem mixed_rim_payment_floors :
    (5 ≤ mixedRimPayments.1.leftIndex ∧ 13 ≤ mixedRimPayments.1.rightIndex) ∧
      (7 ≤ mixedRimPayments.2.leftIndex ∧ 19 ≤ mixedRimPayments.2.rightIndex) :=
  ⟨⟨mixedRimPayments.1.left_ge, mixedRimPayments.1.right_ge⟩,
    ⟨mixedRimPayments.2.left_ge, mixedRimPayments.2.right_ge⟩⟩

end NativeChartPath

/-- Retain one actual finite terminal and its original two-channel curve equation. -/
private def sphereFinite := sphereCharts.prepareFinite (0 : Fin 2) boundaryClock boundaryClock

/-- The retained finite query supplies the original named power-versus-polynomial comparison. -/
private def sphereEquation := sphereFinite.equation

/-- Pay that actual finite equation with unequal observation starts. -/
private def sphereEquationPayment := sphereEquation.compare 2 9 (1 / 64) target_positive

/-- Decode an actual opposite-fan face of the same saved six-face bank. -/
private def sphereFace :=
  sphereCharts.prepareFace (Box.Square.Sphere.infinityIndex 2) boundaryClock boundaryClock

/-- The actual saved position retains its original opposite-fan side occurrence. -/
private theorem sphere_position : sphereFace.position = Sum.inr (2 : Fin 4) :=
  sphereFace.position_eq.trans (Box.Square.Sphere.decode_infinityIndex 2)

/-- Construct the same chart operation on the unchanged original hyperelliptic degree-shape owner. -/
private def doubleSphere : LinearCharts linearDoubleCurve doubleDegree :=
  LinearCharts.ofCurve linearDoubleCurve doubleDegree

/-- The original two-sheet degree shape has the same Euler and differential count agreement. -/
private theorem double_sphere_euler :
    doubleSphere.indexed.triangulation.eulerCharacteristic =
      (2 : Int) - 2 * (linearDoubleCurve.differentialDimension : Int) :=
  doubleSphere.eulerCharacteristic_eq_two_sub_twice_differentialDimension

/-- Decode the actual second finite half on that original two-sheet curve. -/
private def doubleSphereFace :=
  doubleSphere.prepareFace (Box.Square.Sphere.finiteIndex 1) boundaryClock boundaryClock

/-- The double-cover face retains its original bounded finite-half occurrence. -/
private theorem double_sphere_position : doubleSphereFace.position = Sum.inl (1 : Fin 2) :=
  doubleSphereFace.position_eq.trans (Box.Square.Sphere.decode_finiteIndex 1)

/-- Independently prepare the first finite face at its diagonal endpoint clock. -/
private def firstDiagonal :=
  sphereCharts.prepareFinite (0 : Fin 2) boundaryClock ⟨1, by decide, by decide⟩

/-- Independently prepare the second finite face at its own diagonal endpoint clock. -/
private def secondDiagonal :=
  sphereCharts.prepareFinite (1 : Fin 2) boundaryClock ⟨0, by decide, by decide⟩

/-- Retain both named comparisons of the independently prepared finite terminals.

The actual midpoint clock is shared, while the two faces use their own
inner clocks one and zero. The production operation derives source-stream
agreement from the original triangle readbacks and retains both outputs.
-/
private def diagonalComparisons := firstDiagonal.diagonal_equivalent secondDiagonal

/-- Pay the two diagonal channels with distinct left and right observation starts.

Each channel retains its own original finite comparison and selected indices.
The fixed tolerance is the same one used by the other seam regressions.
-/
private def diagonalPayments :=
  (diagonalComparisons.1.compare 17 29 (1 / 64) target_positive,
    diagonalComparisons.2.compare 23 31 (1 / 64) target_positive)

/-- Both diagonal comparisons preserve all four independently requested floors. -/
private theorem diagonal_floors :
    (17 ≤ diagonalPayments.1.leftIndex ∧ 29 ≤ diagonalPayments.1.rightIndex) ∧
    (23 ≤ diagonalPayments.2.leftIndex ∧ 31 ≤ diagonalPayments.2.rightIndex) :=
  ⟨⟨diagonalPayments.1.left_ge, diagonalPayments.1.right_ge⟩,
    ⟨diagonalPayments.2.left_ge, diagonalPayments.2.right_ge⟩⟩

/-- Both actual finite outputs remain close at independently later diagonal observations.

The x channel advances by two and seven stages, and the y channel by five
and eleven. Each bound consumes its own saved payment, with both original
terminal names retained in the conclusion.
-/
private theorem diagonal_later :
    normSq ((Sampling.approximation firstDiagonal.terminal.image.1.name).sample
        (diagonalPayments.1.leftIndex + 2) -
      (Sampling.approximation secondDiagonal.terminal.image.1.name).sample
        (diagonalPayments.1.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation firstDiagonal.terminal.image.2.name).sample
        (diagonalPayments.2.leftIndex + 5) -
      (Sampling.approximation secondDiagonal.terminal.image.2.name).sample
        (diagonalPayments.2.rightIndex + 11)) < 1 / 64 :=
  ⟨diagonalPayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    diagonalPayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Prepare the first actual apex query without any supplied input apartness. -/
private def firstApex := sphereCharts.prepareFan 0 ⟨0, by decide, by decide⟩ boundaryClock

/-- Independently prepare a different side and source clock at that same apex. -/
private def secondApex := sphereCharts.prepareFan 2 ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩

/-- Retain both original source and returned inverse comparisons at those independent apex queries. -/
private def apexComparisons := firstApex.apex_pair_equivalent secondApex

/-- Pay the actual source and returned apex comparisons at four independent starts. -/
private def apexPayments :=
  (apexComparisons.1.compare 3 11 (1 / 64) target_positive,
    apexComparisons.2.compare 5 17 (1 / 64) target_positive)

/-- Both original apex programs remain close at independently later paid observations. -/
private theorem apex_later :
    normSq ((Sampling.approximation firstApex.inverse.source.unit.toApproximation.toNamed).sample
        (apexPayments.1.leftIndex + 2) -
      (Sampling.approximation secondApex.inverse.source.unit.toApproximation.toNamed).sample
        (apexPayments.1.rightIndex + 5)) < 1 / 64 ∧
    normSq ((Sampling.approximation firstApex.inverse.unit.toApproximation.toNamed).sample
        (apexPayments.2.leftIndex + 3) -
      (Sampling.approximation secondApex.inverse.unit.toApproximation.toNamed).sample
        (apexPayments.2.rightIndex + 7)) < 1 / 64 :=
  ⟨apexPayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    apexPayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Prepare one original radial-edge reading in its first incident fan face. -/
private def firstRadial := sphereCharts.prepareFan 0 boundaryClock ⟨0, by decide, by decide⟩

/-- Independently prepare the next actual fan face at the reversed endpoint clock. -/
private def secondRadial := sphereCharts.prepareFan
  (Successor.cyclicSuccessor (by decide) (0 : Fin 4)) boundaryClock ⟨1, by decide, by decide⟩

/-- Retain the actual source and returned inverse comparisons across that original radial edge. -/
private def radialComparisons := firstRadial.radial_equivalent secondRadial

/-- Pay both saved radial comparisons with distinct source and returned observation starts. -/
private def radialPayments :=
  (radialComparisons.1.compare 7 19 (1 / 64) target_positive,
    radialComparisons.2.compare 13 23 (1 / 64) target_positive)

/-- Both actual radial programs admit independently later observations after their own payments. -/
private theorem radial_later :
    normSq ((Sampling.approximation firstRadial.inverse.source.unit.toApproximation.toNamed).sample
        (radialPayments.1.leftIndex + 4) -
      (Sampling.approximation secondRadial.inverse.source.unit.toApproximation.toNamed).sample
        (radialPayments.1.rightIndex + 9)) < 1 / 64 ∧
    normSq ((Sampling.approximation firstRadial.inverse.unit.toApproximation.toNamed).sample
        (radialPayments.2.leftIndex + 6) -
      (Sampling.approximation secondRadial.inverse.unit.toApproximation.toNamed).sample
        (radialPayments.2.rightIndex + 11)) < 1 / 64 :=
  ⟨radialPayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    radialPayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Prepare the actual finite outer-side terminal and its same saved reciprocal boundary images. -/
private def outerContact := sphereCharts.prepareOuter 0 boundaryClock

/-- Reverse the same retained source clock by scalar unit-interval laws. -/
private def reversedClock : UnitParameter :=
  ⟨1 - boundaryClock.val, Fraction.Order.Arithmetic.sub_nonneg_direct boundaryClock.property.2,
    (Fraction.Order.Arithmetic.sub_le_sub_left_direct boundaryClock.property.1 1).trans_eq (by decide)⟩

/-- Independently prepare the original outer fan query with that exact reversed clock. -/
private def outerFan := sphereCharts.prepareFan 0 ⟨1, by decide, by decide⟩ reversedClock

/-- Both retained outer-image channel payments and their independently later readings. -/
private def OuterAffinePayments (image : outerFan.AffineImage) : Type :=
  (xPayment : Comparison (Sampling.approximation image.images.names.image.1.name)
    (Sampling.approximation outerContact.finite.terminal.image.1.name) 29 37 (1 / 64)) ×
  (yPayment : Comparison (Sampling.approximation image.images.names.image.2.name)
    (Sampling.approximation outerContact.finite.terminal.image.2.name) 31 41 (1 / 64)) ×
  {_value : Unit //
    normSq ((Sampling.approximation image.images.names.image.1.name).sample (xPayment.leftIndex + 2) -
      (Sampling.approximation outerContact.finite.terminal.image.1.name).sample
        (xPayment.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation image.images.names.image.2.name).sample (yPayment.leftIndex + 5) -
      (Sampling.approximation outerContact.finite.terminal.image.2.name).sample
        (yPayment.rightIndex + 11)) < 1 / 64}

/-- Retain the actual affine decision, including its zero payload or both paid outer-contact channels.

The nonzero branch consumes only the images returned by the original fan
preparation. It compares them with the contact's same saved finite terminal,
then retains distinct later observations; no apartness is supplied here.
-/
private def outerAffine :
    Sum ({_value : Unit // outerFan.point = 0} ×
      NamedEquivalent (CoherentNamed.ofApproximation outerFan.inverse.unit.toApproximation).name
        (sphereCharts.charts.origin sphereCharts.component).value.name)
      ((image : outerFan.AffineImage) × OuterAffinePayments image) :=
  Sum.elim (fun zero => .inl zero)
    (fun image =>
      let comparisons := outerContact.fan_images_equivalent image
      let xPayment := comparisons.1.compare 29 37 (1 / 64) target_positive
      let yPayment := comparisons.2.compare 31 41 (1 / 64) target_positive
      .inr ⟨image, xPayment, yPayment, ⟨(),
        xPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        yPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩⟩)
    outerFan.prepareAffine

/-- Read an actual shared finite corner from the existing three-sheet chart radius. -/
private def selectedFiniteY : Canonical := Box.Square.corner sphereCharts.radius 2

/-- The original corner belongs to the same retained finite square, including its boundary tie. -/
private theorem selected_finite_inside :
    (Box.symmetric sphereCharts.radius sphereCharts.radius_positive.le).Contains selectedFiniteY :=
  Box.Square.corner_inside sphereCharts.radius sphereCharts.radius_positive.le 2

/-- Retain the automatic point query on the existing three-sheet chart bank.

The selected point is its actual finite corner. The production constructor
chooses and retains its own original query and input; no branch or analytic
certificate is supplied by the test.
-/
private def selectedFinite : sphereCharts.PointQuery selectedFiniteY := sphereCharts.preparePoint selectedFiniteY

/-- Retain the actual terminal projected from the selected three-sheet point query. -/
private def selectedFiniteTerminal :
    Progressive.Terminal sphereCharts.data sphereCharts.data.point 3 selectedFinite.input := selectedFinite.terminal

/-- Read the original affine inverse at the same supplied finite cube. -/
private def selectedFiniteX : Canonical :=
  sphereCharts.data.inverseAt sphereCharts.data.point (selectedFiniteY ^ 3)

/-- The actual retained scalar inverse supplies this point's original three-sheet curve equation. -/
private theorem selected_finite_equation :
    linearCurve.toCurve.polynomial.eval selectedFiniteX = selectedFiniteY ^ 3 :=
  sphereCharts.data.eval_inverseAt sphereCharts.data.point sphereCharts.data.root (selectedFiniteY ^ 3)

/-- Both actual selected terminal coordinates recover the same displayed affine point at every stage. -/
private theorem selected_finite_readings (stage : Nat) :
    selectedFinite.input.sample stage = selectedFiniteY ∧
      selectedFiniteTerminal.geometric.sample stage = selectedFiniteX :=
  ⟨selectedFinite.input_sample stage,
    selectedFinite.geometric_sample_of_equation selectedFiniteX selected_finite_equation stage⟩

/-- Use the exterior corner at twice the existing double-cover chart's retained radius. -/
private def selectedDoubleY : Canonical :=
  ⟨doubleSphere.radius + doubleSphere.radius, doubleSphere.radius + doubleSphere.radius⟩

/-- The actual larger corner lies outside the same saved finite square by its positive radius. -/
private theorem selected_double_outside :
    ¬ (Box.symmetric doubleSphere.radius doubleSphere.radius_positive.le).Contains selectedDoubleY := by
  intro inside
  have upper : doubleSphere.radius + doubleSphere.radius ≤ doubleSphere.radius := inside.2.1
  have strict : doubleSphere.radius < doubleSphere.radius + doubleSphere.radius :=
    (Fraction.zero_add doubleSphere.radius).symm.trans_lt
      (Fraction.Order.Arithmetic.add_lt_add_right_direct doubleSphere.radius_positive doubleSphere.radius)
  exact strict.2 upper

/-- Retain the automatic exterior query with the original hyperelliptic degree-shape index.

The same doubleSphere bank and actual larger corner are supplied to the
production constructor. It derives the exterior selector, reciprocal input
and nonzero affine-image preparation internally.
-/
private def selectedDouble : doubleSphere.PointQuery selectedDoubleY := doubleSphere.preparePoint selectedDoubleY

/-- Retain that original two-sheet terminal on the selected reciprocal-input program. -/
private def selectedDoubleTerminal :
    Progressive.Terminal doubleSphere.data doubleSphere.data.point 2 selectedDouble.input := selectedDouble.terminal

/-- Read the same original double-cover scalar inverse at this finite square. -/
private def selectedDoubleX : Canonical :=
  doubleSphere.data.inverseAt doubleSphere.data.point (selectedDoubleY ^ 2)

/-- The retained inverse supplies the equation of the original nominally indexed double curve. -/
private theorem selected_double_equation : linearDoubleCurve.polynomial.eval selectedDoubleX = selectedDoubleY ^ 2 :=
  doubleSphere.data.eval_inverseAt doubleSphere.data.point doubleSphere.data.root (selectedDoubleY ^ 2)

/-- Both actual exterior-query terminal readings recover the displayed double-cover point. -/
private theorem selected_double_readings (stage : Nat) :
    selectedDouble.input.sample stage = selectedDoubleY ∧
      selectedDoubleTerminal.geometric.sample stage = selectedDoubleX :=
  ⟨selectedDouble.input_sample stage,
    selectedDouble.geometric_sample_of_equation selectedDoubleX selected_double_equation stage⟩

section ClosingContact

open Purelib.Geometry.Rational.Box.Square

/-- Retain the actual closing side of the original zeroth opposite-fan face. -/
private def closingOccurrence : Fin 6 × Fin 3 := (Sphere.infinityIndex 0, 2)

/-- Read that signed occurrence's pair and direction from the original automatic router. -/
private def closingRoute : Sphere.SidePair × Bool := Sphere.sidePair closingOccurrence

/-- The original routing readback recovers that same closing face-side occurrence. -/
private theorem closing_occurrence :
    Sphere.pairOccurrence closingRoute.1 closingRoute.2 = closingOccurrence :=
  Sphere.pairOccurrence_sidePair closingOccurrence.1 closingOccurrence.2

/-- Retain a non-midpoint local clock derived from the existing rational boundary clock. -/
private def closingClock : UnitParameter := ⟨boundaryClock.val / 2, by decide⟩

/-- Orient the same local side clock using the router's actual retained direction. -/
private def closingPairTime : UnitParameter :=
  if closingRoute.2 then LinearCharts.reverseTime closingClock else closingClock

/-- The original signed-clock law recovers the supplied closing-side parameters. -/
private theorem closing_clocks :
    LinearCharts.pairClocks closingRoute.1 closingRoute.2 closingPairTime =
      LinearCharts.sideClocks closingOccurrence.2 closingClock :=
  LinearCharts.sideClocks_covered closingOccurrence closingClock

/-- Prepare and retain the actual pair queries and comparisons from that routed occurrence.

The original router chooses the wraparound pair and its orientation. The
same sphereCharts value supplies both face queries, and the production
contact constructor retains both independent inverse owners/comparisons.
-/
private def closingContact :
    (queries : sphereCharts.PairQueries closingRoute.1 closingPairTime) ×
      LinearCharts.PairComparison closingRoute.1 closingPairTime queries :=
  sphereCharts.prepareSideContact closingOccurrence closingClock

/-- Read the original fan-zero closing-side query from the retained opposite occurrence. -/
private def closingFan : sphereCharts.FanQuery (0 : Fin 4) closingPairTime ⟨1, by decide, by decide⟩ :=
  closingContact.1.2.fanReading

/-- Read its original fan-three partner across the same wraparound radial edge. -/
private def closingPartner : sphereCharts.FanQuery (3 : Fin 4) closingPairTime ⟨0, by decide, by decide⟩ :=
  closingContact.1.1.fanReading

/-- Read the actual retained return-unit comparison in the supplied signed occurrence's direction. -/
private def closingComparison :
    NamedEquivalent closingFan.inverse.unit.toApproximation.toNamed
      closingPartner.inverse.unit.toApproximation.toNamed := closingContact.2.1.2.symm

/-- Pay that actual routed comparison with independently requested original observation floors. -/
private def closingPayment :
    Comparison (Sampling.approximation closingFan.inverse.unit.toApproximation.toNamed)
      (Sampling.approximation closingPartner.inverse.unit.toApproximation.toNamed) 17 29 (1 / 64) :=
  closingComparison.compare 17 29 (1 / 64) target_positive

/-- The retained wraparound comparison preserves both independently requested starting indices. -/
private theorem closing_floors : 17 ≤ closingPayment.leftIndex ∧ 29 ≤ closingPayment.rightIndex :=
  ⟨closingPayment.left_ge, closingPayment.right_ge⟩

/-- Independently later actual return-unit readings use the same saved routed contact payment. -/
private theorem closing_later :
    normSq ((Sampling.approximation closingFan.inverse.unit.toApproximation.toNamed).sample
        (closingPayment.leftIndex + 3) -
      (Sampling.approximation closingPartner.inverse.unit.toApproximation.toNamed).sample
        (closingPayment.rightIndex + 8)) < 1 / 64 :=
  closingPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- The signed closing contact uses the actual opposite corner of the retained manifold. -/
private theorem closing_contact_mate :
    sphereCharts.prepareTopology.2.property.incidence.mate (sphereCharts.chartCorner closingOccurrence) =
      some (sphereCharts.chartCorner (Sphere.pairOccurrence closingRoute.1 (!closingRoute.2))) :=
  sphereCharts.prepareTopology_mate_at closingOccurrence

end ClosingContact

/-- Retain the original named endpoints and operational comparison of one selected chart equation. -/
private def retainEquation {left right : Named} (equation : NamedEquivalent left right) :
    (names : Named × Named) × NamedEquivalent names.1 names.2 :=
  ⟨⟨left, right⟩, equation⟩

/-- Retain the actual selected chart equation under the supplied original chart and input values.

The preparation is consumed directly. Both alternatives use their original
terminal or source inverse equation, retaining its named endpoints and
operational comparison without constructing another preparation.
-/
private def selectedEquation {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
    (saved : LinearCharts curve degree) (input : GeometricApproximation) (minimum : Nat)
    (prepared : saved.InputPreparation input minimum) :
    (names : Named × Named) × NamedEquivalent names.1 names.2 :=
  match prepared.chart with
  | .inl terminal => retainEquation (terminal.val.image_equation saved.data.root)
  | .inr inverse =>
    let original := InverseSource.original (InverseSamples.source inverse.2.2)
    retainEquation (CoordinateSamples.equation original)

/-- Use the zero affine input on the same saved three-sheet chart bank. -/
private def zeroCoverInput : GeometricApproximation := GeometricApproximation.exact 0

/-- Select the original chart and tail once, paying a nonzero minimum observation floor. -/
private def zeroCover := sphereCharts.prepareInput zeroCoverInput 5

/-- Use the already retained exterior double-cover corner as an actual far input program. -/
private def farCoverInput : GeometricApproximation := GeometricApproximation.exact selectedDoubleY

/-- The original hyperelliptic degree-shape bank selects its own paid far tail. -/
private def farCover := doubleSphere.prepareInput farCoverInput 9

/-- Both automatic preparations preserve their independently supplied minimum floors. -/
private theorem cover_minimums : 5 ≤ zeroCover.floor.val ∧ 9 ≤ farCover.floor.val :=
  ⟨zeroCover.floor.property.1, farCover.floor.property.1⟩

/-- Every retained zero-tail reading is the original zero input, without evaluating the chart bank. -/
private theorem zero_cover_sample (stage : Nat) : zeroCover.tail.val.sample stage = 0 :=
  (congrArg (fun program : GeometricApproximation => program.sample stage) zeroCover.tail.property).trans
    ((zeroCoverInput.tail_sample zeroCover.floor.val stage).trans (GeometricApproximation.exact_sample 0 _))

/-- Every retained far-tail reading is the same original double-cover corner. -/
private theorem far_cover_sample (stage : Nat) : farCover.tail.val.sample stage = selectedDoubleY :=
  (congrArg (fun program : GeometricApproximation => program.sample stage) farCover.tail.property).trans
    ((farCoverInput.tail_sample farCover.floor.val stage).trans
      (GeometricApproximation.exact_sample selectedDoubleY _))

/-- Consume the actual selected zero chart's original equation comparison.

A finite result supplies its actual curve equation. An inverse result
supplies the original source inverse equation. Neither branch fabricates
an output or eliminates an impossible case into a numerical owner.
-/
private def zeroCoverEquation : (names : Named × Named) × NamedEquivalent names.1 names.2 :=
  selectedEquation sphereCharts zeroCoverInput 5 zeroCover

/-- Consume the actual far result while preserving the original custom double-cover shape and inverse cache. -/
private def farCoverEquation : (names : Named × Named) × NamedEquivalent names.1 names.2 :=
  selectedEquation doubleSphere farCoverInput 9 farCover

/-- Pay the two actual selected equation programs at independent original starts. -/
private def coverPayments :=
  (zeroCoverEquation.2.compare 13 29 (1 / 64) target_positive,
    farCoverEquation.2.compare 17 31 (1 / 64) target_positive)

/-- All four independently requested equation observation floors are retained. -/
private theorem cover_payment_floors :
    (13 ≤ coverPayments.1.leftIndex ∧ 29 ≤ coverPayments.1.rightIndex) ∧
      (17 ≤ coverPayments.2.leftIndex ∧ 31 ≤ coverPayments.2.rightIndex) :=
  ⟨⟨coverPayments.1.left_ge, coverPayments.1.right_ge⟩,
    ⟨coverPayments.2.left_ge, coverPayments.2.right_ge⟩⟩

/-- The selected original equation programs remain close at independently later paid observations. -/
private theorem cover_equations_later :
    normSq ((Sampling.approximation zeroCoverEquation.1.1).sample (coverPayments.1.leftIndex + 2) -
      (Sampling.approximation zeroCoverEquation.1.2).sample (coverPayments.1.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation farCoverEquation.1.1).sample (coverPayments.2.leftIndex + 5) -
      (Sampling.approximation farCoverEquation.1.2).sample (coverPayments.2.rightIndex + 11)) < 1 / 64 :=
  ⟨coverPayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    coverPayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

namespace FanPrograms

open Purelib.Geometry.Rational.Affine
open Purelib.Data.Rat.Fraction (Rational)

/-- One actual apex clock program changes its tangential reading after the first observation. -/
private def clockReading : Nat → Canonical
  | 0 => 0
  | _ + 1 => ⟨0, 1⟩

/-- Retain the two displayed clock readings with their finite geometric movement payment. -/
private def clock : GeometricApproximation where
  sample := clockReading
  errorScale := 1
  errorScale_nonneg := by decide
  later_close := by
    intro earlier later order
    cases earlier with
    | zero =>
        cases later with
        | zero => exact (by decide : normSq ((0 : Canonical) - 0) ≤
            quarterRadius 1 0)
        | succ later => exact (by decide : normSq ((⟨0, 1⟩ : Canonical) - 0) ≤
            quarterRadius 1 0)
    | succ earlier =>
        cases later with
        | zero => exact False.elim (Nat.not_succ_le_zero earlier order)
        | succ later =>
            exact (by decide : normSq ((⟨0, 1⟩ : Canonical) - ⟨0, 1⟩) = 0).trans_le
              (quarterRadius_nonneg (by decide) (earlier + 1))
  centerBound := 1
  centerBound_nonneg := by decide
  sample_bounded := by
    intro stage
    cases stage with
    | zero => exact (by decide : normSq (0 : Canonical) ≤ 1)
    | succ stage => exact (by decide : normSq (⟨0, 1⟩ : Canonical) ≤ 1)

/-- All actual clock readings belong to the parameter unit square. -/
private theorem clock_unit (stage : Nat) :
    0 ≤ (clock.sample stage).re ∧ (clock.sample stage).re ≤ 1 ∧
      0 ≤ (clock.sample stage).im ∧ (clock.sample stage).im ≤ 1 := by
  cases stage with
  | zero =>
      change (0 : Rational) ≤ 0 ∧ 0 ≤ 1 ∧ 0 ≤ 0 ∧ 0 ≤ 1
      decide
  | succ stage =>
      change (0 : Rational) ≤ 0 ∧ 0 ≤ 1 ∧ 0 ≤ 1 ∧ 1 ≤ 1
      decide

/-- Every radial reading is zero, including before the tangential clock changes. -/
private theorem clock_apex (stage : Nat) : (clock.sample stage).re = 0 := by
  cases stage <;> rfl

/-- Consume the actual stored source and radial product at their original clock index.

The charts and preparation are supplied values. The original inverse's
product readback then gives its same parameter reading without rebuilding
any source, reciprocal, product or inverse program.
-/
private theorem saved_readings {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
    (saved : LinearCharts curve degree) (side : Fin 4)
    (prepared : saved.FanPreparation side clock clock_unit) (stage : Nat) :
    prepared.source.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clock.sample stage).im ∧
      prepared.input.sample stage = Gaussian.Scale.scale (clock.sample stage).re
        (prepared.reciprocal.sample stage) ∧ prepared.inverse.parameter.sample stage = 0 :=
  ⟨prepared.source_sample stage, prepared.input_product_sample stage,
    prepared.parameter_apex stage (clock_apex stage)⟩

/-- Retain both original apex comparisons while the actual supplied chart bank remains abstract.

The all-stage radial-zero law is consumed by the preparation's original
source and returned-unit comparisons. Both named endpoint pairs remain
values for independent later requests on the same actual programs.
-/
private def saved_origins {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
    (saved : LinearCharts curve degree) (side : Fin 4)
    (prepared : saved.FanPreparation side clock clock_unit) :
    ((names : Named × Named) × NamedEquivalent names.1 names.2) ×
      ((names : Named × Named) × NamedEquivalent names.1 names.2) :=
  let comparisons := prepared.apex_equivalent clock_apex
  (retainEquation comparisons.1, retainEquation comparisons.2)

/-- Prepare the varying fan program on the same saved three-sheet chart bank. -/
private def three := sphereCharts.prepareFanInput (0 : Fin 4) clock clock_unit

/-- Preserve the original custom double-cover shape on the same actual varying clock program. -/
private def double := doubleSphere.prepareFanInput (2 : Fin 4) clock clock_unit

/-- Both actual constructed banks consume the generic same-index readbacks at every supplied stage. -/
private theorem actual_parameters (stage : Nat) :
    three.inverse.parameter.sample stage = 0 ∧ double.inverse.parameter.sample stage = 0 := by
  have first := saved_readings sphereCharts 0 three stage
  have second := saved_readings doubleSphere 2 double stage
  exact ⟨first.2.2, second.2.2⟩

/-- Consume both actual three-sheet inverse outputs and their same saved origin. -/
private def threeOrigins := saved_origins sphereCharts 0 three

/-- Consume both actual custom-shape double-cover outputs and their same saved origin. -/
private def doubleOrigins := saved_origins doubleSphere 2 double

/-- Pay both actual three-sheet comparisons at independent original starts. -/
private def threePayments :=
  (threeOrigins.1.2.compare 13 29 (1 / 64) target_positive,
    threeOrigins.2.2.compare 17 31 (1 / 64) target_positive)

/-- Pay both actual custom-shape double-cover comparisons at independent starts. -/
private def doublePayments :=
  (doubleOrigins.1.2.compare 5 23 (1 / 64) target_positive,
    doubleOrigins.2.2.compare 7 37 (1 / 64) target_positive)

/-- All four actual source/return payments retain independently requested floors. -/
private theorem payment_floors :
    (13 ≤ threePayments.1.leftIndex ∧ 29 ≤ threePayments.1.rightIndex) ∧
      (17 ≤ threePayments.2.leftIndex ∧ 31 ≤ threePayments.2.rightIndex) ∧
      (5 ≤ doublePayments.1.leftIndex ∧ 23 ≤ doublePayments.1.rightIndex) ∧
      (7 ≤ doublePayments.2.leftIndex ∧ 37 ≤ doublePayments.2.rightIndex) :=
  ⟨⟨threePayments.1.left_ge, threePayments.1.right_ge⟩,
    ⟨threePayments.2.left_ge, threePayments.2.right_ge⟩,
    ⟨doublePayments.1.left_ge, doublePayments.1.right_ge⟩,
    ⟨doublePayments.2.left_ge, doublePayments.2.right_ge⟩⟩

/-- Both retained outputs of each actual bank stay close at independently later paid observations. -/
private theorem later_readings :
    normSq ((Sampling.approximation threeOrigins.1.1.1).sample (threePayments.1.leftIndex + 2) -
      (Sampling.approximation threeOrigins.1.1.2).sample (threePayments.1.rightIndex + 7)) < 1 / 64 ∧
    normSq ((Sampling.approximation threeOrigins.2.1.1).sample (threePayments.2.leftIndex + 5) -
      (Sampling.approximation threeOrigins.2.1.2).sample (threePayments.2.rightIndex + 11)) < 1 / 64 ∧
    normSq ((Sampling.approximation doubleOrigins.1.1.1).sample (doublePayments.1.leftIndex + 3) -
      (Sampling.approximation doubleOrigins.1.1.2).sample (doublePayments.1.rightIndex + 8)) < 1 / 64 ∧
    normSq ((Sampling.approximation doubleOrigins.2.1.1).sample (doublePayments.2.leftIndex + 4) -
      (Sampling.approximation doubleOrigins.2.1.2).sample (doublePayments.2.rightIndex + 9)) < 1 / 64 :=
  ⟨threePayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    threePayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    doublePayments.1.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    doublePayments.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

end FanPrograms

end TestPurelib.Curves.Superelliptic.Infinity.Linear
