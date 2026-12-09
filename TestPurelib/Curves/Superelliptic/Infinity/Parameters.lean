module

import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cache
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Power.Gaussian
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Four-sheet quadratic infinity parameter bank and outer frame

Fixed mixed gcd/base-power curve `y^4 = x^2 - 1` exercising automatic
infinity-frame payment, ordinary affine fibre matching, normalization,
and outer-frame endpoint tables.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.Parameters

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Fin.Bijection (CompleteDecomposition)
open Purelib.Data.Fin (Bijection)
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open RootProducts.ComponentCoordinates.ReciprocalPreparation
open RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius
open Purelib.Polynomial
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Comparison)
open TestPurelib.Curves.Superelliptic.Inputs

/-- Four sheets retain the same original quadratic polynomial and validity certificates. -/
private def mixed42 : Curve 4 where
  polynomial := quadraticCurve.polynomial
  nonzero := quadraticCurve.nonzero
  squarefree := quadraticCurve.squarefree
  degreeShape := ⟨quadraticCurve.toCurve.degreePositive, by decide⟩

/-- The original quadratic fixture retains its scalar degree readback. -/
private theorem quadratic_degree : quadraticCurve.polynomial.natDegree = 2 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨2, by decide⟩

/-- A real-axis point on a supplied radius has the same scalar squared norm. -/
private theorem radius_point (radius : Fraction.Rational) :
    radius ^ 2 ≤ normSq (⟨radius, 0⟩ : Canonical) := by
  have coordinates : Canonical.normSq (⟨radius, 0⟩ : Canonical) = radius ^ 2 := by
    change radius * radius + 0 * 0 = radius ^ 2
    ring1
  have scalar := (normSq_eq_canonical (⟨radius, 0⟩ : Canonical)).trans coordinates
  exact Eq.mpr (congrArg (fun value : Fraction.Rational => radius ^ 2 ≤ value) scalar)
    (Fraction.Order.Basic.le_refl _)

/-- The two actual named-channel requests use a fixed positive rational tolerance. -/
private theorem tolerance_positive : (0 : Fraction.Rational) < 1 / 64 :=
  Fraction.Order.Field.div_pos_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

namespace FourTwo

/-- Read the original fixed polynomial degree before the scalar Euclidean calculation. -/
private theorem degree : (mixed42).polynomial.natDegree = 2 :=
  quadratic_degree

/-- The fixed original curve has its actual computed ramification divisor. -/
private theorem divisor : (mixed42).ramificationDivisor = 2 := by
  change (Nat.GCD.Extended.compute 4 (mixed42).polynomial.natDegree).gcd = 2
  rewrite [degree]
  decide

/-- The divided base power is read through the same original divisor. -/
private theorem base : (mixed42).infinityBasePower = 2 := by
  change 4 / (mixed42).ramificationDivisor = 2
  rewrite [divisor]
  decide

/-- A mixed ramification index squares the original two coordinates and exchanges their order. -/
example : projectiveBase mixed42 ⟨2, 3⟩ = ⟨9, 4⟩ := by
  unfold projectiveBase
  rw [base]
  decide

/-- The same ramified chart reads infinity at zero without a denominator clearance certificate. -/
example : projectiveBase mixed42 (Geometry.Projective.Line.Proj.affine 0) = Geometry.Projective.Line.Proj.omega :=
  projectiveBase_zero mixed42

/-- Prepare the actual original saved loop, leading-root products and complete matching once. -/
private def products : RootProducts (mixed42) := RootProducts.ofCurve (mixed42)

/-- Retain the original component inverse-coordinate family over those same saved products. -/
private def charts : RootProducts.ComponentCoordinates products :=
  RootProducts.ComponentCoordinates.ofProducts products

/-- Retain the complete original coefficient vector, including an empty degree-one family. -/
private def coefficients : GaussianVector (mixed42).differentialDimension := vectorOfFn (fun _ => 1)

/-- Materialize the original full ordered polynomial rows from that same coefficient vector. -/
private def rows : (mixed42).RowPolynomials coefficients :=
  (mixed42).prepareRowPolynomials coefficients

/-- Retain the original actual unit Models, floors, slopes and component seed domains. -/
private def retained : ReciprocalPreparation charts rows 3 := prepareReciprocals charts rows 3

/-- Prepare the automatic radius at its independent moving-output request. -/
private def automatic : ParameterRadius retained 7 :=
  prepareParameterRadius (mixed42) products charts rows 3 retained 7

/-- The actual component list has the original gcd count without reducing its numerical construction. -/
private theorem count : products.components.components.length = 2 :=
  products.components.components_length.trans divisor

/-- The mixed arithmetic case retains the SAME aligned payload of the automatic result. -/
private def aligned : AlignedOuterRadius retained 7 :=
  match automatic with
  | PSum.inl original => False.elim (original.property.elim
      (fun one => (by decide : (2 : Nat) ≠ 1) (divisor.symm.trans one))
      (fun one => (by decide : (2 : Nat) ≠ 1) (base.symm.trans one)))
  | PSum.inr saved => saved

/-- Read the SAME saved leading-power Family from that actual selected payload. -/
private def powers := AlignedOuterRadius.powers aligned

/-- Read the actual movement payments from that selected automatic payload. -/
private def movement := AlignedOuterRadius.movement aligned

/-- Read the SAME single outer radius paying both seed halves and actual movement widths. -/
private def payment := AlignedOuterRadius.radius aligned

/-- The saved width list retains every component in its original order. -/
private theorem widths_order : (PowerPayments.widths movement).val =
    List.ofFn (fun component => (PowerPayments.values movement component).width.val) :=
  (PowerPayments.widths movement).property

/-- The common paid half-width is bounded by every actual saved moving width. -/
private theorem width_paid (component : Fin products.components.components.length) :
    (OuterRadius.inner payment).val ≤ (PowerPayments.values movement component).width.val :=
  OuterRadius.inner_le_extra payment (combinedWidths_movement (PowerPayments.width_member movement component))

/-- The origin remains in the actual common square without any parameter-apartness assumption. -/
private theorem zero_inside : (OuterRadius.box payment).Contains (0 : Canonical) :=
  OuterRadius.zero_inside payment

/-- The moving-output Search retains its requested floor independently of the parameter-root request. -/
private theorem movement_floor (component : Fin products.components.components.length) :
    7 ≤ (PowerPayments.outputRequest movement component).stage :=
  (PowerPayments.outputRequest movement component).lower

/-- Use the same actual positive outer radius as one fixed rational affine point. -/
private def point : Canonical := ⟨(OuterRadius.radius payment).val, 0⟩

/-- The fixed point meets the exact original squared outer-radius payment. -/
private theorem outside : (OuterRadius.radius payment).val ^ 2 ≤ normSq point :=
  radius_point (OuterRadius.radius payment).val

open Geometry.Projective in
/-- A rescaled zero parameter in the ramified chart enters every saved seed of the original curve at infinity. -/
example (component : Fin products.components.components.length) :
    (retained.seed component).domain.StrictContains (Line.Gaussian.Proj.affineReading ⟨0, ⟨0, 2⟩⟩) := by
  let p : Line.GaussianLine := ⟨0, ⟨0, 2⟩⟩
  have pole : (projectiveBase mixed42 p).Equivalent Line.Proj.omega := by
    unfold projectiveBase
    rw [base]
    decide
  have outsidePole : payment.Exterior (projectiveBase mixed42 p) := by
    unfold OuterRadius.Exterior
    rw [Chordal.Basic.chordalSq_eq_zero_of_equivalent pole]
    exact Fraction.Order.Field.div_nonneg_direct (by decide)
      (add_nonneg (by decide : (0 : Fraction.Rational) ≤ 1) (Fraction.Order.Arithmetic.sq_nonneg_direct _))
  exact (payment.parameter_inside_of_projectiveBase (Or.inr (by decide : p.q ≠ 0)) outsidePole).2 component

/-- The actual retained divided base power has degree at least two in this mixed case. -/
private theorem power_two : 2 ≤ (OuterRadius.power payment).val :=
  Eq.mpr (congrArg (fun value : Nat => 2 ≤ value)
    ((OuterRadius.power payment).property.1.trans base)) (by decide)

/-- Prepare the actual complete parameter-root Family at a third independent request. -/
private def roots : OuterRadius.ParameterRoots payment point outside 11 :=
  prepareParameterRoots (mixed42) products charts rows retained payment point outside power_two 11

/-- Prepare all original component/native-position unit outputs from those SAME saved parameter roots. -/
private def inputs : ParameterRoots.Inputs roots :=
  ParameterRoots.prepareInputs products charts rows retained payment point outside 11 roots

/-- Every actual resampled parameter stays in the same saved common paid square at an explicit finite stage. -/
private theorem parameter_inside (index : Fin (ParameterRoots.degree roots).val.value) :
    (OuterRadius.box payment).Contains ((ParameterRoots.parameter roots index).sample 5) :=
  ParameterRoots.sample_box roots index 5

/-- The actual saved unit power stays in its selected leading-power box at a later paid observation.

The parameter-root and moving-output requests remain distinct. This reads
one same materialized component/native output and its original source box.
-/
private theorem powered_inside (component : Fin products.components.components.length)
    (position : Fin (products.components.component component).2.labels.length) :
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^
          (OuterRadius.power payment).val) := by
  have original := PowerPayments.sample_inside movement component (OuterRadius.inner payment).val
    (OuterRadius.inner payment).property.2.le (width_paid component)
    (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots component position))
    (ParameterRoots.Inputs.get inputs component position)
    (fun stage => ParameterRoots.sample_box roots (ParameterRoots.nativeIndex roots component position) stage)
    (Nat.le_add_right _ 2)
  exact Eq.mpr (congrArg (fun exponent : Nat =>
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^ exponent))
      (OuterRadius.power payment).property.1) original

/-- The first actual component occurrence is obtained from the retained gcd-count readback. -/
private def first : Fin products.components.components.length :=
  ⟨0, Eq.mpr (congrArg (fun size : Nat => 0 < size) count) (by decide)⟩

/-- A second actual component occurrence is retained without flattening the saved decomposition. -/
private def last : Fin products.components.components.length :=
  ⟨1, Eq.mpr (congrArg (fun size : Nat => 1 < size) count) (by decide)⟩

/-- Read the complete first native occurrence of the original first component packet. -/
private def firstPosition : Fin (products.components.component first).2.labels.length :=
  ⟨0, (products.components.component first).2.labels_positive⟩

/-- Read the complete first native occurrence of the distinct original component packet. -/
private def lastPosition : Fin (products.components.component last).2.labels.length :=
  ⟨0, (products.components.component last).2.labels_positive⟩

/-- Retain both actual affine channels of the first saved input entry. -/
private def firstImage := charts.image first
  (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots first firstPosition))
  (ParameterRoots.Inputs.get inputs first firstPosition)
  (ParameterRoots.apart roots (ParameterRoots.nativeIndex roots first firstPosition))

/-- Retain both actual affine channels of the distinct saved input entry. -/
private def lastImage := charts.image last
  (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots last lastPosition))
  (ParameterRoots.Inputs.get inputs last lastPosition)
  (ParameterRoots.apart roots (ParameterRoots.nativeIndex roots last lastPosition))

/-- Distinct saved component images cannot agree in both original channels.

The contradiction uses the internally paid moving class, not just the
number of component/native-position occurrences.
-/
private theorem distinct_images
    (bases : NamedEquivalent firstImage.1.name lastImage.1.name)
    (values : NamedEquivalent firstImage.2.name lastImage.2.name) : False := by
  have same : first = last := ParameterRoots.Inputs.component_eq_of_images
    (movement := movement) (additional := aligned.additional)
    payment point outside 11 roots inputs first last firstPosition lastPosition bases values
  exact (by decide : (0 : Nat) ≠ 1) (congrArg (fun component => component.val) same)

/-- The actual paid parameter power makes the saved affine x program recover the supplied outer point. -/
private def xComparison : NamedEquivalent firstImage.1.name (CoherentNamed.Coherence.exact point).name :=
  ParameterRoots.base_equivalent payment point outside 11 roots (ParameterRoots.nativeIndex roots first firstPosition)

/-- Retain a separately prepared unit output over the SAME component bank and original parameter stream. -/
private def independentOutput := charts.prepareInput first
  (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots first firstPosition))
  (ParameterRoots.input_inside roots (ParameterRoots.nativeIndex roots first firstPosition) first)

/-- Retain the actual paired image of that distinct original unit-output preparation. -/
private def independentImage := charts.image first
  (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots first firstPosition))
  independentOutput (ParameterRoots.apart roots (ParameterRoots.nativeIndex roots first firstPosition))

/-- The two actual unit outputs compare through their same original source bank before primitive scaling.

This is an operational comparison of both retained inverse outputs. It
neither identifies their producer functions nor claims an ordinary-sheet
match for the resulting affine y program.
-/
private def yComparison : NamedEquivalent firstImage.2.name independentImage.2.name := by
  let index := ParameterRoots.nativeIndex roots first firstPosition
  let source := ParameterRoots.parameter roots index
  let apart := ParameterRoots.apart roots index
  let saved := ParameterRoots.Inputs.get inputs first firstPosition
  have units := Progressive.equivalent_of_parameter_values saved independentOutput (NamedEquivalent.refl _)
  exact CoherentNamed.divPower.respects (Progressive.value saved) (Progressive.value independentOutput)
    (source.prepared apart) (source.prepared apart) (source.preparedApart apart) (source.preparedApart apart)
    units (NamedEquivalent.refl _) mixed42.infinityRootPower

/-- Pay the actual x-to-outer-point comparison at unequal finite starts. -/
private def xPayment : Comparison (Sampling.approximation firstImage.1.name)
    (Sampling.approximation (CoherentNamed.Coherence.exact point).name) 13 17 (1 / 64) :=
  xComparison.compare 13 17 (1 / 64) tolerance_positive

/-- Pay the actual two-owner y comparison at its independent finite starts. -/
private def yPayment : Comparison (Sampling.approximation firstImage.2.name)
    (Sampling.approximation independentImage.2.name) 19 23 (1 / 64) :=
  yComparison.compare 19 23 (1 / 64) tolerance_positive

/-- Both actual comparison channels preserve all four independently requested floors. -/
private theorem channel_floors : 13 ≤ xPayment.leftIndex ∧ 17 ≤ xPayment.rightIndex ∧
    19 ≤ yPayment.leftIndex ∧ 23 ≤ yPayment.rightIndex :=
  ⟨xPayment.left_ge, xPayment.right_ge, yPayment.left_ge, yPayment.right_ge⟩

/-- Independently later actual x and exact outer-point observations spend the saved original comparison. -/
private theorem x_later :
    normSq ((Sampling.approximation firstImage.1.name).sample (xPayment.leftIndex + 2) -
      (Sampling.approximation (CoherentNamed.Coherence.exact point).name).sample (xPayment.rightIndex + 5)) < 1 / 64 :=
  xPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Independently later observations of the two actual y programs spend their separate saved comparison. -/
private theorem y_later :
    normSq ((Sampling.approximation firstImage.2.name).sample (yPayment.leftIndex + 3) -
      (Sampling.approximation independentImage.2.name).sample (yPayment.rightIndex + 7)) < 1 / 64 :=
  yPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Acquire one original ordinary fibre and match the same retained higher-power input bank.

The existing point, radius, roots and unit preparations are reused. The
returned value keeps the ordinary frame and outputs used by its matching.
-/
private def fibreMatched : ParameterRoots.FibreMatchingAt roots inputs :=
  ParameterRoots.prepareFibreMatchingAt (start := 3) (movementStart := 7)
    mixed42 products charts rows retained (PSum.inr aligned) payment rfl point outside 11 roots inputs

/-- Read the same automatically acquired ordinary frame, Family and output vector. -/
private def ordinaryFibre : Curve.FibrePreparation mixed42 point :=
  ParameterRoots.FibreMatchingAt.fibre fibreMatched

/-- Read the actual matching into that retained ordinary fibre. -/
private def ordinaryMatching := ParameterRoots.FibreMatchingAt.matching fibreMatched

/-- The stored component/native occurrence still reads its original affine label. -/
private theorem native_label (label : Fin 4) :
    products.components.decomposition.read
      ((ParameterRoots.FibreMatching.positions ordinaryMatching).get label) = label :=
  CompleteDecomposition.Positions.read_get (ParameterRoots.FibreMatching.positions ordinaryMatching) label

/-- The actual selected ordinary owner returns the same original affine occurrence under the inverse map. -/
private theorem owner_round_trip (label : Fin 4) :
    (ParameterRoots.FibreMatching.bijection ordinaryMatching).backward
      (AffineSelection.owner (ParameterRoots.FibreMatching.get ordinaryMatching label)) = label :=
  (congrArg (ParameterRoots.FibreMatching.bijection ordinaryMatching).backward
    (ParameterRoots.FibreMatching.forward ordinaryMatching label).symm).trans
      ((ParameterRoots.FibreMatching.bijection ordinaryMatching).backward_forward label)

/-- Every acquired ordinary owner is the actual stored selection of its inverse-matched original occurrence. -/
private theorem ordinary_owner (owner : Fin 4) :
    AffineSelection.owner (ParameterRoots.FibreMatching.get ordinaryMatching
      ((ParameterRoots.FibreMatching.bijection ordinaryMatching).backward owner)) = owner :=
  (ParameterRoots.FibreMatching.forward ordinaryMatching
    ((ParameterRoots.FibreMatching.bijection ordinaryMatching).backward owner)).symm.trans
      ((ParameterRoots.FibreMatching.bijection ordinaryMatching).forward_backward owner)

/-- Retain the actual native position of the first matched affine label. -/
private def matchedPosition := (ParameterRoots.FibreMatching.positions ordinaryMatching).get (0 : Fin 4)

/-- Read both original infinity image channels at that same saved native occurrence. -/
private def matchedImage := charts.image matchedPosition.1
  (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots matchedPosition.1 matchedPosition.2))
  (ParameterRoots.Inputs.get inputs matchedPosition.1 matchedPosition.2)
  (ParameterRoots.apart roots (ParameterRoots.nativeIndex roots matchedPosition.1 matchedPosition.2))

/-- Read the same acquired ordinary output selected by the actual retained bijection. -/
private def matchedOrdinaryName :=
  ((Curve.FibrePreparation.outputs ordinaryFibre).get
    ((ParameterRoots.FibreMatching.bijection ordinaryMatching).forward (0 : Fin 4))).val.toApproximation.toNamed

/-- The actual matched x image compares with the same paid affine point. -/
private def matchedX : NamedEquivalent matchedImage.1.name (CoherentNamed.Coherence.exact point).name :=
  ParameterRoots.FibreMatching.base_equivalent ordinaryMatching (0 : Fin 4)

/-- The actual matched y image compares with its original acquired ordinary Family output. -/
private def matchedY : NamedEquivalent matchedImage.2.name matchedOrdinaryName :=
  ParameterRoots.FibreMatching.value_equivalent (Curve.FibrePreparation.outputs ordinaryFibre)
    ordinaryMatching (0 : Fin 4)

/-- Pay the matched x comparison at the existing unequal observation starts. -/
private def matchedXPayment : Comparison (Sampling.approximation matchedImage.1.name)
    (Sampling.approximation (CoherentNamed.Coherence.exact point).name) 13 17 (1 / 64) :=
  matchedX.compare 13 17 (1 / 64) tolerance_positive

/-- Pay the matched y comparison at its independently requested starts. -/
private def matchedYPayment : Comparison (Sampling.approximation matchedImage.2.name)
    (Sampling.approximation matchedOrdinaryName) 19 23 (1 / 64) :=
  matchedY.compare 19 23 (1 / 64) tolerance_positive

/-- Both matching channels retain all four requested observation floors. -/
private theorem matched_floors : 13 ≤ matchedXPayment.leftIndex ∧ 17 ≤ matchedXPayment.rightIndex ∧
    19 ≤ matchedYPayment.leftIndex ∧ 23 ≤ matchedYPayment.rightIndex :=
  ⟨matchedXPayment.left_ge, matchedXPayment.right_ge, matchedYPayment.left_ge, matchedYPayment.right_ge⟩

/-- Both matching channels pay independently later observations of their actual retained programs. -/
private theorem matched_later :
    normSq ((Sampling.approximation matchedImage.1.name).sample (matchedXPayment.leftIndex + 2) -
      (Sampling.approximation (CoherentNamed.Coherence.exact point).name).sample
        (matchedXPayment.rightIndex + 5)) < 1 / 64 ∧
    normSq ((Sampling.approximation matchedImage.2.name).sample (matchedYPayment.leftIndex + 3) -
      (Sampling.approximation matchedOrdinaryName).sample (matchedYPayment.rightIndex + 7)) < 1 / 64 :=
  ⟨matchedXPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    matchedYPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

/-- Cache every ordinary owner index in both directions of the same acquired mixed matching. -/
private def ordinaryIndexValues : Bijection.Values (ParameterRoots.FibreMatching.bijection ordinaryMatching) :=
  Bijection.prepareValues (ParameterRoots.FibreMatching.bijection ordinaryMatching)

/-- Retain the actual complete mixed matching with vector-backed forward and backward maps. -/
private def ordinaryIndexCached : Bijection 4 4 :=
  ordinaryIndexValues.toBijection (ParameterRoots.FibreMatching.bijection ordinaryMatching)

/-- Every cached affine occurrence still reads its same actual original isolation owner.

The cache's scalar readback composes with the retained matching's original
selection law. The selected owner belongs to that same acquired ordinary
fibre, not a sheet label inferred from a cardinality equation.
-/
private theorem cached_original_owner (label : Fin 4) :
    ordinaryIndexCached.forward label =
      AffineSelection.owner (ParameterRoots.FibreMatching.get ordinaryMatching label) :=
  (Bijection.Values.toBijection_forward _ ordinaryIndexValues label).trans
    ((ordinaryIndexValues.forward_eq label).trans (ParameterRoots.FibreMatching.forward ordinaryMatching label))

/-- Every cached backward query reads the original matching's same retained inverse label. -/
private theorem cached_original_backward (owner : Fin 4) :
    ordinaryIndexCached.backward owner = (ParameterRoots.FibreMatching.bijection ordinaryMatching).backward owner :=
  (Bijection.Values.toBijection_backward _ ordinaryIndexValues owner).trans (ordinaryIndexValues.backward_eq owner)

/-- The actual owner of every original affine occurrence returns that occurrence through the saved inverse. -/
private theorem cached_owner_roundtrip (label : Fin 4) :
    ordinaryIndexCached.backward (AffineSelection.owner (ParameterRoots.FibreMatching.get ordinaryMatching label)) =
      label :=
  (congrArg ordinaryIndexCached.backward (cached_original_owner label).symm).trans
    (ordinaryIndexCached.backward_forward label)

/-- Every original ordinary owner is recovered from its cached inverse's same actual affine selection. -/
private theorem cached_owner_complete (owner : Fin 4) :
    AffineSelection.owner (ParameterRoots.FibreMatching.get ordinaryMatching (ordinaryIndexCached.backward owner)) =
      owner :=
  (cached_original_owner (ordinaryIndexCached.backward owner)).symm.trans (ordinaryIndexCached.forward_backward owner)

end FourTwo

section Normalization

open Purelib.Approximation.Gaussian

namespace FourTwo

/-- Normalize the actual acquired ordinary output through its same saved higher-power input and unit cache.

The original selected owner reads the existing output vector. Its saved
quotient division and actual input preparation supply the normalized
program and unit power before any independent comparison requests.
-/
private def normalized :
    (reading : CoherentNamed) × (unitPower : CoherentNamed) × NamedEquivalent reading.name unitPower.name := by
  let entry := ParameterRoots.FibreMatching.get ordinaryMatching (0 : Fin 4)
  let position := (ParameterRoots.FibreMatching.positions ordinaryMatching).get (0 : Fin 4)
  let index := roots.nativeIndex position.1 position.2
  let division := ParameterRoots.FibreMatching.division ordinaryMatching index
  let preparation := inputs.preparation position.1 position.2
  let unit := Progressive.InputPreparation.geometric (charts.coordinates position.1)
    (roots.parameter index) preparation
  have sameUnit := Progressive.InputPreparation.geometric_eq (charts.coordinates position.1)
    (roots.parameter index) preparation
  let output := ((Curve.FibrePreparation.outputs ordinaryFibre).get entry.owner).val
  let value := CoherentNamed.ofApproximation output.toApproximation
  let base := CoherentNamed.Coherence.exact point
  let baseApart := Name.Apart.Exact.exactApart point (payment.reciprocal_bound outside).1
  let compared := AffineSelection.normalized_equivalent entry division unit sameUnit base value baseApart
    entry.baseEquivalent (entry.valueEquivalent.trans entry.outputEquivalent)
  let reading := CoherentNamed.divPower (Name.Coherent.Power.namedPower value (mixed42).infinityBasePower)
    base baseApart (mixed42).infinityRootPower
  let unitPower := Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation unit.toApproximation)
    (mixed42).infinityBasePower
  exact ⟨reading, unitPower, compared⟩

/-- Pay the actual mixed normalized programs at independent requested starts. -/
private def normalizedPayment := normalized.2.2.compare 13 29 (1 / 64) tolerance_positive

/-- The mixed normalization retains both unequal requested observation floors. -/
private theorem normalized_floors : 13 ≤ normalizedPayment.leftIndex ∧ 29 ≤ normalizedPayment.rightIndex :=
  ⟨normalizedPayment.left_ge, normalizedPayment.right_ge⟩

/-- Both later observations spend the same retained mixed normalization comparison. -/
private theorem normalized_later :
    normSq ((Sampling.approximation normalized.1.name).sample (normalizedPayment.leftIndex + 2) -
      (Sampling.approximation normalized.2.1.name).sample (normalizedPayment.rightIndex + 7)) < 1 / 64 :=
  normalizedPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

namespace OuterFrame

/-- Retain the original fixed curve's actual branch-coordinate owner before choosing its paid grid. -/
private def neighborhoods := (mixed42).branchNeighborhoods

/-- The fixed quadratic readback supplies the genuine higher-degree grid branch. -/
private theorem higher : 1 < (mixed42).polynomial.natDegree :=
  Eq.mpr (congrArg (fun value : Nat => 1 < value) degree) (by decide)

/-- Construct the actual paid grid, common infinity fibres and both physical endpoint tables from saved inputs. -/
private def complete := prepareFrameFibres mixed42 products charts rows 3 retained neighborhoods higher 7 11

/-- Read the exact original paid grid/source preparation returned by the automatic factory. -/
private def grid := complete.1

/-- Read the one matching cache indexed by original native frame vertex positions. -/
private def fibres := complete.2.1

/-- Read the two physical face projections of every actual saved signed source occurrence. -/
private def endpoints := complete.2.2

/-- Select the actual first native position without reducing a whole prepared grid. -/
private def first : Fin grid.sources.keys.length := ⟨0, grid.sources.keys_positive⟩

/-- The adjacent source is the original bounded cyclic successor of that saved position. -/
private def next := Fin.Cyclic.Successor.cyclicSuccessor grid.sources.keys_positive first

/-- Both neighboring signed occurrences retain their actual saved physical endpoint tables. -/
private def adjacentTables := (endpoints.get first, endpoints.get next)

/-- The next source's identical cached matching point is the preceding source's actual signed target. -/
private theorem adjacent_point : (fibres.get next).1.val =
    (grid.occurrences.get (Fin.cast grid.sources.positions_length.symm first)).key.2 :=
  fibres.finish_point first

/-- The actual retained outer frame uses the same internally chosen infinity payment radius. -/
private theorem paid_radius : grid.framed.bank.radius = grid.payment.radius.val := grid.radius_eq

end OuterFrame

end FourTwo

end Normalization

end TestPurelib.Curves.Superelliptic.Infinity.Parameters
