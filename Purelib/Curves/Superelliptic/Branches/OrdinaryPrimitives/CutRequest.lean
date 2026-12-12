module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Mismatch
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.ContactMismatch
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # A single reciprocal request paying the complete ordinary contact banks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {coordinates : Coordinates refined} {retained : Exteriors.Sewing.Coordinates sewing coordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {models : LeafModels coordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension}

/-- The full-side primitive error factor deduced from the two exact Models before any payment. -/
private def rowSeamFactor (rows : curve.RowPolynomials coefficients) (box : Box)
    (firstBound lastBound : Rational) (direction : Canonical) : Rational :=
  24 * rows.reciprocalVariationBound box (max (1 + 4 / firstBound) (1 + 4 / lastBound)) *
    normSq direction * ((1 : Rational) - 0) ^ 2

/-- Only the paid tolerance remains in the estimate from the two fixed original Models. -/
private theorem seamFactor_read (rows : curve.RowPolynomials coefficients) (box : Box)
    {firstBound lastBound firstFloor lastFloor tolerance : Rational}
    (coefficient : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    (direction : Canonical) :
    24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq direction * ((1 : Rational) - 0) ^ 2 =
      rowSeamFactor rows box firstBound lastBound direction * tolerance := by
  let range := max (1 + 4 / firstBound) (1 + 4 / lastBound)
  let weight := rows.reciprocalVariationBound box range
  have read : SeamCoefficientPayment.bound coefficient = weight :=
    coefficient.2.1.property.1.trans (congrArg (rows.reciprocalVariationBound box) coefficient.1.property.1)
  change 24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq direction * ((1 : Rational) - 0) ^ 2 =
    (24 * weight * normSq direction * ((1 : Rational) - 0) ^ 2) * tolerance
  rewrite [read]
  ring1

/-- Read the full-side factor of one actual internal leaf pair and its matched sheets. -/
public def InternalContacts.seamFactor (internal : coordinates.InternalContacts)
    (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (index : Fin (internal.get cell).geometry.pairs.length)
    (sheet : Fin degree.value) : Rational :=
  let first := (internal.firstModel cell index models sheet).2.val
  let last := (internal.lastModel cell index models sheet).2.val
  rowSeamFactor rows first.aligned.domain.2.val first.region.bound last.region.bound (internal.direction cell index)

/-- Read the corresponding full-side factor of one actual ordinary exterior contact. -/
public def exteriorSeamFactor (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (index : Fin exterior.count) (sheet : Fin degree.value) : Rational :=
  let contact := exterior.get index
  let first := (contact.firstModel models sheet).2.val
  let last := (contact.lastModel models sheet).2.val
  rowSeamFactor rows first.aligned.domain.2.val first.region.bound last.region.bound contact.direction

/-- The full-side primitive error factor is nonnegative when the first bound is positive. -/
private theorem rowSeamFactor_nonnegative (rows : curve.RowPolynomials coefficients) (box : Box)
    {firstBound lastBound : Rational} (firstPos : 0 < firstBound) (direction : Canonical) :
    0 ≤ rowSeamFactor rows box firstBound lastBound direction :=
  have rangeNonneg : 0 ≤ max (1 + 4 / firstBound) (1 + 4 / lastBound) :=
    (add_nonneg (by decide) (Field.div_nonneg_direct (by decide) firstPos.le)).trans (Basic.le_max_left _ _)
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) (rows.reciprocalVariationBound_nonnegative box _ rangeNonneg))
      (Gaussian.Norm.Basic.normSq_nonneg direction))
    (Arithmetic.sq_nonneg_direct _)

/-- A positive reciprocal request pays both original ordinary contact families.

Every original internal and exterior factor has the supplied common
bound at this tolerance. The readbacks use the same exact Models and
signed side lengths as their later independent comparison payments.
-/
@[expose] public def OrdinarySeamRequest (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) : Type :=
  {tolerance : Rational // 0 < tolerance ∧
    (∀ (cell : Fin faces.regulars.length) (index : Fin (internal.get cell).geometry.pairs.length)
        (sheet : Fin degree.value), internal.seamFactor rows models cell index sheet * tolerance ≤ target) ∧
    (∀ (index : Fin exterior.count) (sheet : Fin degree.value),
      exteriorSeamFactor exterior rows models index sheet * tolerance ≤ target)}

/-- Any smaller positive tolerance also satisfies an existing `OrdinarySeamRequest`. -/
@[expose] public def OrdinarySeamRequest.of_le {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts} {exterior : Exteriors.Sewing.Contacts sewing coordinates retained}
    {target : Rational} (request : OrdinarySeamRequest rows models internal exterior target)
    (tolerance : Rational) (positive : 0 < tolerance) (le : tolerance ≤ request.val) :
    OrdinarySeamRequest rows models internal exterior target :=
  ⟨tolerance, by
    refine ⟨positive, ?_, ?_⟩
    · intro cell index sheet
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct le
        (rowSeamFactor_nonnegative rows _ (internal.firstModel cell index models sheet).2.val.region.positive _)).trans
        (request.property.2.1 cell index sheet)
    · intro index sheet
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct le
        (rowSeamFactor_nonnegative rows _ ((exterior.get index).firstModel models sheet).2.val.region.positive _)).trans
        (request.property.2.2 index sheet)⟩

/-- Take the finite maximum on the original ordinary contact banks and pay the supplied seam error.

Every original cell, dyadic pair, exterior candidate and incoming sheet
is visited at its retained index. The bound is chosen before any Model,
primitive or signed comparison observation is prepared for this request.
-/
public def prepareOrdinarySeamRequest (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) (requested : 0 < target) :
    OrdinarySeamRequest rows models internal exterior target := by
  let interior := internal.seamFactor rows models
  let outside := exteriorSeamFactor exterior rows models
  let innerMax (cell : Fin faces.regulars.length) :=
    Rational.maximum (fun index => Rational.maximum (interior cell index))
  let first := Rational.maximum innerMax
  let last := Rational.maximum (fun index => Rational.maximum (outside index))
  let limit := max first last
  let scale : Rational := limit + 1
  have limit_nonnegative : 0 ≤ limit :=
    (Rational.maximum_nonnegative innerMax).trans (Basic.le_max_left _ _)
  have scale_positive : 0 < scale :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct limit_nonnegative (by decide)
  have limit_le : limit ≤ scale :=
    (show limit = limit + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  let tolerance := target / scale
  have tolerance_positive : 0 < tolerance := Field.div_pos_direct requested scale_positive
  have scaled : scale * tolerance = target :=
    (Data.Rat.Fraction.mul_comm scale tolerance).trans
      (Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ scale_positive.ne')
  have pay (amount : Rational) (bound : amount ≤ limit) : amount * tolerance ≤ target :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (bound.trans limit_le) tolerance_positive.le).trans_eq scaled
  refine ⟨tolerance, tolerance_positive, ?_⟩
  constructor
  · intro cell index sheet
    have factor_le : interior cell index sheet ≤ limit :=
      (Rational.le_maximum (interior cell index) sheet).trans
        ((Rational.le_maximum (fun index => Rational.maximum (interior cell index)) index).trans
          ((Rational.le_maximum innerMax cell).trans (Basic.le_max_left _ _)))
    exact pay _ factor_le
  · intro index sheet
    have factor_le : outside index sheet ≤ limit :=
      (Rational.le_maximum (outside index) sheet).trans
        ((Rational.le_maximum (fun index => Rational.maximum (outside index)) index).trans (Basic.le_max_right _ _))
    exact pay _ factor_le

namespace OrdinarySeamRequest

variable {rows : curve.RowPolynomials coefficients} {internal : coordinates.InternalContacts}
  {exterior : Exteriors.Sewing.Contacts sewing coordinates retained} {target : Rational}

/-- The original internal coefficient payment reads the selected common bound. -/
public theorem internal_le (request : OrdinarySeamRequest rows models internal exterior target)
    (paid : LeafRefinements models request.val)
    (cell : Fin faces.regulars.length) (index : Fin (internal.get cell).geometry.pairs.length)
    (sheet : Fin degree.value) :
    let coefficient := internal.prepareCoefficientPayment cell index rows paid sheet request.property.1
    24 * SeamCoefficientPayment.bound coefficient * request.val *
      normSq (internal.direction cell index) * ((1 : Rational) - 0) ^ 2 ≤ target := by
  let coefficient := internal.prepareCoefficientPayment cell index rows paid sheet request.property.1
  let direction := internal.direction cell index
  have raw : internal.seamFactor rows models cell index sheet * request.val ≤ target :=
    request.property.2.1 cell index sheet
  have read := seamFactor_read rows _ coefficient direction
  exact read.trans_le raw

/-- The original exterior coefficient payment reads the selected common bound. -/
public theorem exterior_le (request : OrdinarySeamRequest rows models internal exterior target)
    (paid : LeafRefinements models request.val) (index : Fin exterior.count) (sheet : Fin degree.value) :
    let contact := exterior.get index
    let coefficient := contact.prepareCoefficientPayment rows paid sheet request.property.1
    24 * SeamCoefficientPayment.bound coefficient * request.val *
      normSq contact.direction * ((1 : Rational) - 0) ^ 2 ≤ target := by
  let contact := exterior.get index
  let coefficient := contact.prepareCoefficientPayment rows paid sheet request.property.1
  exact (seamFactor_read rows _ coefficient contact.direction).trans_le (request.property.2.2 index sheet)

end OrdinarySeamRequest

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
