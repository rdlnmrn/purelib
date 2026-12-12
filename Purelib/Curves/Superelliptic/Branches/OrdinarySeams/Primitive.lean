module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Comparison
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Offset
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Roots

/-! Retained oriented offsets of the fixed full-row primitives on exterior contacts. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {sewing : exteriors.Sewing} {leafCoordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates refined}
  {retained : PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Coordinates sewing leafCoordinates}
  {current start : Nat} {tolerance : Fraction.Rational}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

namespace Contacts.Refinements

variable {contacts : Contacts sewing leafCoordinates retained}
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {paid : Refinements contacts models tolerance}

namespace Primitives

/-- The two actual primitive start values and their retained canonical oriented difference.

These are the same once-stored full mixed primitives at the same global
maximum. Their evaluations at the actual signed-edge start are retained
once. The difference is data, not a claim that every cut jump vanishes.
-/
@[expose] def Offset (primitives : Primitives rows paid) (index : Fin contacts.count)
    (sheet : Fin degree.value) : Type :=
  Curve.RowPolynomials.MixedPrimitive.SeamOffset (primitives.first index sheet) (primitives.last index sheet)
    (contacts.get index).origin

/-- Evaluate the two original fixed primitives once at the canonical signed start and retain their offset. -/
def prepareOffset (primitives : Primitives rows paid) (index : Fin contacts.count) (sheet : Fin degree.value) :
    Offset primitives index sheet :=
  let origin := (contacts.get index).origin
  let firstPrimitive := primitives.first index sheet
  let lastPrimitive := primitives.last index sheet
  let first := firstPrimitive.primitive.value.eval origin
  let last := lastPrimitive.primitive.value.eval origin
  ⟨⟨first, rfl⟩, ⟨last, rfl⟩, ⟨first - last, rfl⟩⟩

/-- One actual retained oriented start offset at every original canonical contact and incoming sheet. -/
@[expose] def Offsets (primitives : Primitives rows paid) :=
  DependentVector fun index : Fin contacts.count =>
    DependentVector fun sheet : Fin degree.value => Offset primitives index sheet

/-- Materialize all oriented start differences while preserving the original contact and sheet order. -/
def prepareOffsets (actualDegree : Nat.Positive.RootDegree)
    {curve : Curve actualDegree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth} {exteriors : Refinement.Exteriors refined}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates}
    {contacts : Contacts sewing leafCoordinates retained}
    {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {paid : Refinements contacts models tolerance} (primitives : Primitives rows paid) : Offsets primitives :=
  let count := contacts.count
  let sheets := actualDegree.value
  DependentVector.ofFn (size := count) fun index =>
    DependentVector.ofFn (size := sheets) fun sheet => primitives.prepareOffset index sheet

namespace Offset

variable {primitives : Primitives rows paid} {index : Fin contacts.count} {sheet : Fin degree.value}

/-- Read the same stored oriented start-value difference. -/
@[expose] def value (offset : Offset primitives index sheet) : Canonical := offset.2.2.val

/-- The stored offset equals the two original primitive start evaluations' actual difference. -/
theorem value_eq (offset : Offset primitives index sheet) :
    offset.value = (primitives.first index sheet).primitive.value.eval (contacts.get index).origin -
      (primitives.last index sheet).primitive.value.eval (contacts.get index).origin :=
  offset.2.2.property.trans (congrArg₂ (fun first last : Canonical => first - last)
    offset.1.property offset.2.1.property)

/-- The retained difference aligns the same two primitive values exactly at the canonical signed start. -/
theorem at_origin (offset : Offset primitives index sheet) :
    offset.value + (primitives.last index sheet).primitive.value.eval (contacts.get index).origin =
      (primitives.first index sheet).primitive.value.eval (contacts.get index).origin :=
  (congrArg (fun value : Canonical => value +
    (primitives.last index sheet).primitive.value.eval (contacts.get index).origin) offset.value_eq).trans
      (_root_.sub_add_cancel _ _)

/-- The same retained oriented offset controls drift on the whole actual signed edge.

Only the additive start difference translates the second fixed primitive.
Both complete polynomials, independent sheets/programs and the actual
canonical direction remain unchanged. Non-tree period defects survive.
-/
theorem drift_le (offset : Offset primitives index sheet)
    (coefficient : CoefficientPayment rows paid index sheet)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance)
    {parameter : Fraction.Rational} (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1) :
    normSq ((primitives.first index sheet).primitive.value.eval
        (Affine.line (contacts.get index).origin (contacts.get index).direction parameter) -
      (offset.value + (primitives.last index sheet).primitive.value.eval
        (Affine.line (contacts.get index).origin (contacts.get index).direction parameter))) ≤
      24 * coefficient.bound * tolerance * normSq (contacts.get index).direction * parameter ^ 2 := by
  let origin := (contacts.get index).origin
  let direction := (contacts.get index).direction
  let first := primitives.first index sheet
  let last := primitives.last index sheet
  have increment := primitives.increment_gap_le coefficient ordered positive
    (first := parameter) (last := 0) parameterUnit (by decide)
  have clockRead : parameter - 0 = parameter :=
    (Fraction.Arithmetic.sub_eq_add_neg_direct parameter 0).trans (AddZeroClass.add_zero parameter)
  have normalized : normSq ((first.primitive.value.eval (Affine.line origin direction parameter) -
        first.primitive.value.eval origin) -
      (last.primitive.value.eval (Affine.line origin direction parameter) - last.primitive.value.eval origin)) ≤
      24 * coefficient.bound * tolerance * normSq direction * parameter ^ 2 := by
    simpa only [-eq_self, -iff_self, Affine.line_zero, clockRead] using increment
  have algebra (first firstOrigin last lastOrigin : Canonical) :
      first - ((firstOrigin - lastOrigin) + last) = (first - firstOrigin) - (last - lastOrigin) := by ring1
  have offsetRead := congrArg (fun value : Canonical => first.primitive.value.eval
    (Affine.line origin direction parameter) -
      (value + last.primitive.value.eval (Affine.line origin direction parameter))) offset.value_eq
  exact (congrArg normSq (offsetRead.trans (algebra _ _ _ _))).trans_le normalized

end Offset

end Primitives

end Contacts.Refinements

namespace Contacts

/-- The actual contact payments, same fixed primitive bank, uniform row bounds and all oriented start offsets.

The exact dependent product stores existing finite selections and original
polynomial/primitive values. Its four stages share the same completed
Model bank and one actual selected global refinement index.
-/
@[expose] def PrimitivePreparation (contacts : Contacts sewing leafCoordinates retained)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    (tolerance : Fraction.Rational) :=
  (paid : Refinements contacts models tolerance) ×
  (primitives : Refinements.Primitives rows paid) ×
    Refinements.CoefficientPayments rows paid × Refinements.Primitives.Offsets primitives

/-- Complete the actual fixed full-row primitive/offset preparation from the retained canonical contacts.

Every uniform contact payment is saved before the maximum is read. The
original complete primitive producer runs once per Model, and its same
returned values supply both the oriented offset bank and later estimates.
No caller supplies a numerical maximum, comparison gap or analytic match.
-/
def preparePrimitives (actualDegree : Nat.Positive.RootDegree)
    {curve : Curve actualDegree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth} {exteriors : Refinement.Exteriors refined}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates}
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    (contacts : Contacts sewing leafCoordinates retained)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    PrimitivePreparation contacts models rows tolerance :=
  let paid := Contacts.prepareRefinements actualDegree contacts models tolerance positive
  let coefficient := Refinements.prepareCoefficientPayments actualDegree rows paid positive
  let primitives := Refinements.preparePrimitives rows models paid
  let offsets := Refinements.Primitives.prepareOffsets actualDegree primitives
  ⟨paid, primitives, coefficient, offsets⟩

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
