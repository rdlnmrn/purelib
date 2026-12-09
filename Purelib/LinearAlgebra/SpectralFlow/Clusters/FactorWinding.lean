module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.BoxSpectrum
import Purelib.Polynomial.Winding.Box.Power
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Clearance.Box.Boundary.Power
import Purelib.Polynomial.Clearance.Box.Boundary.Constant
import Purelib.Polynomial.Clearance.Box.Region.Factor
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Data.List.GetD

/-! Factor clearances and weighted contour readings for original spectral polynomials. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Polynomial.Dense
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Basic (DensePolynomial)
open Dense.Gaussian
open Dense.Gaussian.Multiplicity.Basis
open Dense.Gaussian.Multiplicity.Basis.Positive (PositiveEntry)
open Dense.Gaussian.Squarefree.Decomposition
open Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- Transfer a boundary clearance to the original factor of a checked product.

The cofactor's coefficient-computed closed-box ceiling pays the factor's
positive margin on the same boundary. -/
private def boundaryFactor {source factor cofactor : CoefficientPolynomial} {box : Box}
    (clearance : BoundaryClearance source box)
    (identity : Factorization.Identity.ProductIdentity source factor cofactor) :
    BoundaryClearance factor box := by
  let margin := Clearance.Box.Region.RegionClearance.cofactorMargin cofactor box
  have marginPositive : 0 < margin := Clearance.Box.Region.RegionClearance.cofactorMargin_positive cofactor box
  refine ⟨clearance.bound / margin, Rat.Fraction.Order.Field.div_pos_direct clearance.positive marginPositive, ?_⟩
  intro point boundary
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
  apply (Rat.Fraction.Order.Field.div_le_iff_pos marginPositive).mpr
  have original := clearance.lower point boundary
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical,
    Factorization.Identity.eval_factorization identity,
    Gaussian.Norm.Basic.normSq_mul] at original
  exact original.trans (Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Clearance.Box.Region.RegionClearance.cofactor_le_margin cofactor box boundary.1)
    (Gaussian.Norm.Basic.normSq_nonneg _))

/-- Transfer a product's boundary clearance to its left factor. -/
private def leftFactor {left right : CoefficientPolynomial} {box : Box}
    (clearance : BoundaryClearance (left * right) box) : BoundaryClearance left box :=
  boundaryFactor clearance (Factorization.Identity.factorizationOfCandidateEvals _ _ _
    (fun point _ => DensePolynomial.eval_mul left right point))

/-- Transfer a product's boundary clearance to its right factor. -/
private def rightFactor {left right : CoefficientPolynomial} {box : Box}
    (clearance : BoundaryClearance (left * right) box) : BoundaryClearance right box :=
  boundaryFactor clearance (Factorization.Identity.factorizationOfCandidateEvals
    (left * right) right left (fun point _ => by rw [DensePolynomial.eval_mul, Gaussian.Basic.mul_comm]))

/-- A positive power's clearance supplies a clearance for its original base. -/
private def powerBase {p : CoefficientPolynomial} {box : Box} (exponent : Nat) (positive : 0 < exponent)
    (clearance : BoundaryClearance (Dense.Gaussian.Power.polynomialPower p exponent) box) :
    BoundaryClearance p box := by
  cases exponent with
  | zero => exact (Nat.not_lt_zero 0 positive).elim
  | succ exponent => exact leftFactor clearance

/-- The original powered factor winding sum, in the displayed multiplicity order. -/
@[expose] def factorWindingSum (entries : List PositiveEntry) (box : Box) : Int :=
  entries.foldr (fun entry tail =>
    (entry.multiplicity : Int) * Winding.Box.Basic.quadrupledBoxWinding entry.part.polynomial box + tail) 0

/-- Each original positive factor receives a clearance from the retained product's clearance.

The finite recursion follows the original ordered product, retaining each
factor and its positive multiplicity. -/
def positiveFactorClearance (entries : List PositiveEntry) {box : Box}
    (clearance : BoundaryClearance (Product.positivePolynomial entries) box)
    (index : Fin entries.length) : BoundaryClearance (entries.get index).part.polynomial box := by
  induction entries with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
      change BoundaryClearance (Dense.Gaussian.Power.polynomialPower head.part.polynomial head.multiplicity *
        Product.positivePolynomial tail) box at clearance
      refine Fin.cases ?_ (fun next => ?_) index
      · exact powerBase head.multiplicity head.multiplicityPositive (leftFactor clearance)
      · exact ih (rightFactor clearance) next

/-- A clear weighted product has the sum of its original powered-factor windings. -/
theorem positiveProductWinding (entries : List PositiveEntry) (box : Box) (proper : box.Proper)
    (clearance : BoundaryClearance (Product.positivePolynomial entries) box) :
    Winding.Box.Basic.quadrupledBoxWinding (Product.positivePolynomial entries) box = factorWindingSum entries box := by
  induction entries with
  | nil =>
      change Winding.Box.Basic.quadrupledBoxWinding (DensePolynomial.constant 1) box = 0
      exact Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant one_ne_zero box
  | cons head tail ih =>
      let headClear := powerBase head.multiplicity head.multiplicityPositive (leftFactor clearance)
      let tailClear := rightFactor clearance
      change Winding.Box.Basic.quadrupledBoxWinding
        (Dense.Gaussian.Power.polynomialPower head.part.polynomial head.multiplicity * Product.positivePolynomial tail)
          box = _
      rw [Winding.Box.Product.quadrupledBoxWinding_mul_of_boundaryClearances _ _ box proper
        (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance headClear head.multiplicity) tailClear,
        Winding.Box.Power.quadrupledBoxWinding_polynomialPower proper headClear, ih tailClear]
      rfl

/-- Transfer the source clearance to the retained positive multiplicity product.

The original nonzero unit and the decomposition's exact factorization supply
the cofactor bound on the same spectral box. -/
def decompositionProductClearance {p : CoefficientPolynomial}
    (decomposition : Squarefree.Decomposition p) {box : Box}
    (clearance : BoundaryClearance p box) :
    BoundaryClearance (Product.positivePolynomial decomposition.positiveMultiplicityEntries) box := by
  have identity := decomposition.positiveMultiplicityProductIdentity
  exact boundaryFactor clearance (by
    apply Factorization.Identity.factorizationOfCandidateEvals
    intro point _
    have evaluation := Factorization.Identity.eval_factorization identity point
    rw [DensePolynomial.eval_constant] at evaluation
    rw [DensePolynomial.eval_constant]
    exact evaluation.trans (Gaussian.Basic.mul_comm _ _))

/-- Construct a boundary clearance for one indexed original multiplicity factor. -/
def decompositionFactorClearance {p : CoefficientPolynomial}
    (decomposition : Squarefree.Decomposition p) {box : Box}
    (clearance : BoundaryClearance p box) (index : Fin decomposition.positiveMultiplicityEntries.length) :
    BoundaryClearance (decomposition.positiveMultiplicityEntries.get index).part.polynomial box :=
  positiveFactorClearance decomposition.positiveMultiplicityEntries
    (decompositionProductClearance decomposition clearance) index

/-- The source contour reading is the weighted winding sum of its original multiplicity factors.

The source boundary clearance constructs the factor clearances. The retained
decomposition provides its actual nonzero scalar and checked product identity;
no factor winding or root-count equality is supplied as an assumption. -/
theorem decompositionWinding {p : CoefficientPolynomial} (decomposition : Squarefree.Decomposition p)
    (box : Box) (proper : box.Proper) (clearance : BoundaryClearance p box) :
    Winding.Box.Basic.quadrupledBoxWinding p box = factorWindingSum decomposition.positiveMultiplicityEntries box := by
  let unit := Positive.unitValue decomposition.multiplicityBasis.entries
  let product := Product.positivePolynomial decomposition.positiveMultiplicityEntries
  have identity := decomposition.positiveMultiplicityProductIdentity
  let productClear : BoundaryClearance product box := decompositionProductClearance decomposition clearance
  have sum := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity box proper identity
    (Clearance.Box.Boundary.Constant.gaussianConstant_boundaryClearance decomposition.multiplicityUnit_ne_zero box)
    productClear
  have unitZero : Winding.Box.Basic.quadrupledBoxWinding (DensePolynomial.constant unit) box = 0 :=
    Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant decomposition.multiplicityUnit_ne_zero box
  rw [unitZero, Int.zero_add, positiveProductWinding _ box proper productClear] at sum
  exact sum

/-- The retained isolation preserves the preprocessing's ordered multiplicity entries. -/
theorem spectrumPositiveEntries {n : Nat} {piece : Matrix.Hermitian.Path.RawPiece n} {t : Rational}
    (spectrum : PolynomialMatrix.Characteristic.BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩))
    (factors : List RootIsolation.FTA.Multiplicity.Basic.BoxFactor)
    (nonempty : factors ≠ []) (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise) :
    (factors.map fun factor => factor.entry) = preprocessing.decomposition.positiveMultiplicityEntries := by
  have factorEquation := PolynomialMatrix.Characteristic.isolate_factors piece.entries ⟨t, 0⟩
  rw [← spectrum.result_eq, observed] at factorEquation
  rw [factorEquation]
  let entries := preprocessing.decomposition.positiveMultiplicityEntries
  change ((entries.map RootIsolation.FTA.Multiplicity.Build.isolateBoxFactor).map
    fun factor => factor.entry) = entries
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      change head :: ((tail.map RootIsolation.FTA.Multiplicity.Build.isolateBoxFactor).map
        fun factor => factor.entry) = head :: tail
      rw [ih]

/-- The actual positive isolation's original factor entries give its source contour reading.

The factor list is the same one returned by the retained spectral isolation.
The source clearance is transferred through the original preprocessing rather
than requiring independently supplied factor clearances. -/
theorem spectrumPositiveWinding {n : Nat} {piece : Matrix.Hermitian.Path.RawPiece n} {t : Rational}
    (spectrum : PolynomialMatrix.Characteristic.BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩))
    (factors : List RootIsolation.FTA.Multiplicity.Basic.BoxFactor)
    (nonempty : factors ≠ []) (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (box : Box) (proper : box.Proper)
    (clearance : BoundaryClearance (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩) box) :
    Winding.Box.Basic.quadrupledBoxWinding
        (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩) box =
      factorWindingSum (factors.map fun factor => factor.entry) box := by
  have entriesEquation := spectrumPositiveEntries spectrum preprocessing factors nonempty pairwise observed
  let source := PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩
  have normalized : source.normalize = source := DensePolynomial.normalize_normalize _
  have normalizedClear : BoundaryClearance source.normalize box := normalized.symm ▸ clearance
  have comparison := decompositionWinding preprocessing.decomposition box proper normalizedClear
  rw [Winding.Box.Basic.quadrupledBoxWinding_normalize, ← entriesEquation] at comparison
  exact comparison

/-- Transfer the source boundary clearance to the indexed original spectral factor.

The factor is selected from the actual isolation list, with its preprocessing
index recovered through the exact ordered-entry equality. -/
def spectrumFactorClearance {n : Nat} {piece : Matrix.Hermitian.Path.RawPiece n} {t : Rational}
    (spectrum : PolynomialMatrix.Characteristic.BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩))
    (factors : List RootIsolation.FTA.Multiplicity.Basic.BoxFactor)
    (nonempty : factors ≠ []) (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    {box : Box}
    (clearance : BoundaryClearance (PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩) box)
    (factor : Fin factors.length) : BoundaryClearance (factors.get factor).entry.part.polynomial box := by
  have entriesEq := spectrumPositiveEntries spectrum preprocessing factors nonempty pairwise observed
  have bound : factor.val < preprocessing.decomposition.positiveMultiplicityEntries.length := by
    rw [← entriesEq, Data.List.Map.length_map]
    exact factor.isLt
  let selected : Fin preprocessing.decomposition.positiveMultiplicityEntries.length := ⟨factor.val, bound⟩
  let source := PolynomialMatrix.Characteristic.atParameter piece.entries ⟨t, 0⟩
  have normalized : source.normalize = source := DensePolynomial.normalize_normalize _
  have normalizedClear : BoundaryClearance source.normalize box := normalized.symm ▸ clearance
  have result := decompositionFactorClearance preprocessing.decomposition normalizedClear selected
  have same : (preprocessing.decomposition.positiveMultiplicityEntries.get selected) = (factors.get factor).entry := by
    have mappedBound : factor.val < (factors.map fun item => item.entry).length := by
      rw [Data.List.Map.length_map]
      exact factor.isLt
    have sameRead : preprocessing.decomposition.positiveMultiplicityEntries[factor.val]'bound =
        (factors.map fun item => item.entry)[factor.val]'mappedBound := by
      have optional := congrArg (fun values => Data.List.getElem? values factor.val) entriesEq
      rw [Data.List.getElem?_eq_getElem _ _ mappedBound, Data.List.getElem?_eq_getElem _ _ bound] at optional
      exact (Option.some.inj optional).symm
    exact sameRead.trans (Data.List.Map.getElem_map (fun item => item.entry) factors factor.val factor.isLt mappedBound)
  rw [same] at result
  exact result

/-- A nonzero degree-zero polynomial has zero quadrupled box winding on any box. -/
theorem quadrupledBoxWinding_of_degree_zero {p : CoefficientPolynomial} (nonzero : p.isZero = false)
    (degree : p.natDegree = 0) (target : Box) :
    Winding.Box.Basic.quadrupledBoxWinding p target = 0 := by
  have normalized : p.normalize = Dense.Gaussian.Constants.gaussianConstant p.leadingCoeff :=
    DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degree
  calc
    Winding.Box.Basic.quadrupledBoxWinding p target =
        Winding.Box.Basic.quadrupledBoxWinding p.normalize target :=
      (Winding.Box.Basic.quadrupledBoxWinding_normalize p target).symm
    _ = Winding.Box.Basic.quadrupledBoxWinding
        (Dense.Gaussian.Constants.gaussianConstant p.leadingCoeff) target := by rw [normalized]
    _ = 0 := Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant
      (DensePolynomial.leadingCoeff_ne_zero nonzero) target

/-- Equal quadrupled natural counts identify the underlying natural numbers. -/
theorem nat_eq_of_four_mul_eq {left right : Nat} (equal : (4 : Int) * (left : Int) = 4 * (right : Int)) :
    left = right := by
  apply Int.ofNat.inj
  exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero 3)) equal

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
