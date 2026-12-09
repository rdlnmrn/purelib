module

public import Purelib.Curves.Hyperelliptic.Preparation.Nodal
public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.GCD
public import Purelib.Polynomial.Clearance.Box.Region.Point
import Purelib.Polynomial.Dense.Gaussian.Coprime.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.LinearFactor
import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # A unique ordinary node of an exact Gaussian-rational fibre

A retained degree-one derivative gcd supplies its own exact node from its
original linear coefficients. The two Euclidean cofactors yield the remaining squarefree polynomial
and a positive cofactor clearance around that same point.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticDegreeShape)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
open Purelib.Polynomial.Dense.Gaussian.LinearFactor
open Purelib.Polynomial.Dense.Gaussian.Roots
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Clearance.Box.Region

/-- A normalized linear coefficient table has its displayed leading coefficient as derivative. -/
private theorem linearSlope {polynomial : CoefficientPolynomial} {leading trailing : Canonical}
    (coeffs : polynomial.normalize.coeffs = [leading, trailing]) (point : Canonical) :
    (GCD.derivative polynomial).eval point = leading := by
  change (Dense.Derivative.derivative polynomial).eval point = _
  rewrite [← Dense.Derivative.derivative_normalize polynomial, Dense.Derivative.eval_derivative, coeffs]
  change (0 * point + 0) * point + (0 * point + leading) = leading
  ring1

/-- The original monic factor at the selected point has derivative one. -/
private theorem factorSlope (root point : Canonical) :
    (GCD.derivative (linearFactor root)).eval point = 1 :=
  linearSlope (polynomial := linearFactor root) (leading := 1) (trailing := -root)
    (congrArg DensePolynomial.coeffs
      (DensePolynomial.normalize_linear_of_leading_ne_zero (by decide +kernel : (1 : Canonical) ≠ 0))) point

/-- A linear derivative gcd computes the original square factor and its squarefree cofactor.

For the retained identities p = gA and p' = gB, the cofactor after the
monic node square is the original leading coefficient of g times B − A'.
The retained unit combination of A and B supplies a Bézout identity for
that cofactor and its derivative.
-/
private def nodeOfLinearGCD {polynomial : CoefficientPolynomial} {genus : Nat}
    (nonzero : polynomial.isZero = false) (shape : HyperellipticDegreeShape polynomial genus)
    (common : Dense.GCD.BezoutResult polynomial (GCD.derivative polynomial))
    (root : Linear.RootData common.gcd) : Node polynomial genus root.point := by
  let linear := linearFactor root.point
  let tail := common.qFactor - GCD.derivative common.pFactor
  let cofactor := DensePolynomial.scale root.leading tail
  let square := Power.power linear 2
  let original : ProductIdentity polynomial common.gcd common.pFactor :=
    factorizationOfCandidateEvals polynomial common.gcd common.pFactor (fun point _ => common.pIdentity point)
  have quotientEval (point : Canonical) :
      common.pFactor.eval point = linear.eval point * tail.eval point := by
    have derivative := eval_derivative_factorization original point
    change (GCD.derivative polynomial).eval point =
      (Dense.Derivative.derivative (common.gcd * common.pFactor)).eval point at derivative
    rewrite [common.qIdentity point, Dense.Derivative.eval_derivative_mul] at derivative
    change _ = (GCD.derivative common.gcd).eval point * common.pFactor.eval point +
      common.gcd.eval point * (GCD.derivative common.pFactor).eval point at derivative
    have rootEval (p : Canonical) : common.gcd.eval p = root.leading * (p - root.point) := by
      have h0 : root.leading * root.point + root.trailing = 0 :=
        (root.eval_eq root.point).symm.trans root.root
      rw [root.eval_eq p]
      calc
        root.leading * p + root.trailing =
            root.leading * (p - root.point) + (root.leading * root.point + root.trailing) := by ring1
        _ = root.leading * (p - root.point) := by rw [h0, add_zero]
    rewrite [linearSlope root.normalizedCoeffs point, rootEval point] at derivative
    apply Canonical.mul_right_cancel_of_nonzero root.leadingNonzero
    change _ = (linearFactor root.point).eval point *
      (common.qFactor - GCD.derivative common.pFactor).eval point * root.leading
    rewrite [linearFactor_eval, DensePolynomial.eval_sub]
    calc
      _ = (root.leading * common.pFactor.eval point +
        root.leading * (point - root.point) * (GCD.derivative common.pFactor).eval point) -
        root.leading * (point - root.point) * (GCD.derivative common.pFactor).eval point := by ring1
      _ = _ := by rewrite [← derivative]; ring1
  let quotientIdentity : ProductIdentity common.pFactor linear tail :=
    factorizationOfCandidateEvals common.pFactor linear tail (fun point _ => quotientEval point)
  have derivativeQuotient (point : Canonical) : common.qFactor.eval point =
      (2 : Canonical) * tail.eval point + linear.eval point * (GCD.derivative tail).eval point := by
    have product := eval_derivative_factorization quotientIdentity point
    change _ = (Dense.Derivative.derivative (linear * tail)).eval point at product
    rewrite [Dense.Derivative.eval_derivative_mul] at product
    change _ = (GCD.derivative (linearFactor root.point)).eval point * tail.eval point +
      linear.eval point * (GCD.derivative tail).eval point at product
    rewrite [factorSlope] at product
    have remainder : tail.eval point = common.qFactor.eval point -
        (GCD.derivative common.pFactor).eval point := DensePolynomial.eval_sub _ _ _
    calc
      _ = tail.eval point + (GCD.derivative common.pFactor).eval point := by rewrite [remainder]; ring1
      _ = _ := by rewrite [product]; ring1
  have atRoot : linear.eval root.point = 0 :=
    (linearFactor_eval root.point root.point).trans (sub_self _)
  have tailAtRoot : tail.eval root.point ≠ 0 := by
    intro zero
    have unit := common.factorIdentity root.point
    rewrite [quotientEval root.point, derivativeQuotient root.point, atRoot, zero] at unit
    exact (by decide +kernel : (1 : Canonical) ≠ 0) (unit.trans (by ring1))
  have atNode : cofactor.eval root.point ≠ 0 := by
    change (DensePolynomial.scale root.leading tail).eval root.point ≠ 0
    rewrite [DensePolynomial.eval_scale]
    exact ExplicitField.mul_ne_zero root.leadingNonzero tailAtRoot
  have cofactorNonzero := DensePolynomial.isZero_false_of_eval_ne atNode
  let left := DensePolynomial.scale root.leading⁻¹
    (common.factorLeft * linear + DensePolynomial.scale 2 common.factorRight)
  let right := DensePolynomial.scale root.leading⁻¹ (common.factorRight * linear)
  have bezout (point : Canonical) : 1 = left.eval point * cofactor.eval point +
      right.eval point * (GCD.derivative cofactor).eval point := by
    have unit := common.factorIdentity point
    rewrite [quotientEval point, derivativeQuotient point] at unit
    change _ = (DensePolynomial.scale root.leading⁻¹
        (common.factorLeft * linear + DensePolynomial.scale 2 common.factorRight)).eval point *
      (DensePolynomial.scale root.leading tail).eval point +
      (DensePolynomial.scale root.leading⁻¹ (common.factorRight * linear)).eval point *
      (Dense.Derivative.derivative (DensePolynomial.scale root.leading tail)).eval point
    rewrite [DensePolynomial.eval_scale, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_scale, DensePolynomial.eval_scale, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, Dense.Derivative.eval_derivative_scale]
    calc
      _ = _ := unit
      _ = _ := by
        have invert := Canonical.inv_mul_cancel root.leading root.leadingNonzero
        calc
          _ = (root.leading⁻¹ * root.leading) *
            (common.factorLeft.eval point * (linear.eval point * tail.eval point) +
              common.factorRight.eval point * (2 * tail.eval point + linear.eval point *
                (Dense.Derivative.derivative tail).eval point)) := by rewrite [invert, Basic.one_mul]; rfl
          _ = _ := by ring1
  have squarefree : Squarefree.Basic.SquarefreeCertificate cofactor :=
    Coprime.Evaluation.coprimeCertificateOfIdentity cofactor (GCD.derivative cofactor)
      (.inl cofactorNonzero) left right bezout
  have equation (point : Canonical) : polynomial.eval point = square.eval point * cofactor.eval point := by
    have rootEval : common.gcd.eval point = root.leading * (point - root.point) := by
      have h0 : root.leading * root.point + root.trailing = 0 :=
        (root.eval_eq root.point).symm.trans root.root
      rw [root.eval_eq point]
      calc
        root.leading * point + root.trailing =
            root.leading * (point - root.point) + (root.leading * root.point + root.trailing) := by ring1
        _ = root.leading * (point - root.point) := by rw [h0, add_zero]
    rewrite [common.pIdentity point, quotientEval point, rootEval]
    change _ = (Power.power (linearFactor root.point) 2).eval point *
      (DensePolynomial.scale root.leading tail).eval point
    rewrite [Power.eval_power, linearFactor_eval, DensePolynomial.eval_scale]
    ring1
  have factorization : ProductIdentity polynomial square cofactor :=
    factorizationOfCandidateEvals polynomial square cofactor (fun point _ => equation point)
  let one : CoefficientPolynomial := DensePolynomial.constant 1
  have oneLeading : Leading.LeadingTerm one 0 1 := Leading.LeadingTerm.constant (by decide +kernel)
  have linearNonzero : linear.isZero = false := linearFactor_isZero_false _
  have firstNonzero := DensePolynomial.isZero_mul_eq_false oneLeading.nonzero linearNonzero
  have squareNonzero : square.isZero = false := DensePolynomial.isZero_mul_eq_false firstNonzero linearNonzero
  have squareDegree : square.natDegree = 2 := by
    change ((one * linear) * linear).natDegree = _
    rewrite [DensePolynomial.natDegree_mul firstNonzero linearNonzero,
      DensePolynomial.natDegree_mul oneLeading.nonzero linearNonzero,
      oneLeading.degree_eq, linearFactor_natDegree]
    rfl
  have normalized : ProductIdentity polynomial.normalize square cofactor :=
    factorizationOfCandidateEvals polynomial.normalize square cofactor (fun point _ =>
      (DensePolynomial.eval_normalize polynomial point).trans (equation point))
  have degrees := factor_natDegree_add ((DensePolynomial.isZero_normalize polynomial).trans nonzero)
    (DensePolynomial.normalize_normalize polynomial) squareNonzero cofactorNonzero normalized
  rewrite [DensePolynomial.natDegree_normalize, squareDegree] at degrees
  let power : RootPower polynomial root.point :=
    ⟨2, square, rfl, cofactor, atNode, factorization, (Nat.le_add_right 2 _).trans_eq degrees⟩
  exact ⟨shape, power, rfl, squarefree⟩

/-- A synthetic reading at a nonroot produces a unit combination with the exact linear factor. -/
private theorem syntheticUnit {polynomial : CoefficientPolynomial} {root : Canonical}
    (division : Dense.Division.Synthetic.Result polynomial root)
    (nonzero : division.remainder ≠ 0) (point : Canonical) :
    (1 : Canonical) = division.remainder⁻¹ * polynomial.eval point +
      (DensePolynomial.scale (-division.remainder⁻¹) division.quotient).eval point *
        (linearFactor root).eval point := by
  rewrite [division.eval_eq point, DensePolynomial.eval_scale, linearFactor_eval]
  calc
    _ = division.remainder⁻¹ * division.remainder := (Canonical.inv_mul_cancel _ nonzero).symm
    _ = _ := by ring1

/-- The derivative gcd of an original globally ordinary double-node certificate has degree one.

The original squarefree cofactor, its nonzero node reading and two
synthetic scans give a unit combination after dividing the fibre and its
derivative by the same linear factor. The actual Euclidean gcd therefore
divides that linear factor and also vanishes at the node.
-/
theorem Node.derivativeGCD_degree {polynomial : CoefficientPolynomial} {genus : Nat} {root : Canonical}
    (node : Node polynomial genus root) :
    (Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)).gcd.natDegree = 1 := by
  let linear := linearFactor root
  let cofactor := node.power.quotient
  let derivative := GCD.derivative cofactor
  let quotient := DensePolynomial.scale 2 cofactor + linear * derivative
  let squarefree := node.cofactorSquarefree
  let first := Dense.Division.Synthetic.divide cofactor root
  let second := Dense.Division.Synthetic.divide quotient root
  have firstNonzero : first.remainder ≠ 0 := fun zero =>
    node.power.quotient_nonzero (first.remainder_eval.symm.trans zero)
  have secondNonzero : second.remainder ≠ 0 := by
    rewrite [second.remainder_eval]
    change (DensePolynomial.scale (2 : Canonical) cofactor + linear * derivative).eval root ≠ 0
    rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_mul,
      linearFactor_eval, Basic.sub_self, Basic.zero_mul, Basic.add_zero]
    exact ExplicitField.mul_ne_zero (by decide +kernel) node.power.quotient_nonzero
  let firstAux := DensePolynomial.scale (-first.remainder⁻¹) first.quotient
  let secondAux := DensePolynomial.scale (-second.remainder⁻¹) second.quotient
  let right := firstAux * squarefree.right
  let left := DensePolynomial.constant first.remainder⁻¹ +
    firstAux * (linear * squarefree.left - DensePolynomial.scale 2 squarefree.right)
  have firstBezout (point : Canonical) :
      (1 : Canonical) = left.eval point * cofactor.eval point + right.eval point * quotient.eval point := by
    change _ = (DensePolynomial.constant first.remainder⁻¹ +
        firstAux * (linear * squarefree.left - DensePolynomial.scale 2 squarefree.right)).eval point *
      cofactor.eval point + (firstAux * squarefree.right).eval point *
        (DensePolynomial.scale 2 cofactor + linear * derivative).eval point
    simp only [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_scale, DensePolynomial.eval_constant, -eq_self, -iff_self]
    calc
      _ = first.remainder⁻¹ * cofactor.eval point + firstAux.eval point * linear.eval point :=
        syntheticUnit first firstNonzero point
      _ = first.remainder⁻¹ * cofactor.eval point +
        firstAux.eval point * linear.eval point * (1 : Canonical) := by ring1
      _ = _ := by
        have unit := squarefree.identity point
        change 1 = squarefree.left.eval point * cofactor.eval point + squarefree.right.eval point *
          derivative.eval point at unit
        rewrite [unit]
        ring1
  let multiplyLeft := secondAux * left
  let multiplyRight := DensePolynomial.constant second.remainder⁻¹ + secondAux * linear * right
  have unit (point : Canonical) : (1 : Canonical) =
      multiplyLeft.eval point * (linear.eval point * cofactor.eval point) +
        multiplyRight.eval point * quotient.eval point := by
    change _ = (secondAux * left).eval point * (linear.eval point * cofactor.eval point) +
      (DensePolynomial.constant second.remainder⁻¹ + secondAux * linear * right).eval point * quotient.eval point
    simp only [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant, -eq_self, -iff_self]
    calc
      _ = second.remainder⁻¹ * quotient.eval point + secondAux.eval point * linear.eval point :=
        syntheticUnit second secondNonzero point
      _ = second.remainder⁻¹ * quotient.eval point +
        secondAux.eval point * linear.eval point * (1 : Canonical) := by ring1
      _ = _ := by rewrite [firstBezout point]; ring1
  have differentiated (point : Canonical) :
      (GCD.derivative polynomial).eval point = linear.eval point * quotient.eval point := by
    have actual := eval_derivative_factorization node.power.identity point
    rewrite [node.power.factor_eq, node.order_eq] at actual
    change _ = (Dense.Derivative.derivative (Power.power linear (1 + 1) * cofactor)).eval point at actual
    have slope : (Dense.Derivative.derivative linear).eval point = 1 := factorSlope root point
    change _ = linear.eval point * (DensePolynomial.scale 2 cofactor + linear * derivative).eval point
    rewrite [actual, Dense.Derivative.eval_derivative_mul, Power.eval_derivative_power_succ, Power.eval_power,
      slope, DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_mul]
    change _ + linear.eval point ^ (1 + 1) * derivative.eval point = _
    ring1
  let common := Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)
  let tail := multiplyLeft * common.pFactor + multiplyRight * common.qFactor
  have product : ProductIdentity linear common.gcd tail := by
    apply factorizationOfCandidateEvals linear common.gcd tail
    intro point _
    calc
      _ = linear.eval point * (1 : Canonical) := (Basic.mul_one _).symm
      _ = linear.eval point * (multiplyLeft.eval point * (linear.eval point * cofactor.eval point) +
          multiplyRight.eval point * quotient.eval point) := congrArg (fun value => linear.eval point * value)
        (unit point)
      _ = multiplyLeft.eval point * polynomial.eval point +
          multiplyRight.eval point * (GCD.derivative polynomial).eval point := by
        rewrite [node.eval point, differentiated point]
        change _ = multiplyLeft.eval point * ((point - root) ^ 2 * cofactor.eval point) + _
        rewrite [← linearFactor_eval]
        ring1
      _ = common.gcd.eval point *
          (multiplyLeft.eval point * common.pFactor.eval point +
            multiplyRight.eval point * common.qFactor.eval point) := by
        rewrite [common.pIdentity point, common.qIdentity point]
        ring1
      _ = common.gcd.eval point * tail.eval point := by
        have readback : tail.eval point =
            multiplyLeft.eval point * common.pFactor.eval point +
              multiplyRight.eval point * common.qFactor.eval point :=
          (DensePolynomial.eval_add (multiplyLeft * common.pFactor) (multiplyRight * common.qFactor) point).trans
            (congrArg₂ (· + ·) (DensePolynomial.eval_mul multiplyLeft common.pFactor point)
              (DensePolynomial.eval_mul multiplyRight common.qFactor point))
        exact congrArg (fun value => common.gcd.eval point * value) readback.symm
  have linearNonzero : linear.isZero = false := linearFactor_isZero_false root
  have commonNonzero := right_nonzero linearNonzero (factorization_swap product)
  have tailNonzero := right_nonzero linearNonzero product
  have normalized : linear.normalize = linear :=
    DensePolynomial.normalize_linear_of_leading_ne_zero (by decide +kernel : (1 : Canonical) ≠ 0)
  have degrees := factor_natDegree_add linearNonzero normalized commonNonzero tailNonzero product
  rewrite [linearFactor_natDegree] at degrees
  have upper : common.gcd.natDegree ≤ 1 := (Nat.le_add_right _ _).trans_eq degrees
  have vanishes : common.gcd.eval root = 0 := by
    have value : polynomial.eval root = 0 := by rewrite [node.eval, Basic.sub_self]; ring1
    have tangent : (GCD.derivative polynomial).eval root = 0 := by
      rewrite [differentiated, linearFactor_eval, Basic.sub_self, Basic.zero_mul]
      rfl
    have identity := common.identity root
    rewrite [value, tangent, Basic.mul_zero, Basic.mul_zero, Basic.add_zero] at identity
    exact identity
  have positive : 0 < common.gcd.natDegree := by
    apply Nat.pos_of_ne_zero
    intro degreeZero
    have constant := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero commonNonzero degreeZero
    have coefficient := DensePolynomial.leadingCoeff_ne_zero commonNonzero
    have reading := DensePolynomial.eval_normalize common.gcd root
    rewrite [constant, DensePolynomial.eval_constant, vanishes] at reading
    exact coefficient reading
  exact Nat.le_antisymm upper positive

set_option genInjectivity false in
/-- An exact global simple node selected by the original coefficient derivative gcd.

The retained gcd has degree one. Its exact Gaussian-rational root and the
original degree-two factorization give a squarefree cofactor that is nonzero
at that point.
-/
structure GlobalNode (polynomial : CoefficientPolynomial) (genus : Nat) where
  /-- The original Euclidean result on the specialization and its actual derivative. -/
  common : {value : Dense.GCD.BezoutResult polynomial (GCD.derivative polynomial) //
    value = Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)}
  /-- The derivative gcd has one linear factor with multiplicity one. -/
  degree : common.val.gcd.natDegree = 1
  /-- The exact rational point recovered from the original gcd's normalized coefficients. -/
  linear : {value : Linear.RootData common.val.gcd // value = Linear.rootData degree}
  /-- The same original polynomial has a double factor at that point and a squarefree nonvanishing cofactor. -/
  node : Node polynomial genus linear.val.point

constructive_injectivity GlobalNode

/-- Construct the global node from the original linear derivative gcd of an exact coefficient table.

The retained linear root and squarefree cofactor come from the same
Euclidean result. This construction depends only on the fibre polynomial.
-/
def GlobalNode.ofLinearGCD {polynomial : CoefficientPolynomial} {genus : Nat}
    (nonzero : polynomial.isZero = false) (shape : HyperellipticDegreeShape polynomial genus)
    (common : {value : Dense.GCD.BezoutResult polynomial (GCD.derivative polynomial) //
      value = Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)})
    (degree : common.val.gcd.natDegree = 1) : GlobalNode polynomial genus :=
  let linear := Linear.rootData degree
  ⟨common, degree, ⟨linear, rfl⟩, nodeOfLinearGCD nonzero shape common.val linear⟩

/-- The selected rational point is the original double root. -/
theorem GlobalNode.critical {polynomial : CoefficientPolynomial} {genus : Nat}
    (global : GlobalNode polynomial genus) :
    polynomial.eval global.linear.val.point = 0 ∧
      (GCD.derivative polynomial).eval global.linear.val.point = 0 := by
  constructor
  · exact (global.common.val.pIdentity _).trans
      ((congrArg (fun value => value * global.common.val.pFactor.eval global.linear.val.point)
        global.linear.val.root).trans (Basic.zero_mul _))
  · exact (global.common.val.qIdentity _).trans
      ((congrArg (fun value => value * global.common.val.qFactor.eval global.linear.val.point)
        global.linear.val.root).trans (Basic.zero_mul _))

/-- Every rational simultaneous zero of the original fibre and spatial derivative is the selected point. -/
theorem GlobalNode.unique {polynomial : CoefficientPolynomial} {genus : Nat}
    (global : GlobalNode polynomial genus) (point : Canonical)
    (value : polynomial.eval point = 0) (derivative : (GCD.derivative polynomial).eval point = 0) :
    point = global.linear.val.point := by
  apply global.linear.val.point_eq_of_root
  have identity := global.common.val.identity point
  rewrite [value, derivative, Basic.mul_zero, Basic.mul_zero, Basic.add_zero] at identity
  exact identity

/-- Compute a cofactor-clear square about the selected exact node from its actual remaining coefficient table. -/
def GlobalNode.cofactorClearance {polynomial : CoefficientPolynomial} {genus : Nat}
    (global : GlobalNode polynomial genus) :
    RegionClearance global.node.power.quotient (Point.box global.node.power.quotient
      global.linear.val.point global.node.power.quotient_nonzero) :=
  Point.clearance global.node.power.quotient global.linear.val.point global.node.power.quotient_nonzero

set_option genInjectivity false in
/-- Exact coefficient outcomes for the whole original fibre and its parameter direction. -/
inductive GlobalOutcome (family : GaussianBivariate) (parameter : Canonical) (genus : Nat)
    (polynomial : CoefficientPolynomial) where
  /-- The original specialization is the zero polynomial. -/
  | zero (proof : polynomial.isZero = true)
  /-- The original specialization meets neither requested degree shape. -/
  | wrongDegree (odd : polynomial.natDegree ≠ 2 * genus + 1)
      (even : polynomial.natDegree ≠ 2 * genus + 2)
  /-- The original specialization is squarefree by its actual constant gcd. -/
  | squarefree (shape : HyperellipticDegreeShape polynomial genus)
      (certificate : Squarefree.Basic.SquarefreeCertificate polynomial)
  /-- The original derivative gcd has degree at least two. -/
  | nonlinearCommon (shape : HyperellipticDegreeShape polynomial genus)
      (common : {value : Dense.GCD.BezoutResult polynomial (GCD.derivative polynomial) //
        value = Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)})
      (higher : 2 ≤ common.val.gcd.natDegree)
  /-- The unique ordinary node has zero original parameter derivative. -/
  | nontransverse (global : GlobalNode polynomial genus)
      (proof : smoothingDerivative family parameter global.linear.val.point = 0)
  /-- The unique ordinary node has a nonzero original parameter derivative. -/
  | transverse (global : GlobalNode polynomial genus)
      (derivative : {value : Canonical //
        value = smoothingDerivative family parameter global.linear.val.point ∧ value ≠ 0})

constructive_injectivity GlobalOutcome

/-- Inspect the original derivative gcd after retaining the requested coefficient degree shape. -/
private def inspectGlobalShape (family : GaussianBivariate) (parameter : Canonical) (genus : Nat)
    (polynomial : CoefficientPolynomial) (nonzero : polynomial.isZero = false)
    (shape : HyperellipticDegreeShape polynomial genus) : GlobalOutcome family parameter genus polynomial :=
  let common := Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)
  if constant : common.gcd.natDegree = 0 then
    .squarefree shape (Coprime.Decision.certificateOfConstantGCD polynomial (GCD.derivative polynomial)
      common rfl (common.nonzero (.inl nonzero)) constant)
  else if degree : common.gcd.natDegree = 1 then
    let global := GlobalNode.ofLinearGCD nonzero shape ⟨common, rfl⟩ degree
    let value := smoothingDerivative family parameter global.linear.val.point
    if derivativeZero : value = 0 then .nontransverse global derivativeZero
    else .transverse global ⟨value, rfl, derivativeZero⟩
  else .nonlinearCommon shape ⟨common, rfl⟩ (by
    change 2 ≤ common.gcd.natDegree
    omega0)

/-- Retain the original specialization and the global derivative-gcd outcome. -/
@[expose] def GlobalInspection (family : GaussianBivariate) (parameter : Canonical) (genus : Nat) :=
  (polynomial : {value : CoefficientPolynomial // value = Bivariate.Specialization.atInner parameter family}) ×
    GlobalOutcome family parameter genus polynomial.val

/-- Compute a global ordinary node and test the original parameter direction at an exact parameter. -/
def inspectGlobal (family : GaussianBivariate) (parameter : Canonical) (genus : Nat) :
    GlobalInspection family parameter genus := by
  let polynomial := Bivariate.Specialization.atInner parameter family
  refine ⟨⟨polynomial, rfl⟩, ?_⟩
  match zero : polynomial.isZero with
  | true => exact .zero zero
  | false =>
    if odd : polynomial.natDegree = 2 * genus + 1 then
      exact inspectGlobalShape family parameter genus polynomial zero (.odd odd)
    else if even : polynomial.natDegree = 2 * genus + 2 then
      exact inspectGlobalShape family parameter genus polynomial zero (.even even)
    else
      exact .wrongDegree odd even

end Purelib.Curves.Hyperelliptic.Preparation.Nodal

end
