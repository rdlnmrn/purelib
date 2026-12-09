module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Comparison
import Purelib.Polynomial.Multivariate.Gaussian.Normalization
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-! # Named coordinate reconstruction of the retained collar sweep

The actual rotated plus/minus names determine a named base, normalized
ordinate and affine cofactor. Their conic relation follows from the same
retained smoothing-product comparison. These names are not exact Gaussian
points, and the new affine cofactor still needs a signed root continuation.
-/

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian (Normalized)

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic

/-- Half-sum and half-difference programs satisfy the same named conic relation as their original product. -/
private def quadratic (plus minus : CoherentNamed) (smoothing : Canonical)
    (product : NamedEquivalent (plus.mul minus).name (Named.exact smoothing)) :
    NamedEquivalent
      (((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus.neg)).mul
        ((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus.neg))).name
      ((((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus)).mul
        ((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus))).add
        (Coherence.exact smoothing).neg).name := by
  let bindings : Fin 2 → CoherentNamed := Data.Fin.cases plus (fun _ => minus)
  let a := Normalized.atom bindings 0
  let b := Normalized.atom bindings 1
  let half := Normalized.constant bindings (1 / 2)
  let abscissa := half.mul (a.add b)
  let ordinate := half.mul (a.sub b)
  let left := ordinate.mul ordinate
  let right := (abscissa.mul abscissa).sub (a.mul b)
  have forms : left.form.terms = right.form.terms := by
    let x : Sparse Canonical 2 := Sparse.atom 0
    let y : Sparse Canonical 2 := Sparse.atom 1
    let half : Sparse Canonical 2 := Sparse.constant (1 / 2)
    let first := half.mul (x.add y)
    let last := half.mul (x.sub y)
    change (last.mul last).terms = ((first.mul first).sub (x.mul y)).terms
    decide +kernel
  have identity := left.compare right forms
  have replace := Sum.Congruence.coherentAdd_respects
    (((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus)).mul
      ((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus)))
    (((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus)).mul
      ((Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus)))
    (plus.mul minus).neg (Coherence.exact smoothing).neg (NamedEquivalent.refl _)
    (Coherent.Additive.coherentNeg_respects _ _ product)
  exact identity.trans replace

set_option genInjectivity false in
/-- Actual named reconstruction retains four arithmetic caches and their original conic-product comparison. -/
structure NamedReconstruction (site : Fin 2) (parameter : Canonical) (plus minus : CoherentNamed) where
  /-- The cached half-sum abscissa channel. -/
  abscissa : { value : CoherentNamed // value = (Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus) }
  /-- The cached named base channel centered at the collision midpoint. -/
  base : { value : CoherentNamed // value = (Coherence.exact (center site parameter)).add abscissa.val }
  /-- The cached half-difference normalized ordinate channel. -/
  ordinate : { value : CoherentNamed // value = (Coherence.exact (1 / 2 : Canonical)).mul (plus.add minus.neg) }
  /-- The cached affine cofactor channel shifted by the remaining branch point. -/
  cofactor : { value : CoherentNamed // value = base.val.add (Coherence.exact (-(remainingValue site))) }
  /-- Operational conic identity relating the squared ordinate to the abscissa and smoothing parameter. -/
  equation : NamedEquivalent (ordinate.val.mul ordinate.val).name
    ((abscissa.val.mul abscissa.val).add (Coherence.exact (smoothing site parameter)).neg).name

/-- Reconstruct the named base, normalized ordinate and cofactor from the conic channels and product comparison. -/
def NamedReconstruction.build (site : Fin 2) (parameter : Canonical) (plus minus : CoherentNamed)
    (smoothingProduct : NamedEquivalent (plus.mul minus).name (Named.exact (smoothing site parameter))) :
    NamedReconstruction site parameter plus minus := by
  let abscissa := (Coherence.exact (1 / 2 : Canonical)).mul
    (plus.add minus)
  let base := (Coherence.exact (center site parameter)).add abscissa
  let ordinate := (Coherence.exact (1 / 2 : Canonical)).mul
    (plus.add minus.neg)
  let cofactor := base.add (Coherence.exact (-(remainingValue site)))
  let compared := quadratic plus minus (smoothing site parameter) smoothingProduct
  exact ⟨⟨abscissa, rfl⟩, ⟨base, rfl⟩, ⟨ordinate, rfl⟩, ⟨cofactor, rfl⟩, compared⟩

namespace NamedReconstruction

open Name.Coherent.Exact.Arithmetic (exact_add exact_mul)
open Polynomial.Quadratic

variable {site : Fin 2} {parameter : Canonical} {plus minus : CoherentNamed}
  (actual : NamedReconstruction site parameter plus minus) {point : Point site parameter}

/-- Add two retained coherent names and compare their sum to the exact sum. -/
private def addExact {left right : CoherentNamed} {a b : Canonical}
    (first : NamedEquivalent left.name (Named.exact a))
    (last : NamedEquivalent right.name (Named.exact b)) :
    NamedEquivalent (left.add right).name (Named.exact (a + b)) :=
  (Sum.Congruence.coherentAdd_respects left (Coherence.exact a) right (Coherence.exact b) first last).trans
    (exact_add a b)

/-- Read the actual retained half scaling through an exact comparison of its input. -/
private def halfExact {value : CoherentNamed} {exactValue : Canonical}
    (onValue : NamedEquivalent value.name (Named.exact exactValue)) :
    NamedEquivalent ((Coherence.exact (1 / 2 : Canonical)).mul value).name (Named.exact (exactValue / 2)) := by
  have scalar : (1 / 2 : Canonical) * exactValue = exactValue / 2 := by
    rewrite [Algebra.Field.ExplicitField.div_eq_mul_inv (1 : Canonical) 2,
      Algebra.Field.ExplicitField.div_eq_mul_inv exactValue 2]
    ring1
  exact (Product.Congruence.coherentMul_respects (Coherence.exact (1 / 2 : Canonical))
    (Coherence.exact (1 / 2 : Canonical)) value (Coherence.exact exactValue) (NamedEquivalent.refl _) onValue).trans
    (NamedEquivalent.transport rfl (congrArg Named.exact scalar) (exact_mul _ _))

/-- The cached named base compares with the exact point recovered from the same two conic coordinates. -/
def base_agrees
    (first : NamedEquivalent plus.name (Named.exact point.plus))
    (last : NamedEquivalent minus.name (Named.exact point.minus)) :
    NamedEquivalent actual.base.val.name (Named.exact point.base) := by
  have reversal : (point.plus + point.minus) / 2 = point.abscissa :=
    congrArg (fun value : Canonical => value / 2) (Basic.add_comm point.plus point.minus)
  have abscissa : NamedEquivalent actual.abscissa.val.name (Named.exact point.abscissa) :=
    NamedEquivalent.transport (congrArg CoherentNamed.name actual.abscissa.property.symm)
      (congrArg Named.exact reversal) (halfExact (addExact first last))
  exact NamedEquivalent.transport (congrArg CoherentNamed.name actual.base.property.symm) rfl
    (addExact (NamedEquivalent.refl (Named.exact (center site parameter))) abscissa)

/-- The retained named ordinate compares with the original signed exact half-difference. -/
def ordinate_agrees
    (first : NamedEquivalent plus.name (Named.exact point.plus))
    (last : NamedEquivalent minus.name (Named.exact point.minus)) :
    NamedEquivalent actual.ordinate.val.name (Named.exact point.ordinate) := by
  have negated := (Coherent.Additive.coherentNeg_respects minus (Coherence.exact point.minus) last).trans
    (Arithmetic.Neg.exactNeg point.minus)
  have scalar : (point.plus + -point.minus) / 2 = point.ordinate := by
    unfold Point.ordinate Split.halfGap
    apply congrArg (fun value : Canonical => value / 2)
    ring1
  exact NamedEquivalent.transport (congrArg CoherentNamed.name actual.ordinate.property.symm)
    (congrArg Named.exact scalar) (halfExact (addExact first negated))

/-- The retained named affine factor compares with the exact cofactor at the independently compared base. -/
def cofactor_agrees {value : Canonical} (onBase : NamedEquivalent actual.base.val.name (Named.exact value)) :
    NamedEquivalent actual.cofactor.val.name (Named.exact ((unitPolynomial site).eval value)) := by
  have scalar : value + -(remainingValue site) = (unitPolynomial site).eval value := by
    rewrite [unitPolynomial, Polynomial.Dense.Gaussian.Linear.Translated.translatedCoordinate_eval]
    ring1
  exact NamedEquivalent.transport (congrArg CoherentNamed.name actual.cofactor.property.symm)
    (congrArg Named.exact scalar)
    (addExact onBase (NamedEquivalent.refl (Named.exact (-(remainingValue site)))))

end NamedReconstruction

end Purelib.Curves.Legendre.Degeneration.Conic

namespace Purelib.Curves.Legendre.Degeneration.CoordinateChannels.Sweep

variable {site : Fin 2} {parameter point : Canonical} {source : CoherentNamed}
    {unit : Owner ((unitPolynomial site).eval point)}
    {channels : CoordinateChannels site parameter point source unit}
    {bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational)}
    {profile : Profile channels bound} {time : Fraction.Rational}

/-- Reconstruct the same named coordinates in the fixed fibre of the retained sweep. -/
@[expose] def Reconstruction (rotated : Sweep channels bound profile time) : Type _ :=
  Conic.NamedReconstruction site parameter rotated.plus.val rotated.minus.val

/-- Reconstruct the actual named base and ordinate with the original sweep's smoothing product. -/
def reconstruct (rotated : Sweep channels bound profile time) : Reconstruction rotated :=
  Conic.NamedReconstruction.build site parameter rotated.plus.val rotated.minus.val rotated.product

/-- The actual time-zero forward rotated channel agrees with the original plus channel. -/
def plus_zero (rotated : Sweep channels bound profile 0) :
    NamedEquivalent rotated.plus.val.name channels.plus.name := by
  have unchanged := Product.Congruence.coherentMul_respects
    channels.plus channels.plus rotated.phases.val.2.val.forward (Coherence.exact 1) (NamedEquivalent.refl _)
    (Collar.PhaseNames.forward_zero (height := profile.1.val) (clipped := profile.2) rotated.phases.val)
  exact NamedEquivalent.transport
    (congrArg CoherentNamed.name rotated.plus.property.symm) rfl
      (unchanged.trans (Arithmetic.Mul.coherentMul_one_right channels.plus))

/-- The actual time-zero backward rotated channel agrees with the original minus channel. -/
def minus_zero (rotated : Sweep channels bound profile 0) :
    NamedEquivalent rotated.minus.val.name channels.minus.name := by
  have unchanged := Product.Congruence.coherentMul_respects
    channels.minus channels.minus rotated.phases.val.2.val.backward (Coherence.exact 1) (NamedEquivalent.refl _)
    (Collar.PhaseNames.backward_zero (height := profile.1.val) (clipped := profile.2) rotated.phases.val)
  exact NamedEquivalent.transport
    (congrArg CoherentNamed.name rotated.minus.property.symm) rfl
      (unchanged.trans (Arithmetic.Mul.coherentMul_one_right channels.minus))

namespace Reconstruction

variable {rotated : Sweep channels bound profile 0} (actual : Reconstruction rotated)

/-- The SAME reconstructed named base at zero time agrees operationally with the original exact base. -/
def base_zero : NamedEquivalent actual.base.val.name (Named.exact point) := by
  have sum := Sum.Congruence.coherentAdd_respects
    rotated.plus.val channels.plus rotated.minus.val channels.minus
    (plus_zero rotated) (minus_zero rotated)
  have scaled := Product.Congruence.coherentMul_respects
    (Coherence.exact (1 / 2 : Canonical)) (Coherence.exact (1 / 2 : Canonical))
    (rotated.plus.val.add rotated.minus.val) (channels.plus.add channels.minus)
    (NamedEquivalent.refl _) sum
  have centered : NamedEquivalent actual.abscissa.val.name
      ((Coherence.exact (1 / 2 : Canonical)).mul (channels.plus.add channels.minus)).name :=
    NamedEquivalent.transport (congrArg CoherentNamed.name actual.abscissa.property.symm) rfl scaled
  have shifted := Sum.Congruence.coherentAdd_respects
    (Coherence.exact (center site parameter)) (Coherence.exact (center site parameter))
    actual.abscissa.val ((Coherence.exact (1 / 2 : Canonical)).mul (channels.plus.add channels.minus))
    (NamedEquivalent.refl _) centered
  have original := NamedEquivalent.transport rfl
    (congrArg CoherentNamed.name (CoordinateChannels.readPoint_eq channels).symm) shifted
  exact (NamedEquivalent.transport
    (congrArg CoherentNamed.name actual.base.property.symm) rfl original).trans
      (CoordinateChannels.readPoint_agrees channels)

/-- The SAME zero-time normalized ordinate recovers the original signed channel with its retained cofactor root. -/
def source_zero :
    NamedEquivalent (channels.unitRoot.value.mul actual.ordinate.val).name source.name := by
  have negative := Coherent.Additive.coherentNeg_respects _ _ (minus_zero rotated)
  have difference := Sum.Congruence.coherentAdd_respects
    rotated.plus.val channels.plus rotated.minus.val.neg channels.minus.neg (plus_zero rotated) negative
  have scaled := Product.Congruence.coherentMul_respects
    (Coherence.exact (1 / 2 : Canonical)) (Coherence.exact (1 / 2 : Canonical))
    (rotated.plus.val.add rotated.minus.val.neg) (channels.plus.add channels.minus.neg)
    (NamedEquivalent.refl _) difference
  have centered : NamedEquivalent actual.ordinate.val.name
      ((Coherence.exact (1 / 2 : Canonical)).mul (channels.plus.add channels.minus.neg)).name :=
    NamedEquivalent.transport (congrArg CoherentNamed.name actual.ordinate.property.symm) rfl scaled
  have restored := Product.Congruence.coherentMul_respects
    channels.unitRoot.value channels.unitRoot.value actual.ordinate.val
    ((Coherence.exact (1 / 2 : Canonical)).mul (channels.plus.add channels.minus.neg))
    (NamedEquivalent.refl _) centered
  exact (NamedEquivalent.transport rfl
    (congrArg CoherentNamed.name (CoordinateChannels.readOrdinate_eq channels).symm) restored).trans
      (CoordinateChannels.readOrdinate_agrees channels)

/-- The SAME new named cofactor at zero time agrees with the original affine cofactor evaluation. -/
def cofactor_zero : NamedEquivalent actual.cofactor.val.name
    (Named.exact ((unitPolynomial site).eval point)) :=
  Conic.NamedReconstruction.cofactor_agrees actual (base_zero actual)

end Reconstruction

end Purelib.Curves.Legendre.Degeneration.CoordinateChannels.Sweep

end
