module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Approximation.Gaussian.Exponential.Fiber
import Purelib.Approximation.Gaussian.Exponential.Laws
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Scale

/-! Signed principal logarithm products with their exact rational ray cocycle. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Name.Coherent.Law.Basic (BitLaw)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian
open Basic (Canonical)
open RationalEmbedding (realPoint)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog
open Purelib.Data.Rat.Fraction (Rational)
open RayCocycle (rayCocycle)

/-- One positive full turn on the principal logarithm's polygon phase channel. -/
@[expose] def fullTurn : CoherentNamed := AxisAngle.half.phase.add AxisAngle.half.phase

/-- Apply the ray cocycle's signed full turn to the product chart. A zero shift preserves its actual name. -/
@[expose] def sheetOutput (sheet : Int) (product : CoherentNamed) : CoherentNamed :=
  let turn := fullTurn
  if sheet = 1 then product.add turn else if sheet = -1 then product.add turn.neg else product

/-- The sum of the two principal charts agrees on finite prefixes with the product chart on the indicated sheet. -/
abbrev ProductLaw (u v : Canonical) (hu : u ≠ 0) (hv : v ≠ 0) :=
  BitLaw ((chart u hu).output.add (chart v hv).output)
    (sheetOutput (rayCocycle u v) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output)

attribute [local irreducible] Range.Name.named

private def sheet_exp (sheet : Int) (value : CoherentNamed) {z : Canonical}
    (inverse : NamedEquivalent (Range.Name.named value.name) (Named.exact z)) :
    NamedEquivalent (Range.Name.named (sheetOutput sheet value).name) (Named.exact z) := by
  let phase := AxisAngle.half.phase
  let turn := phase.add phase
  have half : NamedEquivalent (Range.Name.named phase.name) (Named.exact (-1)) :=
    AxisAngle.half.exponential
  have one : NamedEquivalent (Range.Name.named turn.name) (Named.exact 1) := by
    have h := Exponential.Laws.exp_add_exact phase phase half half
    rwa [show (-1 : Canonical) * (-1) = 1 by decide] at h
  have lift (offset : CoherentNamed)
      (unit : NamedEquivalent (Range.Name.named offset.name) (Named.exact 1)) :
      NamedEquivalent (Range.Name.named (value.add offset).name) (Named.exact z) := by
    have h := Exponential.Laws.exp_add_exact value offset inverse unit
    rwa [Basic.mul_one] at h
  by_cases pos : sheet = 1
  · unfold sheetOutput
    rw [ite_eq_left pos]
    exact lift turn one
  · by_cases neg : sheet = -1
    · unfold sheetOutput
      rw [ite_eq_right pos, ite_eq_left neg]
      exact lift turn.neg (Exponential.Laws.exp_neg_unit turn one)
    · unfold sheetOutput
      rw [ite_eq_right pos, ite_eq_right neg]
      exact inverse

/-- The two factor logarithms and the sheet-corrected product always exponentiate to the same exact Gaussian point. -/
def product_exponentials (u v : Canonical) (hu : u ≠ 0) (hv : v ≠ 0) :
    NamedEquivalent (Range.Name.named ((chart u hu).output.add (chart v hv).output).name)
      (Range.Name.named
        (sheetOutput (rayCocycle u v) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output).name) :=
  (Exponential.Laws.exp_add_exact (chart u hu).output (chart v hv).output
    (exponential_inverse u hu) (exponential_inverse v hv)).trans
      (sheet_exp (rayCocycle u v) _ (exponential_inverse (u * v) (Canonical.mul_ne_zero hu hv))).symm

/-- The retained CCL reading of the discrepancy between the sum and the rationally sheet-corrected product. -/
abbrev ProductReading (u v : Canonical) (hu : u ≠ 0) (hv : v ≠ 0)
    (threshold : Rational := 1) (positive : 0 < threshold := by decide) :=
  Exponential.Fiber.Reading (Name.Coherent.Difference.difference ((chart u hu).output.add (chart v hv).output)
    (sheetOutput (rayCocycle u v) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output)) threshold positive

/-- One rational small-ball inequality on the retained discrepancy produces the signed product law. -/
def ProductLaw.ofSmall {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0}
    {threshold : Rational} {positive : 0 < threshold} (reading : ProductReading u v hu hv threshold positive)
    (bounded : threshold ≤ 1)
    (small : Enclosure.Residual.SmallBall reading.ball threshold) : ProductLaw u v hu hv := by
  let left := (chart u hu).output.add (chart v hv).output
  let right := sheetOutput (rayCocycle u v) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output
  have unit := Exponential.Laws.exp_difference_unit left right (product_exponentials u v hu hv).symm
  have zero := Exponential.Fiber.zero_of_small reading bounded unit small
  exact BitLaw.ofEquivalent (Name.Coherent.Difference.equivalent_of_difference_zero left right zero).symm

/-- The rational enclosure test is both necessary and sufficient for the signed principal product law. -/
theorem productLaw_iff_small {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0}
    {threshold : Rational} {positive : 0 < threshold} (reading : ProductReading u v hu hv threshold positive)
    (bounded : threshold ≤ 1) :
    Nonempty (ProductLaw u v hu hv) ↔ Enclosure.Residual.SmallBall reading.ball threshold := by
  constructor
  · rintro ⟨law⟩
    exact Exponential.Fiber.small_of_zero reading
      (Name.Coherent.Difference.difference_zero_of_equivalent _ _ law.equivalent.symm)
  · exact fun small => ⟨ProductLaw.ofSmall reading bounded small⟩

/-- Equal exact inputs produce the same principal output independently of the nonzero evidence. -/
theorem output_congr {x y : Canonical} (eq : x = y) (hx : x ≠ 0) (hy : y ≠ 0) :
    (chart x hx).output = (chart y hy).output := by
  cases eq
  rfl

/-- Transport a signed product along equality of its first exact input. -/
def ProductLaw.castLeft {u u' v : Canonical} {hu : u ≠ 0} {hu' : u' ≠ 0} {hv : v ≠ 0}
    (eq : u = u') (law : ProductLaw u v hu hv) : ProductLaw u' v hu' hv := by
  cases eq
  exact law

/-- The signed product law is symmetric, including both orientations of a cut crossing. -/
def ProductLaw.comm {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv) :
    ProductLaw v u hv hu := by
  have same := law.equivalent
  rw [RayCocycle.rayCocycle_comm u v, output_congr (Basic.mul_comm u v) _
    (Canonical.mul_ne_zero hv hu)] at same
  exact BitLaw.ofEquivalent ((Arithmetic.Add.coherentAdd_comm (chart v hv).output (chart u hu).output).trans same)

private def sheet_translate (sheet : Int) (source target offset : CoherentNamed)
    (translate : NamedEquivalent source.name (offset.add target).name) :
    NamedEquivalent (sheetOutput sheet source).name (offset.add (sheetOutput sheet target)).name := by
  have add (delta : CoherentNamed) : NamedEquivalent (source.add delta).name (offset.add (target.add delta)).name :=
    (coherentAdd_respects source (offset.add target) delta delta translate (NamedEquivalent.refl _)).trans
      (Arithmetic.Add.coherentAdd_assoc offset target delta)
  by_cases positive : sheet = 1
  · simp only [sheetOutput, ite_eq_left positive]
    exact add _
  · by_cases negative : sheet = -1
    · simp only [sheetOutput, ite_eq_right positive, ite_eq_left negative]
      exact add _
    · simp only [sheetOutput, ite_eq_right positive, ite_eq_right negative]
      exact translate

/-- A signed product law for one pair of ray representatives holds for every positive rescaling of its first factor.

The rational ray cocycle is invariant under scaling. The original factor and product chart both acquire
the same native radial logarithm, independently of the sign of the sheet shift. -/
def ProductLaw.scale_left {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv)
    (k : Rational) (pos : 0 < k) :
    ProductLaw (realPoint k * u) v (Canonical.mul_ne_zero (fun h => pos.ne' (congrArg Basic.re h)) hu) hv := by
  let left := (chart u hu).output
  let right := (chart v hv).output
  let product := (chart (u * v) (Canonical.mul_ne_zero hu hv)).output
  let offset := realLog k pos
  have hk : realPoint k ≠ 0 := fun h => pos.ne' (congrArg Basic.re h)
  let scaled := (chart (realPoint k * u) (Canonical.mul_ne_zero hk hu)).output
  let whole := (chart ((realPoint k * u) * v) (Canonical.mul_ne_zero (Canonical.mul_ne_zero hk hu) hv)).output
  have sheet := RayCocycle.rayCocycle_posScale pos (by decide : (0 : Rational) < 1) u v
  have unchanged : Scale.scale 1 v = v := by apply Basic.ext <;> exact _root_.one_mul _
  rw [← Scale.scalar_mul_eq_scale k u, unchanged] at sheet
  change rayCocycle (realPoint k * u) v = rayCocycle u v at sheet
  have first := (scale_output u hu k pos).equivalent.trans (Arithmetic.Add.coherentAdd_comm left offset)
  have both := (scale_output (u * v) (Canonical.mul_ne_zero hu hv) k pos).equivalent.trans
    (Arithmetic.Add.coherentAdd_comm product offset)
  rw [output_congr (Basic.mul_assoc (realPoint k) u v).symm _
    (Canonical.mul_ne_zero (Canonical.mul_ne_zero hk hu) hv)] at both
  have start := coherentAdd_respects scaled (offset.add left) right right first (NamedEquivalent.refl _)
  have keep := coherentAdd_respects offset offset (left.add right) (sheetOutput (rayCocycle u v) product)
    (NamedEquivalent.refl _) law.equivalent
  apply BitLaw.ofEquivalent
  rw [sheet]
  exact start.trans ((Arithmetic.Add.coherentAdd_assoc offset left right).trans
    (keep.trans (sheet_translate (rayCocycle u v) whole product offset both).symm))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
