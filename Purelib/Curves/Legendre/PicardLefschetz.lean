module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Conventions
public import Purelib.Curves.Hyperelliptic.Family.Nodal
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.Boundary
import Purelib.Curves.Legendre.Monodromy.Matrices
public import Purelib.Topology.Surface.CellularHomology.Transvection
import Purelib.Data.Fin.Two
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
public import Purelib.Topology.Surface.CellularHomology.GenusOne.Action
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic
import Purelib.Tactic.Ring

/-! # Hypothesis-free Legendre Picard–Lefschetz theorem

Constructs the local degeneration geometry and homological monodromy for both
labelled Legendre collisions (`site = 0` at `λ = 0` and `site = 1` at `λ = 1`)
from the intrinsic site index alone, with no caller-supplied root frames,
clearances, braid words, or monodromy formulas.

Also provides positive and negative transverse (winding-one) local twists with
proved opposite signs on the certified genus-one cellular homology space.
-/

public section

namespace Purelib.Curves.Legendre.PicardLefschetz

open Purelib.Curves.Hyperelliptic.Conventions
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Legendre.Degeneration
open Purelib.Curves.Legendre.Degeneration.Conic
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian
open Purelib.Data.Fin.Two
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.CellularHomology.GenusOne

/-- Canonical real base parameter in `(0, 1)` at distance `1 / 8` from the selected critical value. -/
@[expose] def baseParameter (site : Fin 2) : Canonical :=
  if site = 0 then ⟨1 / 8, 0⟩ else ⟨7 / 8, 0⟩

/-- The computed local squared radius `1 / 64` for both Legendre degeneration patches. -/
@[expose] def localRadiusSq : Rational := 1 / 64

/-- The computed local radius squared is strictly positive. -/
theorem localRadiusSq_pos : (0 : Rational) < localRadiusSq := by
  decide +kernel

/-- The canonical base parameter is real. -/
theorem baseParameter_real (site : Fin 2) : (baseParameter site).im = 0 := by
  rcases finTwo_cases site with z | o <;> subst site <;> decide +kernel

/-- The canonical base parameter has strictly positive real part. -/
theorem baseParameter_positive (site : Fin 2) : 0 < (baseParameter site).re := by
  rcases finTwo_cases site with z | o <;> subst site <;> decide +kernel

/-- The canonical base parameter has real part strictly below one. -/
theorem baseParameter_lt_one (site : Fin 2) : (baseParameter site).re < 1 := by
  rcases finTwo_cases site with z | o <;> subst site <;> decide +kernel

/-- The canonical base parameter avoids both singular Legendre parameters `0` and `1`. -/
theorem baseParameter_regular (site : Fin 2) :
    baseParameter site ≠ 0 ∧ baseParameter site ≠ 1 := by
  rcases finTwo_cases site with z | o <;> subst site <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- The canonical base parameter differs from its selected critical value. -/
theorem baseParameter_ne_critical (site : Fin 2) :
    baseParameter site ≠ criticalValue site := by
  rcases finTwo_cases site with z | o <;> subst site <;> decide +kernel

/-- The canonical base parameter lies on the boundary of the admitted local squared-radius patch `1 / 64`. -/
theorem baseParameter_localBound (site : Fin 2) :
    normSq (baseParameter site - criticalValue site) = localRadiusSq := by
  rcases finTwo_cases site with z | o <;> subst site <;> decide +kernel

/-- The oriented parameter meridian around `criticalValue site` starting at `baseParameter site`. -/
@[expose] def meridian (site : Fin 2) (time : Rational) : Canonical :=
  parameterAt site (baseParameter site) time

/-- The meridian starts at `baseParameter site`. -/
theorem meridian_zero (site : Fin 2) : meridian site 0 = baseParameter site :=
  parameter_zero site (baseParameter site)

/-- The meridian closes back at `baseParameter site`. -/
theorem meridian_one (site : Fin 2) : meridian site 1 = baseParameter site :=
  parameter_one site (baseParameter site)

/-- Every rational meridian parameter avoids both Legendre singularities `0` and `1`. -/
theorem meridian_regular (site : Fin 2) (time : Rational) :
    meridian site time ≠ 0 ∧ meridian site time ≠ 1 :=
  parameter_regular (baseParameter_ne_critical site) (baseParameter_localBound site).le time

/-- Along the meridian, the local smoothing parameter winds twice (`phase(t)^2`). -/
theorem meridian_smoothing_winding (site : Fin 2) (time : Rational) :
    smoothing site (meridian site time) =
      (Twist.phase time).value ^ 2 * smoothing site (baseParameter site) :=
  smoothing_at site (baseParameter site) time

set_option genInjectivity false in
/-- Local degeneration patch data, regular oriented meridian, and smoothing winding for a Legendre site. -/
structure LegendreLocalPatch (site : Fin 2) where
  /-- The underlying intrinsic nodal family witness certifying order two and winding two. -/
  nodalFamily : LegendreNodalFamily site
  /-- Computed positive local squared radius. -/
  radiusSq : Rational
  /-- Positivity of the local squared radius. -/
  radiusSq_pos : 0 < radiusSq
  /-- Canonical real base parameter in `(0, 1)` inside the local patch. -/
  base : Canonical
  /-- Regularity of the oriented meridian at every rational parameter. -/
  meridian_reg : ∀ time : Rational,
    parameterAt site base time ≠ 0 ∧ parameterAt site base time ≠ 1
  /-- The oriented meridian starts at `base`. -/
  meridian_zero : parameterAt site base 0 = base
  /-- The oriented meridian closes back at `base`. -/
  meridian_one : parameterAt site base 1 = base
  /-- Computed smoothing winding multiplicity (two for both Legendre collisions). -/
  smoothingWinding : Nat
  /-- The smoothing winding is literally two, matching the quadratic half-gap law. -/
  smoothingWinding_eq : smoothingWinding = 2

constructive_injectivity LegendreLocalPatch

set_option genInjectivity false in
/-- Local fixed-LARGE conic transport, executable inverse, and annulus/end boundary laws over the meridian. -/
structure LegendreLocalTransport (site : Fin 2) (base : Canonical) where
  /-- Local fixed-LARGE conic transport over the oriented meridian. -/
  localTransport : (time : Rational) → Point site base → Point site (parameterAt site base time)
  /-- Executable inverse of the local conic transport. -/
  localInverse : (time : Rational) → Point site (parameterAt site base time) → Point site base
  /-- Left inverse law on the entire local conic. -/
  localInverse_left : ∀ (time : Rational) (point : Point site base),
    localInverse time (localTransport time point) = point
  /-- Right inverse law on the entire local conic. -/
  localInverse_right : ∀ (time : Rational) (point : Point site (parameterAt site base time)),
    localTransport time (localInverse time point) = point
  /-- On the colliding-pair annulus, `time = 1` produces the squared inverse coordinate twist. -/
  localTransport_one_annulus : ∀ (point : Point site base),
    Contains site base point.plus →
    (localTransport 1 point).castParameter (parameter_one site base) =
      annularTwistInverse (annularTwistInverse point)
  /-- On the inner conic end, `time = 1` returns identically. -/
  localTransport_one_inner : ∀ (point : Point site base),
    normSq point.plus ≤ innerRadiusSq site base →
    (localTransport 1 point).castParameter (parameter_one site base) = point
  /-- On the outer conic end, `time = 1` returns identically. -/
  localTransport_one_outer : ∀ (point : Point site base),
    outerRadiusSq ≤ normSq point.plus →
    (localTransport 1 point).castParameter (parameter_one site base) = point

constructive_injectivity LegendreLocalTransport

set_option genInjectivity false in
/-- Global genus-one vanishing cycle, lifted monodromy operators, squared transvection laws, and inverses. -/
structure LegendreHomologyAction (site : Fin 2) where
  /-- Geometric vanishing cycle in the certified genus-one cellular homology space. -/
  vanishingCycle : GenusOne.Basic.Homology
  /-- The vanishing cycle matches the canonical collision-basis cycle. -/
  vanishingCycle_eq : vanishingCycle = Homology.vanishingCycle site
  /-- Global lifted monodromy operator on certified genus-one homology. -/
  monodromy : GenusOne.Basic.Homology → GenusOne.Basic.Homology
  /-- Global inverse monodromy operator on certified genus-one homology. -/
  inverseMonodromy : GenusOne.Basic.Homology → GenusOne.Basic.Homology
  /-- Squared Picard–Lefschetz transvection formula `v ↦ v + 2 ⟨v, δ⟩ δ`. -/
  transvection_formula : ∀ cycle : GenusOne.Basic.Homology,
    monodromy cycle = transvection 2 vanishingCycle cycle
  /-- Inverse squared Picard–Lefschetz transvection formula `v ↦ v - 2 ⟨v, δ⟩ δ`. -/
  inverse_transvection_formula : ∀ cycle : GenusOne.Basic.Homology,
    inverseMonodromy cycle = transvection (-2) vanishingCycle cycle
  /-- Left inverse law `Φ⁻¹ ∘ Φ = id`. -/
  inverse_left : ∀ cycle : GenusOne.Basic.Homology, inverseMonodromy (monodromy cycle) = cycle
  /-- Right inverse law `Φ ∘ Φ⁻¹ = id`. -/
  inverse_right : ∀ cycle : GenusOne.Basic.Homology, monodromy (inverseMonodromy cycle) = cycle

constructive_injectivity LegendreHomologyAction

set_option genInjectivity false in
/-- Symplectic preservation, cycle-fixation, matrix agreement, and dual period transpose compatibility. -/
structure LegendreMonodromyCompatibility (site : Fin 2) (action : LegendreHomologyAction site) : Prop where
  /-- Intersection preservation `⟨Φ u, Φ v⟩ = ⟨u, v⟩`. -/
  preserves_intersection : ∀ left right : GenusOne.Basic.Homology,
    intersection (action.monodromy left) (action.monodromy right) = intersection left right
  /-- Intersection preservation for inverse monodromy `⟨Φ⁻¹ u, Φ⁻¹ v⟩ = ⟨u, v⟩`. -/
  inverse_preserves_intersection : ∀ left right : GenusOne.Basic.Homology,
    intersection (action.inverseMonodromy left) (action.inverseMonodromy right) = intersection left right
  /-- The vanishing cycle is fixed by monodromy. -/
  fixes_vanishingCycle : action.monodromy action.vanishingCycle = action.vanishingCycle
  /-- The vanishing cycle is fixed by inverse monodromy. -/
  inverse_fixes_vanishingCycle : action.inverseMonodromy action.vanishingCycle = action.vanishingCycle
  /-- Every cycle orthogonal to the vanishing cycle is fixed by monodromy. -/
  fixes_complementary : ∀ cycle : GenusOne.Basic.Homology,
    intersection cycle action.vanishingCycle = 0 → action.monodromy cycle = cycle
  /-- Exact agreement with the standard Legendre squared monodromy matrix. -/
  agrees_with_matrix : ∀ cycle : GenusOne.Basic.Homology,
    action.monodromy cycle =
      GenusOne.Action.actMatrix (if site = 0 then Monodromy.zeroMatrix else Monodromy.oneMatrix) cycle
  /-- Dual period-matrix transpose agreement with bilinear evaluation. -/
  dual_period_transpose : ∀ (cycle : GenusOne.Basic.Homology)
      (periods : Purelib.Data.Vector Canonical 2),
    evaluate (action.monodromy cycle) periods =
      evaluate cycle
        (periodAction (if site = 0 then Monodromy.zeroPeriodMatrix else Monodromy.onePeriodMatrix)
          periods)

set_option genInjectivity false in
/-- Complete Stage-2 geometric Picard–Lefschetz result for a labelled Legendre collision site.

Bundles the computed local radius, regular oriented meridian, smoothing winding
two, local conic annulus/end transport and executable inverse, geometric
vanishing cycle, global homological monodromy and inverse, squared transvection
formula matching the standard Legendre monodromy matrices, and dual period
matrix transpose agreement.
-/
structure LegendrePicardLefschetzResult (site : Fin 2) where
  /-- Local degeneration patch, regular meridian, and smoothing winding data. -/
  patch : LegendreLocalPatch site
  /-- Local conic transport, inverse, and boundary twist laws over the meridian. -/
  transport : LegendreLocalTransport site patch.base
  /-- Global vanishing cycle, monodromy operators, transvection formulas, and inverses. -/
  action : LegendreHomologyAction site
  /-- Symplectic preservation, matrix agreement, and dual period-matrix transpose laws. -/
  compatibility : LegendreMonodromyCompatibility site action

constructive_injectivity LegendrePicardLefschetzResult

/-- The squared transvection along `Homology.vanishingCycle site` matches the Legendre monodromy matrix. -/
theorem transvection_two_eq_legendreMatrix (site : Fin 2) (cycle : GenusOne.Basic.Homology) :
    transvection 2 (Homology.vanishingCycle site) cycle =
      GenusOne.Action.actMatrix
        (if site = 0 then Monodromy.zeroMatrix else Monodromy.oneMatrix) cycle := by
  have neq : (1 : Fin 2) ≠ 0 := by decide +kernel
  rcases finTwo_cases site with zero | one
  all_goals subst site
  · rw [ite_eq_left rfl, Monodromy.zeroMatrix, GenusOne.Action.act_matrix₂,
      Homology.vanishingCycle, ite_eq_left rfl, GenusOne.Basic.aCycle_coordinates]
    apply vector_ext; intro index
    rw [transvection_apply, GenusOne.Basic.intersection_genus_one,
      GenusOne.Basic.aCoefficient_eq_zero cycle, GenusOne.Basic.bCoefficient_eq_one cycle,
      GenusOne.Basic.aCoefficient_vectorOfFn, GenusOne.Basic.bCoefficient_vectorOfFn,
      vectorOfFn_apply, vectorOfFn_apply]
    rcases finTwo_cases index with iz | io <;> subst index
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right neq]; ring1
    · rw [ite_eq_right neq, ite_eq_right neq, ite_eq_left rfl]; ring1
  · rw [ite_eq_right neq, Monodromy.oneMatrix, GenusOne.Action.act_matrix₂,
      Homology.vanishingCycle, ite_eq_right neq, GenusOne.Basic.bCycle_coordinates]
    apply vector_ext; intro index
    rw [transvection_apply, GenusOne.Basic.intersection_genus_one,
      GenusOne.Basic.aCoefficient_eq_zero cycle, GenusOne.Basic.bCoefficient_eq_one cycle,
      GenusOne.Basic.aCoefficient_vectorOfFn, GenusOne.Basic.bCoefficient_vectorOfFn,
      vectorOfFn_apply, vectorOfFn_apply]
    rcases finTwo_cases index with iz | io <;> subst index
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right neq]; ring1
    · rw [ite_eq_right neq, ite_eq_right neq, ite_eq_left rfl]; ring1

/-- The Legendre zero and one period matrices are the exact transposes of `zeroMatrix` and `oneMatrix`. -/
private theorem legendre_periodMatrix_transpose (site : Fin 2) :
    (if site = 0 then Monodromy.zeroPeriodMatrix else Monodromy.onePeriodMatrix) =
      Purelib.LinearAlgebra.Matrix.Integral.Transpose.transpose
        (if site = 0 then Monodromy.zeroMatrix else Monodromy.oneMatrix) := by
  rcases finTwo_cases site with zero | one <;> subst site
  · exact legendre_periodMatrices_eq_transpose.1
  · exact legendre_periodMatrices_eq_transpose.2.1

/-- Hypothesis-free Stage-2 Legendre Picard–Lefschetz theorem at `site = 0` or `site = 1`.

Constructs every local geometric object, meridian regularity certificate,
smoothing winding two, fixed-LARGE conic transport and inverse, vanishing cycle,
squared transvection, and dual period-matrix transpose law from `site` alone.
-/
def legendrePicardLefschetzTheorem (site : Fin 2) : LegendrePicardLefschetzResult site where
  patch :=
    { nodalFamily := legendreNodalFamily site
      radiusSq := localRadiusSq
      radiusSq_pos := localRadiusSq_pos
      base := baseParameter site
      meridian_reg := meridian_regular site
      meridian_zero := meridian_zero site
      meridian_one := meridian_one site
      smoothingWinding := (legendreNodalFamily site).smoothingWinding
      smoothingWinding_eq := (legendreNodalFamily site).smoothingWinding_eq }
  transport :=
    { localTransport := endTransport
      localInverse := endInverse
      localInverse_left := endInverse_endTransport
      localInverse_right := endTransport_endInverse
      localTransport_one_annulus := fun point inside =>
        endTransport_one point (baseParameter_localBound site).le inside
      localTransport_one_inner := fun point inner =>
        endTransport_one_inner point (baseParameter_localBound site).le inner
      localTransport_one_outer := fun point outer =>
        endTransport_one_outer point (baseParameter_localBound site).le outer }
  action :=
    { vanishingCycle := Homology.vanishingCycle site
      vanishingCycle_eq := rfl
      monodromy := transvection 2 (Homology.vanishingCycle site)
      inverseMonodromy := transvection (-2) (Homology.vanishingCycle site)
      transvection_formula := fun _ => rfl
      inverse_transvection_formula := fun _ => rfl
      inverse_left := transvection_inverse_left 2 (Homology.vanishingCycle site)
      inverse_right := transvection_inverse_right 2 (Homology.vanishingCycle site) }
  compatibility :=
    { preserves_intersection := transvection_preserves_intersection 2 (Homology.vanishingCycle site)
      inverse_preserves_intersection := transvection_preserves_intersection (-2) (Homology.vanishingCycle site)
      fixes_vanishingCycle := transvection_fixes_vanishing 2 (Homology.vanishingCycle site)
      inverse_fixes_vanishingCycle := transvection_fixes_vanishing (-2) (Homology.vanishingCycle site)
      fixes_complementary := fun _ orth => transvection_fixes_orthogonal 2 orth
      agrees_with_matrix := transvection_two_eq_legendreMatrix site
      dual_period_transpose := fun cycle periods => by
        dsimp only
        rw [transvection_two_eq_legendreMatrix site cycle, legendre_periodMatrix_transpose site]
        exact evaluate_cycleAction_eq_transpose _ cycle periods }

/-! ## Positive and negative transverse (winding-one) local twists -/

/-- Positive transverse (winding-one) local twist action on genus-one homology. -/
@[expose] def positiveTransverseTwist (site : Fin 2) :
    GenusOne.Basic.Homology → GenusOne.Basic.Homology :=
  transvection 1 (Homology.vanishingCycle site)

/-- Negative transverse (winding-one) local twist action on genus-one homology. -/
@[expose] def negativeTransverseTwist (site : Fin 2) :
    GenusOne.Basic.Homology → GenusOne.Basic.Homology :=
  transvection (-1) (Homology.vanishingCycle site)

/-- The positive transverse local twist equals the positive adjacent braid-generator transvection. -/
theorem positiveTransverseTwist_eq_generator (site : Fin 2) (cycle : GenusOne.Basic.Homology) :
    positiveTransverseTwist site cycle =
      Homology.actGenerator ⟨site, .positive⟩ cycle :=
  (transvection_one_eq_genusOne (Homology.vanishingCycle site) cycle).trans
    (Homology.positive_generator_is_transvection site cycle).symm

/-- The negative transverse local twist equals the negative adjacent braid-generator inverse transvection. -/
theorem negativeTransverseTwist_eq_generator (site : Fin 2) (cycle : GenusOne.Basic.Homology) :
    negativeTransverseTwist site cycle =
      Homology.actGenerator ⟨site, .negative⟩ cycle :=
  (transvection_neg_one_eq_genusOne (Homology.vanishingCycle site) cycle).trans
    (Homology.negative_generator_is_inverseTransvection site cycle).symm

/-- Two positive transverse twists recover the squared Legendre monodromy action. -/
theorem positiveTransverseTwist_squared (site : Fin 2) (cycle : GenusOne.Basic.Homology) :
    positiveTransverseTwist site (positiveTransverseTwist site cycle) =
      (legendrePicardLefschetzTheorem site).action.monodromy cycle :=
  transvection_compose 1 1 (Homology.vanishingCycle site) cycle

/-- Positive and negative transverse local twists are inverses of each other. -/
theorem negative_positive_transverse_inverse (site : Fin 2) (cycle : GenusOne.Basic.Homology) :
    negativeTransverseTwist site (positiveTransverseTwist site cycle) = cycle ∧
    positiveTransverseTwist site (negativeTransverseTwist site cycle) = cycle :=
  ⟨transvection_inverse_left 1 (Homology.vanishingCycle site) cycle,
   transvection_inverse_right 1 (Homology.vanishingCycle site) cycle⟩

/-- Positive and negative transverse local twists act with provably opposite signs on the dual cycle. -/
theorem positiveTransverseTwist_ne_negativeTransverseTwist (site : Fin 2) :
    let dual := if site = 0 then bCycle (0 : Fin 1) else aCycle (0 : Fin 1)
    positiveTransverseTwist site dual ≠ negativeTransverseTwist site dual := by
  dsimp only
  rcases finTwo_cases site with zero | one <;> subst site
  · intro same
    have h0 := congrArg (fun v : GenusOne.Basic.Homology => v 0) same
    revert h0
    decide +kernel
  · intro same
    have h1 := congrArg (fun v : GenusOne.Basic.Homology => v 1) same
    revert h1
    decide +kernel

/-- Legendre squared monodromy is nontrivial and distinct from its inverse on the dual cycle. -/
theorem legendrePicardLefschetz_nontrivial (site : Fin 2) :
    let result := legendrePicardLefschetzTheorem site
    let dual := if site = 0 then bCycle (0 : Fin 1) else aCycle (0 : Fin 1)
    result.action.monodromy dual ≠ dual ∧
    result.action.inverseMonodromy dual ≠ dual ∧
    result.action.monodromy dual ≠ result.action.inverseMonodromy dual := by
  dsimp only
  rcases finTwo_cases site with zero | one <;> subst site
  · refine ⟨?_, ?_, ?_⟩ <;>
      (intro same; have h0 := congrArg (fun v : GenusOne.Basic.Homology => v 0) same; revert h0; decide +kernel)
  · refine ⟨?_, ?_, ?_⟩ <;>
      (intro same; have h1 := congrArg (fun v : GenusOne.Basic.Homology => v 1) same; revert h1; decide +kernel)

end Purelib.Curves.Legendre.PicardLefschetz

end
