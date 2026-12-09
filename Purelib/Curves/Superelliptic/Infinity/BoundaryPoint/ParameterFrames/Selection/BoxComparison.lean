module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Interior
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Localization

/-!
# Payments for a selected retained parameter root

The selected original localization retains its named comparison and pays
the sample floor or box inclusion at the supplied independent starts.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ParameterFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint.CacheHeader

/-- A selected root comparison whose later program samples remain in a retained outer box.

The original root bank and localization choose the reference stream. The
comparison retains its independently paid indices and uses half the strict
gap between the common paid parameter square and the supplied outer box.
-/
@[expose] def Selection.BoxComparison
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program)
    (outer : Box) (programStart rootStart : Nat) :=
  let roots := selection.roots.val
  let index := Power.Localization.ownerIndex selection.selected
  let reference := roots.parameter index
  let target := (Box.Interior.strictBoxGap payment.box outer / 2) ^ 2
  {paid : Comparison program.toApproximation reference.toApproximation programStart rootStart target //
    ∀ stage, paid.leftIndex ≤ stage → outer.Contains (program.sample stage)}

/-- Pay an outer box inclusion through a comparison to an original enclosed reference stream.

The reference stays in the supplied inner box at every stage. Its
strict inclusion pays half the four-side gap for the same comparison,
placing later samples of the supplied program in the outer box.
-/
private def Selection.payBoxComparison
    (program reference : GeometricApproximation)
    (equivalent : Equivalence.Equivalent program.toApproximation reference.toApproximation)
    (inner outer : Box) (strict : inner.StrictInterior outer)
    (referenceInside : ∀ stage, inner.Contains (reference.sample stage))
    (programStart rootStart : Nat) :
    let target := (Box.Interior.strictBoxGap inner outer / 2) ^ 2
    {paid : Comparison program.toApproximation reference.toApproximation programStart rootStart target //
      ∀ stage, paid.leftIndex ≤ stage → outer.Contains (program.sample stage)} := by
  let radius := Box.Interior.strictBoxGap inner outer / 2
  have positive : 0 < radius :=
    Fraction.Order.Field.div_pos_direct (Box.Interior.strictBoxGap_pos strict) (by decide)
  let paid := equivalent.compare programStart rootStart (radius ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct positive 2)
  refine ⟨paid, ?_⟩
  intro stage later
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict
    (referenceInside paid.rightIndex) (paid.close later (Nat.le_refl _)).le

/-- Pay both original comparison indices and keep every later sample in the supplied box. -/
def Selection.prepareBoxComparison
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program)
    (outer : Box) (strict : payment.box.StrictInterior outer) (programStart rootStart : Nat) :
    Selection.BoxComparison header program selection outer programStart rootStart := by
  let roots := selection.roots.val
  let index := Power.Localization.ownerIndex selection.selected
  let reference := roots.parameter index
  let equivalent := GeometricApproximation.equivalent_of_named program reference selection.equivalent
  exact payBoxComparison program reference equivalent payment.box outer strict
    (roots.sample_box index) programStart rootStart

end ComponentPoint.CacheHeader

end ParameterFrameHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
