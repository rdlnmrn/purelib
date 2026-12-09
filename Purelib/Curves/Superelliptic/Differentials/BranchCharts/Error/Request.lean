module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.PowerBound
public import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.Ring

/-! # Paying a branch density allowance on the same original retained cap -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric
open Branches.Neighborhoods (Cap)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {original : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

/-- Spatial refinement and the minimum observed stage for a paid branch density request.

The finite request has already selected its original cap refinement and
stage. Its spatial power and temporal radius each pay the same allowance
share before evaluation of any coefficient model.
-/
@[expose] public def DensitySelection (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) : Type _ :=
  let budget := allowance / (3 * errorGain rows cap.neighborhoods index cap.box)
  (radius : Rational) ×
    {refined : cap.Refinement radius // refined.val.box.normSqBound ^ sheets ≤ budget} ×
    {stage : Nat // floor ≤ stage ∧ quarterRadius 1 stage ≤ budget}

/-- Select the same spatial refinement and stage of a branch density request.

The original source gain fixes the common spatial and temporal allowance.
The cap combines its retained original center with new corner data.
-/
public def selectDensity (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) (positive : 0 < allowance) : DensitySelection rows cap floor allowance := by
  let gain := errorGain rows cap.neighborhoods index cap.box
  have gainPositive : 0 < gain := errorGain_positive rows cap.neighborhoods index cap.box
  let divisor := 3 * gain
  have divisorPositive : 0 < divisor := Arithmetic.mul_pos_direct (by decide) gainPositive
  let budget := allowance / divisor
  have budgetPositive : 0 < budget := Field.div_pos_direct positive divisorPositive
  let spatial := cap.refineForSpatialBound budget budgetPositive
  let time := Search.firstQuarterBelow 1 floor budget
  have timePaid : quarterRadius 1 time < budget :=
    Search.firstQuarterBelow_accurate 1 (by decide) floor budget budgetPositive
  have timeFloor : floor ≤ time := Search.firstQuarterBelow_ge 1 floor budget
  exact ⟨spatial.1, ⟨spatial.2.val, spatial.2.property.2⟩, time, timeFloor, timePaid.le⟩

namespace DensitySelection

variable {rows : curve.RowPolynomials coefficients} {sourceCap : Cap original index} {floor : Nat}
  {allowance : Rational}

/-- The original refined cap selected by the spatial allowance. -/
@[expose] public def cap (paid : DensitySelection rows sourceCap floor allowance) : Cap original index :=
  paid.2.1.val.val

/-- The original finite center-stage requirement of the request. -/
@[expose] public def stage (paid : DensitySelection rows sourceCap floor allowance) : Nat :=
  paid.2.2.val

/-- The same spatial and temporal allowance pays a model on the retained chart neighborhood. -/
private theorem errorBound_le_on_original_neighborhood (paid : DensitySelection rows sourceCap floor allowance)
    {neighborhoods : Branches.Neighborhoods curve}
    {center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index)} {stage : Nat}
    (later : paid.stage ≤ stage) (model : rows.BranchPolynomial center stage)
    (owner : neighborhoods = sourceCap.neighborhoods) : model.errorBound paid.cap.box ≤ allowance := by
  let gain := errorGain rows sourceCap.neighborhoods index sourceCap.box
  let divisor := 3 * gain
  let budget := allowance / divisor
  have gainPositive : 0 < gain := errorGain_positive rows sourceCap.neighborhoods index sourceCap.box
  have divisorPositive : 0 < divisor := Arithmetic.mul_pos_direct (by decide) gainPositive
  have radiusOrder : paid.cap.box.normSqBound ≤ sourceCap.box.normSqBound :=
    Box.normSqBound_le_of_refines (Box.Refinement.StrictInterior.refines paid.2.1.val.property.2.2.2)
  have time := (quarterRadius_antitone (show (0 : Rational) ≤ 1 by decide) later).trans paid.2.2.property.2
  have combined : paid.cap.box.normSqBound ^ sheets + quarterRadius 1 stage + quarterRadius 1 stage ≤ 3 * budget :=
    (add_le_add (add_le_add paid.2.1.property time) time).trans_eq (by ring1)
  have originalGain := (errorBound_le_gain model sourceCap.box paid.cap.box radiusOrder).trans_eq
    (congrArg (fun family => errorGain rows family index sourceCap.box *
      (paid.cap.box.normSqBound ^ sheets + quarterRadius 1 stage + quarterRadius 1 stage)) owner)
  have budgetExact : gain * (3 * budget) = allowance := by
    have swap : gain * (3 * budget) = budget * divisor := by
      dsimp only [divisor]
      ring1
    exact swap.trans (Rat.Fraction.Field.div_mul_cancel_of_ne allowance divisor divisorPositive.ne')
  exact originalGain.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct combined gainPositive.le).trans_eq budgetExact)

/-- A later model at the selected cap's actual center pays the original density allowance.

The supplied model retains its actual center and stage. Its density
bound uses exactly the cached cap's radius and the earlier stage floor.
-/
public theorem errorBound_le (paid : DensitySelection rows sourceCap floor allowance)
    {stage : Nat} (later : paid.stage ≤ stage)
    (model : rows.BranchPolynomial paid.cap.center.coordinate stage) :
    model.errorBound paid.cap.box ≤ allowance :=
  paid.errorBound_le_on_original_neighborhood later model
    (paid.cap.neighborhoods_eq.trans sourceCap.neighborhoods_eq.symm)

end DensitySelection

/-- The actual density selector retains a physical radius at most half its original source cap. -/
public theorem selectDensity_twice_radius_le (rows : curve.RowPolynomials coefficients)
    (cap : Cap original index) (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    (selectDensity rows cap floor allowance positive).cap.radius * 2 ≤ cap.radius := by
  let divisor := 3 * errorGain rows cap.neighborhoods index cap.box
  let budget := allowance / divisor
  have divisorPositive : 0 < divisor :=
    Arithmetic.mul_pos_direct (by decide) (errorGain_positive rows cap.neighborhoods index cap.box)
  have budgetPositive : 0 < budget := Field.div_pos_direct positive divisorPositive
  exact cap.refineForSpatialBound_twice_radius_le budget budgetPositive

/-- The actual physical density selection already pays the required gap inside its original source cap.

The returned chart remains the selected spatial refinement. Its source
cap provides the named support and the side gap without another search.
-/
public theorem selectDensity_source_support (rows : curve.RowPolynomials coefficients)
    (cap : Cap original index) (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    let physical := (selectDensity rows cap floor allowance positive).cap
    physical.box.StrictInterior cap.box ∧ physical.radius ≤ Box.Interior.strictBoxGap physical.box cap.box :=
  (selectDensity rows cap floor allowance positive).cap.strict_support_of_twice_radius_le cap
    (selectDensity_twice_radius_le rows cap floor allowance positive)

set_option genInjectivity false in
/-- The finer original cap and actual center polynomial paid for a specified density allowance.

The cap refinement retains its complete original center realization and
the model reads that same center at the selected stage. The stored scalar
is the model's actual uniform error on the refined cap.
-/
public structure DensityPreparation (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) where
  /-- The selected spatial refinement radius. -/
  radius : Rational
  /-- The refined cap retaining its complete original center realization. -/
  refined : cap.Refinement radius
  /-- The selected center stage at least the supplied floor. -/
  centerStage : {value : Nat // floor ≤ value}
  /-- The branch density model evaluated at the cap center and selected stage. -/
  centerModel : rows.BranchPolynomial cap.center.coordinate centerStage.val
  /-- The model's actual uniform error bound on the refined cap, paid below the allowance. -/
  errorBound : {bound : Rational // bound = centerModel.errorBound refined.val.box ∧ bound ≤ allowance}

/-- Pay any positive branch density allowance by a constructive spatial and center-stage request.

The original source gain fixes one common allowance for the squared
spatial power and both finite residuals. The cap refinement keeps its
saved center and corner ownership, while the existing finite geometric
search advances the center stage above the supplied floor.
-/
public def prepareDensity (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) (positive : 0 < allowance) : DensityPreparation rows cap floor allowance := by
  let paid := selectDensity rows cap floor allowance positive
  let model := rows.prepareBranchPolynomial cap.center.coordinate paid.stage
  let bound := model.errorBound paid.cap.box
  have settled := paid.errorBound_le_on_original_neighborhood (Nat.le_refl _) model rfl
  exact ⟨paid.1, paid.2.1.val, ⟨paid.stage, paid.2.2.property.1⟩, model, ⟨bound, rfl, settled⟩⟩

/-- The returned cap is exactly the original spatial selection made before coefficient evaluation. -/
public theorem prepareDensity_cap_eq (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    (prepareDensity rows cap floor allowance positive).refined.val =
      (selectDensity rows cap floor allowance positive).cap := (rfl)

/-- The returned center stage is exactly the retained original stage selection. -/
public theorem prepareDensity_stage_eq (rows : curve.RowPolynomials coefficients) (cap : Cap original index)
    (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    (prepareDensity rows cap floor allowance positive).centerStage.val =
      (selectDensity rows cap floor allowance positive).stage := (rfl)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
