module

public import Purelib.Curves.Superelliptic.Infinity.Boundary
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Linear
import Purelib.RootIsolation.Power.Frame
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Global parameter banks on retained boundary fibres

One budget and positive degree are prepared before the native-position
rows. Each row retains the same original boundary fibre and realizes its
cached linear or higher parameter data within that shared budget.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section GlobalParameterBank

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

/-- The same raw native vertex supplies its original reciprocal lower bound. -/
theorem parameter_lower
    (original : BoundaryGrid.Fibres saved requested) (index : Fin saved.sources.keys.length) :
    saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (original.get index).1.val⁻¹ := by
  let source := Fin.cast saved.sources.positions_length.symm index
  let occurrence := saved.occurrences.get source
  have pointRead := (original.start_point index).trans
    ((occurrence.point_eq 0).trans (Affine.line_zero occurrence.key.1 (occurrence.key.2 - occurrence.key.1))).symm
  have inverseRead := congrArg (fun point : Canonical => normSq point⁻¹) pointRead
  exact (saved.occurrences.reciprocal_lower source (time := 0) (by constructor <;> decide)).trans_eq
    inverseRead.symm

/-- The same raw native vertex supplies its original reciprocal upper bound in the retained budget. -/
private theorem parameter_upper
    (original : BoundaryGrid.Fibres saved requested)
    {degree : Nat.Positive.RootDegree}
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) (index : Fin saved.sources.keys.length) :
    normSq (original.get index).1.val⁻¹ ≤ budget.upper := by
  let source := Fin.cast saved.sources.positions_length.symm index
  let occurrence := saved.occurrences.get source
  have pointRead := (original.start_point index).trans
    ((occurrence.point_eq 0).trans (Affine.line_zero occurrence.key.1 (occurrence.key.2 - occurrence.key.1))).symm
  have inverseRead := congrArg (fun point : Canonical => normSq point⁻¹) pointRead
  exact inverseRead.trans_le
    ((saved.occurrences.reciprocal_upper source (time := 0) (by constructor <;> decide)).trans_eq budget.upper_eq.symm)

/-- The original parameter realization or linear occurrence entries over one actual shared q fibre.

The supplied Parameters value is the same cached reciprocal-or-higher
branch. The ordinary matched payload is not an argument to this field
type. The actual point, radius payment, budget, roots and frame relation
remain its original parents.
-/
@[expose] def ParameterData
    {extra : Option (List Fraction.Rational)} (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point)
    (parameters : payment.Parameters point outside requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Fraction.Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    (lower : lowerBound ≤ normSq point⁻¹)
    (fibre : ParameterBudget.FibreAt budget point⁻¹ lower) : Type _ :=
  PSum.casesOn (motive := fun _ => Type _) parameters
    (fun reciprocal => OuterRadius.ReciprocalInputs.FrameEntries reciprocal.2 fibre)
    (fun higherParameters =>
      {actual : OuterRadius.ParameterRoots.Realization higherParameters.2.1 //
        ∃ same : higherParameters.2.1.degree.val = degree.val,
          fibre.original = Eq.mp
            (congrArg (fun value : Nat.Positive.RootDegree =>
              Frame.Realization point⁻¹ value) same) actual.actual})

/-- One original native position's q bank and its same actual parameter-name realization.

The retained q fibre has the common budget value. The field view consumes
only that original row's point and Parameters projections, while this
complete row remains the nominal parent of the stored bank entry.
-/
@[expose] def ParameterRow
    (index : Fin saved.sources.keys.length) (row : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq row.1.val⁻¹) : Type _ :=
  (fibre : ParameterBudget.FibreAt budget row.1.val⁻¹ lower) ×
    ParameterData saved.payment row.1.val row.1.property.2 row.2.1 degree budget lower fibre

/-- Materialize one q fibre from its actual retained parameter branch and supplied budget.

The branch payload stays a value throughout primitive PSum elimination.
The scalar degree equality is proved before preparing a higher
realization. Each branch preserves the original fibre/name producer order;
no ordinary matching or whole native row is eliminated or reconstructed.
-/
private def prepareParameterRowData
    {extra : Option (List Fraction.Rational)} (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point)
    (parameters : payment.Parameters point outside requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Fraction.Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    (lower : lowerBound ≤ normSq point⁻¹) (upper : normSq point⁻¹ ≤ budget.upper) :
    (fibre : ParameterBudget.FibreAt budget point⁻¹ lower) ×
      ParameterData payment point outside parameters degree budget lower fibre :=
  PSum.casesOn (motive := fun parameters =>
      (fibre : ParameterBudget.FibreAt budget point⁻¹ lower) ×
        ParameterData payment point outside parameters degree budget lower fibre) parameters
    (fun reciprocal =>
      let fibre := ParameterBudget.FibreAt.ofParameter budget point⁻¹ lower upper
      let entries := OuterRadius.ReciprocalInputs.prepareFrameEntries degree.val degree.property
        budget reciprocal.2 fibre
      ⟨fibre, entries⟩)
    (fun higherParameters =>
      let roots := higherParameters.2.1
      have degreeRead : roots.degree.val.value = degree.val.value :=
        roots.degree.property.trans degree.property.symm
      have same : roots.degree.val = degree.val :=
        (Nat.Positive.RootDegree.mk.injEq roots.degree.val.value roots.degree.val.positive
          degree.val.value degree.val.positive).mpr degreeRead
      let actual := OuterRadius.ParameterRoots.prepareRealization roots
      let originalFrame := Eq.mp
        (congrArg (fun value : Nat.Positive.RootDegree => Frame.Realization point⁻¹ value) same) actual.actual
      let fibre := ParameterBudget.FibreAt.ofPositiveOriginal budget point⁻¹ lower upper originalFrame
      ⟨fibre, actual, same,
        ParameterBudget.FibreAt.ofPositiveOriginal_original budget point⁻¹ lower upper originalFrame⟩)

/-- Read one original native row's parameter cache and materialize its q data once.

The complete row, including its ordinary matching, remains the bank's
original indexed parent. The numerical worker consumes only its same
point and retained Parameters value, without destructuring the unused
ordinary matching or preparing any root/input/ordinary bank again.
-/
private def prepareParameterRow
    (index : Fin saved.sources.keys.length) (row : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq row.1.val⁻¹)
    (upper : normSq row.1.val⁻¹ ≤ budget.upper) :
    ParameterRow index row degree budget lower :=
  prepareParameterRowData saved.payment row.1.val row.1.property.2 row.2.1 degree budget lower upper

set_option genInjectivity false in
/-- The original native-position infinity vector and one shared q preparation per original position.

The common positive degree and q budget are retained values before the
row callback. The original vector remains the first field, so equal
coordinates or repeated positions do not merge distinct input owners.
-/
structure ParameterBank
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (requested : Nat) where
  /-- The identical original native-position infinity bank retained before q preparation. -/
  original : BoundaryGrid.Fibres saved requested
  /-- The same positive degree selected from the actual original parameter branch. -/
  degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower}
  /-- The same common q budget prepared before all native-position row callbacks. -/
  budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree.val
  /-- The cached q-preparation row vector indexed by each original bounded native position. -/
  rows : DependentVector (fun index : Fin saved.sources.keys.length =>
    ParameterRow index (original.get index) degree budget (parameter_lower original index))

/-- Prepare one shared q bank beside the same original finite native-position infinity bank.

The first original parameter branch supplies the positive degree. The
original global radius and ambient bounds determine the same q budget
before any row is built. Each callback is fully applied to its actual
position and retains its own original inputs, realization and q fibre.
No physical source, sheet, sign or component request is selected here.
-/
def prepareParameterBank
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) : ParameterBank saved requested := by
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let first := original.get zero
  let degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower} :=
    PSum.casesOn (motive := fun _ =>
        {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower}) first.2.1
      (fun reciprocal => ⟨⟨1, by decide⟩, reciprocal.1.symm⟩)
      (fun higherParameters => higherParameters.2.1.degree)
  let source := Fin.cast saved.sources.positions_length.symm zero
  have lowerPositive : 0 < saved.framed.bank.radius ^ 2 :=
    Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2
  have upperPositive : 0 < saved.framed.bank.ambient.normSqBound :=
    lowerPositive.trans_le ((saved.occurrences.point_norm_lower source (time := 0) (by constructor <;> decide)).trans
      (saved.framed.bank.ambient.normSq_le_normSqBound
        (saved.occurrences.point_boundary source (time := 0) (by constructor <;> decide)).1))
  let budget := ParameterBudget.ofBounds saved.framed.bank.ambient.normSqBound⁻¹
    (Field.inv_pos_direct upperPositive) (saved.framed.bank.radius ^ 2)⁻¹
    (Field.inv_pos_direct lowerPositive) degree.val
  let rows := DependentVector.ofFn (size := saved.sources.keys.length) fun index =>
    let row := original.get index
    prepareParameterRow index row degree budget (parameter_lower original index) (parameter_upper original budget index)
  exact ⟨original, degree, budget, rows⟩

namespace ParameterBank

/-- Read the actual cached row at its original bounded native position without preparing it again. -/
def get (bank : ParameterBank saved requested) (index : Fin saved.sources.keys.length) :
    ParameterRow index (bank.original.get index) bank.degree bank.budget (parameter_lower bank.original index) :=
  bank.rows.get index

end ParameterBank

/-- The global q-bank producer retains its complete supplied original native-position infinity bank. -/
theorem prepareParameterBank_original
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) :
    (prepareParameterBank saved requested original).original = original := (rfl)

end Fibres

end GlobalParameterBank

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
