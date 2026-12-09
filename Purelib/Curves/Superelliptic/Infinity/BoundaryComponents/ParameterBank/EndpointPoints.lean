module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows.Preparation
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Affine

/-!
# Signed endpoint points of an original parameter bank

The source reads its native row and the target reads its cyclic successor.
Each reads its own original raw row, matching and complete fibre.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

/-- The signed view returns the same complete global q fibre under its exact scalar point transport.

This is an equality of the whole retained FibreAt value, including its
actual original frame and prepared rows. The Point's additional signed
observations do not rebuild or replace that numerical fibre cache.
-/
theorem prepareSignedPointAt_fibre
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (endpoint : Subdivision.Endpoint)
    (point_eq : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data source
      coordinates sheet endpoint point_eq).2.val =
      ParameterBudget.FibreAt.atValue data.1 ((saved.occurrences.get source).point endpoint.parameter)⁻¹
        (congrArg (fun point : Canonical => point⁻¹) point_eq)
        (ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
          (fun _ => rfl) endpoint.parameter endpoint.inside) := by
  rcases raw with ⟨point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, inputs⟩
    exact prepareLinearSignedPointAt_fibre curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq one inputs matched degree budget lower data.1 data.2
  | inr higherParameters =>
    rcases higherParameters with ⟨two, roots, inputs⟩
    exact prepareHigherSignedPointAt_fibre curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq two roots inputs matched degree budget lower data.1 data.2

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

/-- The signed view keeps the whole original prepared-fibre data pair under scalar q transport.

Its actual lower-bound proof and complete FibreAt travel together. This
uses the original transport's data law after the numerical fibre readback;
it is stronger than equality of only the point or original frame.
-/
private theorem prepareSignedPointAt_data
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (endpoint : Subdivision.Endpoint)
    (point_eq : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    (⟨ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
        (fun _ => rfl) endpoint.parameter endpoint.inside,
      (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data source
        coordinates sheet endpoint point_eq).2.val⟩ :
      PSigma fun paid : saved.framed.bank.ambient.normSqBound⁻¹ ≤
          normSq ((saved.occurrences.get source).point endpoint.parameter)⁻¹ =>
        ParameterBudget.FibreAt budget ((saved.occurrences.get source).point endpoint.parameter)⁻¹ paid) =
      Eq.mp (congrArg (fun parameter : Canonical =>
        PSigma fun paid : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq parameter =>
          ParameterBudget.FibreAt budget parameter paid)
        (congrArg (fun point : Canonical => point⁻¹) point_eq)) ⟨lower, data.1⟩ := by
  let parameter := ((saved.occurrences.get source).point endpoint.parameter)⁻¹
  have paid := ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
    (fun _ => rfl) endpoint.parameter endpoint.inside
  have numeric := prepareSignedPointAt_fibre curve prepared charts rows retained saved index raw degree budget lower
    data source coordinates sheet endpoint point_eq
  have reading := congrArg (fun value : ParameterBudget.FibreAt budget parameter paid =>
    (⟨paid, value⟩ : PSigma fun proof : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq parameter =>
      ParameterBudget.FibreAt budget parameter proof)) numeric
  exact reading.trans (ParameterBudget.FibreAt.atValue_data data.1 parameter
    (congrArg (fun point : Canonical => point⁻¹) point_eq) paid)

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

/-- The signed Point constructor retains the exact complete header of its supplied global row.

The numerical source is the same raw Fibre and ParameterRow. Constructor
header laws project the same original Point, roots, inputs, matching and
realization; the independently stored retagged q fibre has its separate
existing whole-data law. No endpoint or root program is rebuilt.
-/
theorem prepareSignedPointAt_cacheHeader
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (endpoint : Subdivision.Endpoint)
    (point_eq : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    ComponentPoint.cacheHeader
      (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data
        source coordinates sheet endpoint point_eq).1 =
      headerOfRow curve prepared charts rows retained saved index raw degree budget lower data
        source endpoint point_eq := by
  rcases raw with ⟨point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, inputs⟩
    rcases data with ⟨fibre, entries⟩
    exact prepareLinearSignedPointAt_cacheHeader curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq one inputs matched degree budget lower fibre entries
  | inr higherParameters =>
    rcases higherParameters with ⟨two, roots, inputs⟩
    rcases data with ⟨fibre, actual⟩
    exact prepareHigherSignedPointAt_cacheHeader curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq two roots inputs matched degree budget lower fibre actual

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

namespace ParameterBank

/-- Read the same native source row and construct only its actual signed source Point view.

The saved source-key incidence supplies its exact point equality. The
same global q budget, fibre and original name/realization rows are passed
as values before the Point's signed comparison is prepared.
-/
def prepareSourcePoint
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    ComponentPoint.QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) bank.degree.val bank.budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      ⟨0, by constructor <;> decide⟩ := by
  let index := Fin.cast saved.sources.positions_length source
  let raw := bank.original.get index
  let data := bank.get index
  let occurrence := saved.occurrences.get source
  have pointRead := (bank.original.start_point index).trans
    ((occurrence.point_eq 0).trans (Affine.line_zero occurrence.key.1 (occurrence.key.2 - occurrence.key.1))).symm
  exact prepareSignedPointAt curve prepared charts rows retained saved index raw bank.degree bank.budget
    (parameter_lower bank.original index) data source coordinates sheet ⟨0, by constructor <;> decide⟩ pointRead

/-- Read the actual cyclic successor row and construct only its signed target Point view.

The original finish-point law reads the identical native cache used by
the next source occurrence, including the closing occurrence. Orientation
comes from this source's original signed key and samples; no new matching,
q fibre, root, input or occurrence-name row is prepared.
-/
def prepareTargetPoint
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    ComponentPoint.QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) bank.degree.val bank.budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      ⟨1, by constructor <;> decide⟩ := by
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let raw := bank.original.get next
  let data := bank.get next
  let occurrence := saved.occurrences.get source
  have pointRead := (bank.original.finish_point index).trans
    ((occurrence.point_eq 1).trans (Affine.line_one occurrence.key.1 occurrence.key.2)).symm
  exact prepareSignedPointAt curve prepared charts rows retained saved next raw bank.degree bank.budget
    (parameter_lower bank.original next) data source coordinates sheet ⟨1, by constructor <;> decide⟩ pointRead

/-- The same original source row has the actual occurrence's zero endpoint coordinate. -/
theorem source_point_eq
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length) :
    (bank.original.get (Fin.cast saved.sources.positions_length source)).1.val =
      (saved.occurrences.get source).point 0 := by
  let index := Fin.cast saved.sources.positions_length source
  let occurrence := saved.occurrences.get source
  exact (bank.original.start_point index).trans
    ((occurrence.point_eq 0).trans (Affine.line_zero occurrence.key.1 (occurrence.key.2 - occurrence.key.1))).symm

/-- The actual cyclic successor row has the same signed occurrence's one endpoint coordinate. -/
theorem target_point_eq
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length) :
    (bank.original.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive
      (Fin.cast saved.sources.positions_length source))).1.val =
      (saved.occurrences.get source).point 1 := by
  let index := Fin.cast saved.sources.positions_length source
  let occurrence := saved.occurrences.get source
  exact (bank.original.finish_point index).trans
    ((occurrence.point_eq 1).trans (Affine.line_one occurrence.key.1 occurrence.key.2)).symm

/-- The signed source Point retains the complete header of its actual original bank row.

The supplied bank provides the same raw Fibre and ParameterRow values.
Only the source coordinate law specializes the constructor readback;
no executable source-Point preparation is called by this theorem.
-/
theorem prepareSourcePoint_cacheHeader
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    let index := Fin.cast saved.sources.positions_length source
    ComponentPoint.cacheHeader
      (prepareSourcePoint curve prepared charts rows retained bank source coordinates sheet).1 =
      headerOfRow curve prepared charts rows retained saved index (bank.original.get index)
        bank.degree bank.budget (parameter_lower bank.original index) (bank.get index)
        source ⟨0, by constructor <;> decide⟩
        (source_point_eq curve prepared charts rows retained bank source) := by
  let index := Fin.cast saved.sources.positions_length source
  exact prepareSignedPointAt_cacheHeader curve prepared charts rows retained saved index (bank.original.get index)
    bank.degree bank.budget (parameter_lower bank.original index) (bank.get index)
    source coordinates sheet ⟨0, by constructor <;> decide⟩
    (source_point_eq curve prepared charts rows retained bank source)

/-- The signed target Point retains the same complete header at its original cyclic successor row.

The next raw matching, inputs and realization remain the bank's actual
stored values, including the final-to-first occurrence. Scalar coordinate
transport identifies the target parameter without another preparation.
-/
theorem prepareTargetPoint_cacheHeader
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    let index := Fin.cast saved.sources.positions_length source
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
    ComponentPoint.cacheHeader
      (prepareTargetPoint curve prepared charts rows retained bank source coordinates sheet).1 =
      headerOfRow curve prepared charts rows retained saved next (bank.original.get next)
        bank.degree bank.budget (parameter_lower bank.original next) (bank.get next)
        source ⟨1, by constructor <;> decide⟩
        (target_point_eq curve prepared charts rows retained bank source) := by
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  exact prepareSignedPointAt_cacheHeader curve prepared charts rows retained saved next (bank.original.get next)
    bank.degree bank.budget (parameter_lower bank.original next) (bank.get next)
    source coordinates sheet ⟨1, by constructor <;> decide⟩
    (target_point_eq curve prepared charts rows retained bank source)

end ParameterBank

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
