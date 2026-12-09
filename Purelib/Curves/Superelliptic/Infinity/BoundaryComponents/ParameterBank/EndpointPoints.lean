module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows.Header
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Affine
import Purelib.Riemann.Branches.ClearSheetContinuation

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
