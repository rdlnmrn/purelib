module

public import Purelib.Curves.Superelliptic.Infinity.Boundary
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
import Purelib.Data.Fin.Bijection.Decomposition.Positions

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius

/-!
# The original signed component choice

The stored signed comparison selects its actual component and native position
through the original pointwise matching and signed-source occurrence.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The original higher signed comparison at one actual saved boundary-source reading.

This exact view supplies all original mesh, budget, entry and signed-clock
indices explicitly. It adds no data, changes no sheet map and accepts
only the supplied original matching and signed sample values.
-/
@[expose] def SourceComparison (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside) : Type 2 :=
  let occurrence := saved.occurrences.get source
  let original := saved.meshes.cells.get occurrence.face
  ParameterRoots.FibreMatchingAt.SignedComparison
    (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
    (payment := payment) (point := point) (outside := outside) (requested := requested)
    (roots := roots) (inputs := inputs)
    (budget := original.budget.withDepthFloor original.comparison.floor
      |>.withDepthFloor saved.meshes.refined.depth)
    (mesh := saved.meshes.refined.mesh occurrence.face)
    (edgeBank := saved.meshes.refined.moves occurrence.face)
    (entry := occurrence.entry.1) (member := occurrence.bank_member) (coordinates := coordinates)
    (reversed := occurrence.entry.2) (sheet := sheet) (time := time) (inside := inside) matched readings

section PointViews

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
  {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
  {matched : ParameterRoots.FibreMatchingAt roots inputs}
  {readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside}

namespace SourceComparison

/-- Read the original stored component/native position selected by this same signed comparison. -/
def position (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) :
    prepared.components.decomposition.Position :=
  (OuterRadius.ParameterRoots.FibreMatching.positions
    (ParameterRoots.FibreMatchingAt.matching matched)).get
      (ParameterRoots.FibreMatchingAt.SignedComparison.choice compared).index

/-- The original selected position is read from the same saved matching at the signed comparison's actual label. -/
theorem position_selected
    (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) :
    compared.position =
      (OuterRadius.ParameterRoots.FibreMatching.positions
        (ParameterRoots.FibreMatchingAt.matching matched)).get
          (ParameterRoots.FibreMatchingAt.SignedComparison.choice compared).index := by
  rfl

/-- Read only the component key of that actual stored position. -/
@[expose]
def component (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) :
    Fin prepared.components.components.length := compared.position.1

/-- The point of the supplied ordinary matching is the same signed source point. -/
theorem point_eq (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) :
    point = (saved.occurrences.get source).point time :=
  ParameterRoots.FibreMatchingAt.SignedComparison.point_eq compared

end SourceComparison

end PointViews

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
