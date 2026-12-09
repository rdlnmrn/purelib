module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.Parameters.Roots
import Purelib.Curves.Superelliptic.Infinity.Parameters.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection

/-!
# Original matching readbacks at a signed boundary point

The supplied reciprocal or higher matching retains its original finite label, component/native
position and affine image entry. All lookups reuse the actual stored ordinary fibre and positions.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace Matching

/-- The original source-label type of the actual reciprocal or higher matching. -/
@[expose] def Label {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) : Type :=
  PSum.casesOn (motive := fun _ => Type) roots
    (fun _linear => Fin prepared.components.components.length)
    (fun _original => Fin sheets)

/-- Read the same complete ordinary fibre retained by either matching branch. -/
@[expose] def fibre {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) : Curve.FibrePreparation curve point.val :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) →
        Matching (point := point) roots inputs → Curve.FibrePreparation curve point.val) roots
    (fun _linear _inputs matched => ReciprocalInputs.FibreMatchingAt.fibre matched)
    (fun _original _inputs matched => ParameterRoots.FibreMatchingAt.fibre matched)
    inputs matched

/-- Read the same original ordinary localization, without another selection or root bank. -/
@[expose] def localized {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) :
    OuterRadius.AffineSelection.Localization curve (fibre matched).radicand.val (fibre matched).radicand.property.2
      (fibre matched).frame :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        OuterRadius.AffineSelection.Localization curve (fibre matched).radicand.val
          (fibre matched).radicand.property.2 (fibre matched).frame) roots
    (fun _linear _inputs matched =>
      OuterRadius.ReciprocalInputs.FibreMatching.localized
        (ReciprocalInputs.FibreMatchingAt.matching matched))
    (fun _original _inputs matched =>
      OuterRadius.ParameterRoots.FibreMatching.localized
        (ParameterRoots.FibreMatchingAt.matching matched))
    inputs matched

/-- Read the original component/native occurrence of one retained branch label.

Reciprocal labels are original components, with their bounded singleton
local position supplied by the actual degree-one law. Higher labels read
the already materialized original position vector; no lookup is prepared.
-/
@[expose] def position {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) (label : Label roots) :
    Position prepared.components.decomposition :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → Matching (point := point) roots inputs →
        Label roots → Position prepared.components.decomposition) roots
    (fun linear _inputs _matched label => reciprocalPosition (prepared := prepared) linear.1 label)
    (fun _original _inputs matched label =>
      Data.Fin.Bijection.CompleteDecomposition.Positions.get
        (OuterRadius.ParameterRoots.FibreMatching.positions
          (ParameterRoots.FibreMatchingAt.matching matched)) label)
    inputs matched label

/-- Read the actual branch label of the same retained component/native position.

A reciprocal matching is indexed by original components. A higher
matching retains the original decomposition's signed sheet label. The
operation neither searches for an endpoint nor constructs a matching.
-/
def labelAt {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (_matched : Matching (point := point) roots inputs)
    (position : Position prepared.components.decomposition) : Label roots :=
  PSum.casesOn (motive := fun roots => Label roots) roots
    (fun _linear => position.1)
    (fun _original => prepared.components.decomposition.read position)

/-- The original matching reads that same component/native position from its actual branch label.

Only the genuine reciprocal degree-one law identifies its bounded local
position with zero. The higher branch uses its original retained
positions-vector readback; no equal-count sheet identification is used.
-/
theorem position_labelAt {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs)
    (actual : Position prepared.components.decomposition) :
    position matched (labelAt matched actual) = actual := by
  cases roots with
  | inl linear =>
    rcases actual with ⟨component, native⟩
    have one : (prepared.components.component component).2.labels.length = 1 :=
      (prepared.components.component_length component).trans linear.1
    have bounded : native.val < 1 :=
      Eq.mp (congrArg (fun count : Nat => native.val < count) one) native.isLt
    have nativeZero : native.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bounded)
    have scalar : (reciprocalPosition (prepared := prepared) linear.1 component).2 = native :=
      Fin.ext nativeZero.symm
    exact congrArg (fun index : Fin (prepared.components.component component).2.labels.length =>
      (⟨component, index⟩ : Position prepared.components.decomposition)) scalar
  | inr _original =>
    exact prepared.components.decomposition.read_injective
      (matched.matching.positions.read_get (prepared.components.decomposition.read actual))

/-- Read an original sheet label through its actual retained component-orbit member.

The existing decomposition map reads that same position in the original
component's stored labels. No equal-count cast, search or reconstruction
of the infinity action is used.
-/
def read {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) (label : Label roots) : Fin sheets :=
  prepared.components.decomposition.read (position matched label)

/-- The exact original paired-image entry at one actual component/native position. -/
@[expose] def Entry {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) (position : Position prepared.components.decomposition) :=
  OuterRadius.AffineSelection curve point.val
    (Inputs.parameter inputs (Roots.nativeIndex roots position.1 position.2))
    (Inputs.apart inputs (Roots.nativeIndex roots position.1 position.2))
    (Inputs.get inputs position.1 position.2).geometric
    (fibre matched).radicand.val (fibre matched).radicand.property.2
    (fibre matched).frame (fibre matched).family (fibre matched).outputs (localized matched).val

/-- Read the actual stored paired image and samples at their original branch label. -/
@[expose] def get {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    (matched : Matching (point := point) roots inputs) (label : Label roots) :
    Entry matched (position matched label) :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        (label : Label roots) → Entry matched (position matched label)) roots
    (fun _linear _inputs matched label =>
      OuterRadius.ReciprocalInputs.FibreMatching.get
        (ReciprocalInputs.FibreMatchingAt.matching matched) label)
    (fun _original _inputs matched label =>
      OuterRadius.ParameterRoots.FibreMatching.get
        (ParameterRoots.FibreMatchingAt.matching matched) label)
    inputs matched label

end Matching

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
