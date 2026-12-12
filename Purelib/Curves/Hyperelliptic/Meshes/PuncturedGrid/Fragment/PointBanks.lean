module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.EdgeSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedEdgeFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.RectangularSegmentSplitting

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries

open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Readings

@[expose] public section

/-!
# Common point banks for the original standard-period fragment spines

The same finite point list may be supplied to every face mesh. Points outside
a face are harmless; every actual analytic endpoint is retained with a
membership certificate. No request polynomial is evaluated by this fold.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PointBanks

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open _root_.Purelib.Geometry.Rectangle renaming AxisPartition -> Partition
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest RequestedParents)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces (RegularPrimitiveFragments
  RegularPrimitiveSplits)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames base.bank.grid}
  {domains : Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank frames
    base.faces.regulars}
  {source : Differential genus} {axes :
    PrimitiveAxes base.bank.grid}
  {count : Nat} {target : Rational}

namespace RegularPrimitiveFragments.SheetEntries

variable {parent : CenteredEdge curve source} {partition :
  Geometry.Rectangle.AxisPartition 0 1 (axes.parameters parent)}
  {request : LocalRequest parent count target}

/-- Collect every actual analytic split endpoint from the retained ordered original fragment requests without evaluating
a polynomial. -/
def points : ∀ {intervals : List PreparedAxisPartitions.Interval}
    {fragments : RegularFaces.RegularPrimitiveFragments axes parent partition intervals},
      Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.FragmentSheets domains request fragments → List
        Data.Gaussian.Basic.Canonical
  | _, _, .nil => []
  | _, _, .cons first rest => first.split.points ++
    points
    rest

/-- Every point of an actual indexed fragment belongs to the original whole parent point bank.

The proof follows the same retained sheet-entry spine as the indexed
reader. It preserves repeated coordinates and performs no selection,
root query, numerical evaluation or fragment reconstruction.
-/
theorem at_points_mem : ∀ {intervals : List PreparedAxisPartitions.Interval}
    {fragments : RegularFaces.RegularPrimitiveFragments axes parent partition intervals}
    (entries : FragmentSheets domains request fragments) (position : Fin intervals.length)
    (point : Data.Gaussian.Basic.Canonical),
    point ∈ (entries.at position).2.split.points → point ∈ points entries
  | _, _, .nil, position, _, _ => Fin.elim0 position
  | _, _, .cons first _remaining, ⟨0, _bound⟩, point, member => by
      change point ∈ first.split.points at member
      exact List.mem_append_left _ member
  | _, _, .cons first remaining, ⟨position + 1, bound⟩, point, member => by
      change point ∈ (remaining.at ⟨position, Nat.lt_of_succ_lt_succ bound⟩).2.split.points at member
      exact List.mem_append_right first.split.points
        (at_points_mem remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩ point member)

end RegularPrimitiveFragments.SheetEntries

namespace RegularPrimitiveSplits.SheetEntries

/-- Concatenate all actual analytic endpoint lists across the retained original parent-request spine without rebuilding
its fragment owners. -/
def points : ∀ {parents : List (PreparedSubdivisionModelCore.CenteredEdge curve source)} {splits :
  PreparedPrimitiveSplits.PrimitiveSplits axes parents}
    {fragments : RegularFaces.RegularPrimitiveSplits (base := base) axes splits} {requests :
      UniformPreparedRequests.RequestedParents count target parents},
    Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SplitSheets domains fragments requests → List
      Data.Gaussian.Basic.Canonical
  | _, _, _, _, .nil => []
  | _, _, _, _, .cons first rest =>
      Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PointBanks.RegularPrimitiveFragments.SheetEntries.points first
        ++
        points
        rest

end RegularPrimitiveSplits.SheetEntries
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PointBanks
