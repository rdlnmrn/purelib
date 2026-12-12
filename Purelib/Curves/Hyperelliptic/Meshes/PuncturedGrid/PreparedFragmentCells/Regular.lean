module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Occurrence
public import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank.Clearance.Refinement
public import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.Entries
import Purelib.Curves.Hyperelliptic.Paths.PreparedPrimitivePaths
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.DependentProduct

/-! # Regularity of arbitrary actual source fragments on the clearance-refined grid

The original source neighborhoods exclude every refined branch hole.
A retained fragment's first point belongs both to its actual located cell
and to its own original source neighborhood. Its existing classification
therefore supplies an actual regular location. No full grid-edge or
ParentsOnLines certificate is asserted for an interior chord.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation (Data)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces LocatedCell RegularLocation)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Data.List (DependentProduct)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : Data curve} {higher : 1 < curve.polynomial.natDegree}

namespace PrimitiveFragmentCell

variable {bank : BranchCellBank curve branches higher} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge curve differential} {cuts : List Rational}
variable {partition : AxisPartition 0 1 cuts} {interval : Interval}

/-- Read the existing regular classification when actual neighborhood clearance excludes every hole.

The source point is a displayed original fragment endpoint. The impossible
hole branch uses its retained branch label and exact cell identity; no
face search or root comparison is rerun.
-/
def regularOfSeparated (faces : PuncturedFaces bank)
    (fragment : PrimitiveFragmentCell axes parent partition interval)
    (classified : LocatedCell faces.regulars faces.holes fragment.cell)
    (patch : ContinuedNeighborhood curve.polynomial count) (inside : patch.box.Contains fragment.first)
    (separated : ∀ index : Data.Index branches, (bank.cell index).box.Separated patch.box) :
    {location : RegularLocation faces.regulars fragment.cell // classified = .regular location} :=
  match classified with
  | .regular location => ⟨location, rfl⟩
  | .hole location => False.elim (by
      have same : bank.cell location.hole.index = fragment.cell :=
        location.hole.cell_eq.symm.trans location.cell_eq
      have holeInside : (bank.cell location.hole.index).box.Contains fragment.first :=
        Eq.mpr (congrArg (fun cell : Cell curve.polynomial (Cuts.Ambient curve) =>
          cell.box.Contains fragment.first) same) fragment.first_inside
      exact (separated location.hole.index).points_ne holeInside inside rfl)

end PrimitiveFragmentCell

section Covered

variable {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents)
    (neighborhoods : {values : List (ContinuedNeighborhood curve.polynomial count) //
      values = List.ofFn (fun index : Fin parents.length => (covered.entry index).val.neighborhood count)})

/-- The original stored neighborhood table has exactly one entry per literal covered parent occurrence. -/
private theorem neighborhoods_length : neighborhoods.val.length = parents.length :=
  (congrArg List.length neighborhoods.property).trans Data.List.OfFn.Basic.length_ofFn

/-- Read one whole stored original neighborhood without executing its producer again. -/
private def neighborhoodAt (index : Fin parents.length) : ContinuedNeighborhood curve.polynomial count :=
  neighborhoods.val[index.val]'(Eq.mpr (congrArg (fun length => index.val < length)
    (neighborhoods_length covered neighborhoods)) index.isLt)

/-- The bounded stored entry is the original covered patch's complete neighborhood factory. -/
private theorem neighborhoodAt_eq (index : Fin parents.length) :
    neighborhoodAt covered neighborhoods index = (covered.entry index).val.neighborhood count := by
  rcases neighborhoods with ⟨values, factory⟩
  cases factory
  exact Data.List.OfFn.Basic.getElem_ofFn _ index _

/-- The same actual stored neighborhood occurs in the retained table. -/
private theorem neighborhoodAt_member (index : Fin parents.length) :
    neighborhoodAt covered neighborhoods index ∈ neighborhoods.val :=
  List.getElem_mem _

/-- The cached first point of any located fragment lies in its original stored covering neighborhood. -/
private theorem first_inside_neighborhood (index : Fin parents.length)
    {bank : BranchCellBank curve branches higher} {axes : PrimitiveAxes bank.grid}
    {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
    (fragment : PrimitiveFragmentCell axes (parents[index.val]'index.isLt) partition interval) :
    (neighborhoodAt covered neighborhoods index).box.Contains fragment.first := by
  rewrite [neighborhoodAt_eq covered neighborhoods index, fragment.first_eq]
  have bounds := partition.interval_bounds fragment.member
  exact Curves.Hyperelliptic.Paths.PreparedPrimitivePaths.point_inside_of_endpoints _ _
    ((covered.entry index).val.start_inside count) (covered.entry index).property
    ⟨bounds.1, interval.ordered.le.trans bounds.2⟩

end Covered

namespace LocatedPrimitiveSplits

variable {bank : BranchCellBank curve branches higher}
variable {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents)
    (neighborhoods : {values : List (ContinuedNeighborhood curve.polynomial count) //
      values = List.ofFn (fun index : Fin parents.length => (covered.entry index).val.neighborhood count)})
variable {axes : PrimitiveAxes bank.grid} {splits : PrimitiveSplits axes parents}
variable (located : LocatedPrimitiveSplits axes splits)
variable (faces : PuncturedFaces bank)
variable (classified : Classifications faces located)

/-- One actual regular-location readback per original bounded parent and fragment occurrence.

This is the existing nested DependentProduct, indexed by the same retained
parents and interval lists. Every entry is an original RegularLocation and
the exact constructor readback of its supplied classification cache.
-/
@[expose] def RegularLocations : Type :=
  DependentProduct parents (fun index =>
    DependentProduct (splits.partitionAt index).intervals (fun position =>
      {location : RegularLocation faces.regulars
          ((located.fragmentsAt index).fragmentAt position).cell //
        PrimitiveFragmentCells.classificationAt faces (located.fragmentsAt index)
          (located.classificationsAt faces classified index) position = .regular location}))

/-- Derive every regular location from the given classified cells and the actual refined-hole separation.

Only retained source neighborhoods, locations and classifications are read.
No parent, midpoint lookup, branch answer, root query or face model runs.
All repetitions and stationary physical fragments keep their literal slots.
-/
def regularLocations
    (separated : ∀ (branch : Data.Index branches) (patch : ContinuedNeighborhood curve.polynomial count),
      patch ∈ neighborhoods.val → (bank.cell branch).box.Separated patch.box) :
    RegularLocations located faces classified :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      PrimitiveFragmentCell.regularOfSeparated faces
        ((located.fragmentsAt index).fragmentAt position)
        (PrimitiveFragmentCells.classificationAt faces (located.fragmentsAt index)
          (located.classificationsAt faces classified index) position)
        (neighborhoodAt covered neighborhoods index)
        (first_inside_neighborhood covered neighborhoods index
          ((located.fragmentsAt index).fragmentAt position))
        (fun branch => separated branch _ (neighborhoodAt_member covered neighborhoods index))))

end LocatedPrimitiveSplits

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
