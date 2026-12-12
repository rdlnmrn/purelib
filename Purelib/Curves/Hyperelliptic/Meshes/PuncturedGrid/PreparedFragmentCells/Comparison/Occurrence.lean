module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Occurrence
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests.Subdivision

/-! # Bounded reads of the original fragment comparison caches

The same parent and interval indices select complete stored comparisons.
Classification equalities transport those existing results; no Point,
entry, request, domain or numerical observation is acquired by a reader.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces LocatedCell RegularLocation HoleLocation)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest RequestedParents)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {target : Rational} {domains : FaceDomainBank frames faces.regulars}

namespace PrimitiveFragmentCell

variable {parent : CenteredEdge curve differential} {cuts : List Rational}
variable {partition : AxisPartition 0 1 cuts} {interval : Interval}

/-- The exact original regular-or-hole comparison type of a supplied classified fragment. -/
@[expose] def Comparison (domains : FaceDomainBank frames faces.regulars)
    (request : LocalRequest parent count target) (fragment : PrimitiveFragmentCell axes parent partition interval) :
    LocatedCell faces.regulars faces.holes fragment.cell → Type
  | .regular location => RegularRequest domains request fragment location
  | .hole location => {value : HoleLocation faces.holes fragment.cell // value = location}

end PrimitiveFragmentCell

namespace PrimitiveFragmentCells

variable {parent : CenteredEdge curve differential}
variable {partition : AxisPartition 0 1 (axes.parameters parent)}

/-- Read the complete retained comparison at its original bounded fragment occurrence. -/
@[expose] def comparisonAt (request : LocalRequest parent count target) :
    {intervals : List Interval} → (located : PrimitiveFragmentCells axes parent partition intervals) →
    (classified : Classifications faces located) → Comparisons domains request located classified →
    (index : Fin intervals.length) →
    PrimitiveFragmentCell.Comparison domains request (located.fragmentAt index)
      (classificationAt faces located classified index)
  | [], .nil, _, _, index => Fin.elim0 index
  | _, .cons _ _, classified, compared, ⟨0, _⟩ => by
      rcases classified with ⟨head, tail⟩
      cases head with
      | regular location => exact compared.1
      | hole location => exact compared.1
  | _, .cons _ remaining, classified, compared, ⟨index + 1, bounded⟩ =>
      comparisonAt request remaining classified.2 compared.2 ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

/-- Read the SAME regular request using its actual retained classification constructor equality.

Only the dependent result type is transported. Both original Point and
entry caches remain the complete values read from the comparison spine.
-/
@[expose] def regularAt (request : LocalRequest parent count target) {intervals : List Interval}
    (located : PrimitiveFragmentCells axes parent partition intervals)
    (classified : Classifications faces located) (compared : Comparisons domains request located classified)
    (index : Fin intervals.length)
    (location : RegularLocation faces.regulars (located.fragmentAt index).cell)
    (regular : classificationAt faces located classified index = .regular location) :
    PrimitiveFragmentCell.RegularRequest domains request (located.fragmentAt index) location :=
  Eq.mp (congrArg (PrimitiveFragmentCell.Comparison domains request (located.fragmentAt index)) regular)
    (comparisonAt request located classified compared index)

end PrimitiveFragmentCells

namespace LocatedPrimitiveSplits

/-- Read the entire original comparison spine at the same bounded parent occurrence. -/
@[expose] def comparisonsAt : {parents : List (CenteredEdge curve differential)} →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    (requests : RequestedParents count target parents) → (classified : Classifications faces located) →
    Comparisons domains located requests classified → (index : Fin parents.length) →
    PrimitiveFragmentCells.Comparisons domains (requests.get index) (located.fragmentsAt index)
      (located.classificationsAt faces classified index)
  | [], _, .nil, _, _, _, index => Fin.elim0 index
  | _, _, .cons _ _, .cons _ _, _, compared, ⟨0, _⟩ => compared.1
  | _, _, .cons _ remaining, .cons _ rest, classified, compared, ⟨index + 1, bounded⟩ =>
      comparisonsAt remaining rest classified.2 compared.2 ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

end LocatedPrimitiveSplits

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

end
