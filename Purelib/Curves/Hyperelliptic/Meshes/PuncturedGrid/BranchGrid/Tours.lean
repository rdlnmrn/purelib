module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid
public import Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges
public import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryGluing
import Purelib.Curves.Hyperelliptic.Topology.PreparedCycleModels
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchConfiguration
import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
public import Purelib.Polynomial.Geometry.ClearPath.Reverse
public import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.Vertices
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

/-! Grid membership of the original connector and boundary paths of a prepared tour. -/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges
open Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure
open Purelib.Geometry
open Purelib.Polynomial.Geometry
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Geometry.Grid.FromStates
open Purelib.Roots.State
open Purelib.Roots.SquareRoot.Continuation

namespace Grid

/-- All original connector and boundary corners of a retained owner-closed tour lie in one grid. Reversing the connector
introduces no new coordinates. -/
@[expose] def ContainsTourVertices {genus : Nat} {curve : HyperellipticCurve genus} {gridAmbient :
  Rational.Box}
    (grid : ClearGrid curve.polynomial gridAmbient) (tour :
      ClosedBoundaryDoublePath curve)
      : Prop :=
  ContainsPathVertices grid tour.joined.data.connector ∧
    ContainsPathVertices grid tour.joined.data.rightBoundaryPath ∧
    ContainsPathVertices grid (BranchCutLifts.ClearPath.reverse tour.joined.data.connector) ∧
    ContainsPathVertices grid tour.joined.data.leftBoundaryPath

/-- Both return-check outcomes retain the supplied connector and boundary paths. Grid membership therefore uses their
geometry without unfolding the chosen preparation banks. -/
theorem containsTourVertices_total {genus : Nat} {curve : HyperellipticCurve genus}
    {gridAmbient leftAmbient rightAmbient connectorAmbient : Rational.Box}
    (grid : ClearGrid curve.polynomial gridAmbient)
    (leftState : WindingOne.Basic.WindingOneState curve.polynomial leftAmbient)
    (rightState : WindingOne.Basic.WindingOneState curve.polynomial rightAmbient)
    (connector : Polynomial.Geometry.ClearPath curve.polynomial connectorAmbient leftState.box.anchor
      rightState.box.anchor)
    (within : connector.WithinAmbient)
    (owner : SquareRootContinuationChain.Owner (curve.polynomial.eval leftState.box.anchor))
    (connectorOn : ContainsPathVertices grid connector)
    (rightOn : ContainsPathVertices grid (BranchCutLifts.ownerBoundaryPath
      rightState))
    (leftOn : ContainsPathVertices grid (BranchCutLifts.ownerBoundaryPath
      leftState)) :
    ContainsTourVertices grid
      (ClosedBoundaryDoublePath.total leftState rightState connector
        within owner) := by
  unfold ClosedBoundaryDoublePath.total
  dsimp only
  split
  · rename_i closed accepted
    unfold ContainsTourVertices
    rw [ClosedBoundaryDoublePath.checkReturn_joined _ closed accepted]
    exact ⟨connectorOn, rightOn, ContainsPathVertices.reverse grid connector
      connectorOn, leftOn⟩
  · exact ⟨connectorOn, rightOn, ContainsPathVertices.reverse grid connector
      connectorOn, leftOn⟩

end Grid

/-- The paired A construction uses precisely the geometry present in the common branch grid, not a separately acquired
path with matching labels. -/
theorem branchGrid_aTour {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (index : Fin genus) :
    Grid.ContainsTourVertices
      (branchGrid curve (BranchConfiguration.configurationOfData
      curve branches).branches higher 0)
      (OwnerClosedCyclePair.ofData curve branches index).aTour := by
  apply Grid.containsTourVertices_total
  · exact branchGrid_connector curve _ higher 0 _ _
  · exact branchGrid_boundary curve _ higher 0 _
  · exact branchGrid_boundary curve _ higher 0 _

/-- Every paired B reference bridge uses the very same grid as A, including the additional actual branch-boundary loops
needed for root closure. -/
theorem branchGrid_bTour {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (index : Fin genus) :
    Grid.ContainsTourVertices
      (branchGrid curve (BranchConfiguration.configurationOfData
      curve branches).branches higher 0)
      (OwnerClosedCyclePair.ofData curve branches index).bTour := by
  apply Grid.containsTourVertices_total
  · exact branchGrid_connector curve _ higher 0 _ _
  · exact branchGrid_boundary curve _ higher 0 _
  · exact branchGrid_boundary curve _ higher 0 _

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid

namespace Purelib.Polynomial.Geometry.Grid.Extension.CoordinateInclusion

open Purelib
open Purelib.Curves.Hyperelliptic
open Purelib.Polynomial.Geometry.Grid (ClearGrid)

variable {ambient : Purelib.Geometry.Rational.Box}

/-- Coordinate inclusion preserves the vertices of all four retained paths of a closed boundary tour. -/
theorem tour {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus}
    {first second : ClearGrid curve.polynomial ambient} (included :
      CoordinateInclusion first second)
    (tour : Readings.PreparedBoundaryClosure.ClosedBoundaryDoublePath curve) (onGrid :
      Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid.Grid.ContainsTourVertices first tour) :
    Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid.Grid.ContainsTourVertices second tour :=
  ⟨included.path _ onGrid.1, included.path _ onGrid.2.1,
    included.path _ onGrid.2.2.1, included.path _ onGrid.2.2.2⟩

end Purelib.Polynomial.Geometry.Grid.Extension.CoordinateInclusion
