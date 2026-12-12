module
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
public import Purelib.Curves.Hyperelliptic.Paths.RectangularHorizontalTraceLengths
public import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Curves.Hyperelliptic.Paths.RectangularVerticalTraceLengths
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Readings.RectangularObservationAssembly

open Purelib.Integration.Rectangular

open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

@[expose] public section

/-! Automatic comparison geometry on the retained perimeter indices. The
local owner supplies containment; each side's coordinate identity supplies
its straight segments, including all coincident junctions. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation

open Purelib.Curves.Hyperelliptic.Paths.RectangularHorizontalTraceLengths
open Purelib.Curves.Hyperelliptic.Paths.RectangularVerticalTraceLengths

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {face : Meshes.PuncturedGridFaces.RegularFace bank}
      {models
    : InverseModels.BranchCellBank.FaceModels frames face}
  {sheet : Fin 2} (domain : Periods.PeriodDomain models sheet)
  {cuts : RectangularSegmentSplitting.GridCuts domain.geometry}
  {mesh : RectangularObservationMesh.ObservationMesh cuts face.cell.box}

namespace SideGeometry

/-- Prepare the original bottom perimeter geometry from its retained local owners and exact straight-coordinate
identity. -/
def bottom (traces : Paths.RectangularPerimeterTraces.PerimeterTraces mesh) :
    SideGeometry models (fun vertex => traces.bottom.point
      (traces.bottom.vertices.indexed vertex)) :=
  .horizontal models _ (fun vertex =>
    let owner := traces.bottom.leftOwner (traces.bottom.vertices.indexed vertex)
    (domain.patch.cell_refines owner.column owner.row).contains owner.contains)
    (fun vertex => Paths.RectangularHorizontalTraceLengths.point_height traces.bottom (traces.bottom.vertices.indexed
      vertex))

/-- Prepare the original top perimeter geometry from its retained local owners and exact straight-coordinate identity.
-/
def top (traces : Paths.RectangularPerimeterTraces.PerimeterTraces mesh) :
    SideGeometry models (fun vertex => traces.top.point
      (traces.top.vertices.indexed vertex)) :=
  .horizontal models _ (fun vertex =>
    let owner := traces.top.leftOwner (traces.top.vertices.indexed vertex)
    (domain.patch.cell_refines owner.column owner.row).contains owner.contains)
    (fun vertex => Paths.RectangularHorizontalTraceLengths.point_height traces.top (traces.top.vertices.indexed vertex))

/-- Prepare the original left perimeter geometry from its retained local owners and exact straight-coordinate identity.
-/
def left (traces : Paths.RectangularPerimeterTraces.PerimeterTraces mesh) :
    SideGeometry models (fun vertex => traces.left.point
      (traces.left.vertices.indexed vertex)) :=
  .vertical models _ (fun vertex =>
    let owner := traces.left.leftOwner (traces.left.vertices.indexed vertex)
    (domain.patch.cell_refines owner.column owner.row).contains owner.contains)
    (fun vertex => Paths.RectangularVerticalTraceLengths.point_horizontal traces.left (traces.left.vertices.indexed
      vertex))

/-- Prepare the original right perimeter geometry from its retained local owners and exact straight-coordinate identity.
-/
def right (traces : Paths.RectangularPerimeterTraces.PerimeterTraces mesh) :
    SideGeometry models (fun vertex => traces.right.point
      (traces.right.vertices.indexed vertex)) :=
  .vertical models _ (fun vertex =>
    let owner := traces.right.leftOwner (traces.right.vertices.indexed vertex)
    (domain.patch.cell_refines owner.column owner.row).contains owner.contains)
    (fun vertex => Paths.RectangularVerticalTraceLengths.point_horizontal traces.right (traces.right.vertices.indexed
      vertex))

end SideGeometry
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation
