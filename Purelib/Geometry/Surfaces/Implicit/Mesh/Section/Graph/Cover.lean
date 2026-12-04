module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Margins
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent

/-! # Check the original prepared partition for whole-cell graph coverage -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (PartitionAttempt PartitionCover ofBoundary inspectCell)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

set_option genInjectivity false in
/-- A bounded attempt to select a covering graph for every active original tetrahedron.

An unresolved volume retains its exact inspected leaf bank. An unmet
chart fit retains every original cell attempt and identifies the first
cell that still lacks full chart containment.
-/
public inductive GraphCoverage (prepared : Prepared input equation) where
  /-- One original checked leaf still lacks a signed volume enclosure or derivative. -/
  | unresolved (saved : VolumeInspection equation input.partition)
      (leaf : Fin input.partition.leaves.length) (missing : ¬ (saved.get leaf).Resolved)
  /-- One mixed original cell extends outside its own retained neighborhood. -/
  | tooWide (scale : NeighborhoodScale equation box) (attempts : PartitionAttempt scale prepared.sections)
      (leaf : Fin input.partition.leaves.length) (index : Fin 6)
      (failed : ¬ ((attempts.get leaf).get index).Ready)
  /-- Every original tetrahedron has its signed exclusion or its admitted whole-cell graph. -/
  | covered (scale : NeighborhoodScale equation box) (charts : PartitionCover scale prepared.sections)

/-- Check the original partition with the margins computed from its retained certificates.

An optional volume bank reuses the original value and derivative checks
if already available. The wall margin always comes from the existing
prepared boundary certificate. The actual chart endpoints decide coverage.
An obstructed bank keeps the scale for choosing a sufficient refinement.
-/
public def inspectGraphCover (prepared : Prepared input equation)
    (volume : VolumeInspection equation input.partition := VolumeInspection.inspect equation input.partition) :
    prepared.GraphCoverage :=
  match volume.verify with
  | .invalid leaf missing => .unresolved volume leaf missing
  | .valid regularity =>
    let wall := prepared.boundary.margin prepared.boundaryReady
    let regular := volume.margin regularity
    let ranges := SecantRanges.ofEquation equation box
    let scale := ofBoundary ranges wall.property.1 regular.property.1
    let attempts : PartitionAttempt scale prepared.sections :=
      DependentVector.ofFn fun leaf => DependentVector.ofFn fun index =>
        inspectCell ranges wall.property.1 regular.property.1 wall.property.2 regular.property.2
          (input.partition.leaf_refines (List.get_mem input.partition.leaves leaf))
          ((prepared.sections.get leaf).get index) (prepared.sectionsReady leaf index)
    match Check.check (fun leaf => ∀ index, ((attempts.get leaf).get index).Ready) with
    | .invalid leaf failed =>
      match Check.check (fun index => ((attempts.get leaf).get index).Ready) with
      | .invalid index missing => .tooWide scale attempts leaf index missing
      | .valid ready => False.elim (failed ready)
    | .valid ready =>
      .covered scale (DependentVector.ofFn fun leaf => DependentVector.ofFn fun index =>
        ((attempts.get leaf).get index).result (ready leaf index))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
