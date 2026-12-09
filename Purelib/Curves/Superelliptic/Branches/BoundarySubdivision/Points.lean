module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.List.Map
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Data.Rat.Fraction

/-! Saved shared packet nodes feed the original coarse strip frame at
exact normalized local times. New samples are not asserted to lie on the
old sampled straight chord; the original G and polygon are unchanged. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace RefinedEntry

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- Read the actual retained child point pair at the same original parent and native child occurrence.

The supplied whole-path spatial refinement has materialized each new
midpoint bank once. This operation reads its original supporting-chord
block and returns that same child pair, with only interval proofs changed.
-/
public def points (entry : RefinedEntry polygon extra saved)
    (spatial : path.SpatialRefinement extra) :
    {actual : ParameterChord overlaps path.sampling.stage // actual.interval = entry.interval} := by
  let original := path.chords[(position polygon entry.parent.index).val]'(position polygon entry.parent.index).isLt
  let block := spatial.get (position polygon entry.parent.index)
  have originalInterval : entry.parent.original.2 = original.interval :=
    (congrArg Prod.snd entry.parent.original_subdivision).trans
      ((subdivision_interval polygon entry.parent.index).trans (interval_at_index polygon entry.parent.index))
  have word : block.val.map ParameterChord.interval = entry.parent.children :=
    block.property.2.trans
      ((congrArg (fun interval : Subdivision.ParameterEdge =>
        Subdivision.dyadicEdges extra interval.left interval.right) originalInterval).symm.trans
          entry.parent.children_eq.symm)
  have count : block.val.length = entry.parent.count :=
    (List.Map.length_map ParameterChord.interval block.val).symm.trans
      ((congrArg List.length word).trans entry.parent.count_eq.symm)
  have bound : entry.index.val < block.val.length := entry.index.isLt.trans_eq count.symm
  let actual := block.val[entry.index.val]'bound
  have read : actual.interval =
      entry.parent.children[entry.index.val]'(entry.index.isLt.trans_eq entry.parent.count_eq) :=
    (List.Map.getElem_map ParameterChord.interval block.val entry.index.val bound
      (bound.trans_eq (List.Map.length_map ParameterChord.interval block.val).symm)).symm.trans
        (getElem_congr word rfl _)
  exact ⟨actual, read.trans entry.interval_eq.symm⟩

/-- The actual left node has the same signed packet parameter as the saved old-parent local time. -/
public theorem points_left (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    actual.val.1.endpoint.parameter = parameter polygon entry.parent.index entry.left :=
  (congrArg (fun interval : Subdivision.ParameterEdge => interval.left.parameter) actual.property).trans
    entry.bounds.2.2.2.1.symm

/-- The actual right node has the same signed packet parameter as the saved old-parent local time. -/
public theorem points_right (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    actual.val.2.endpoint.parameter = parameter polygon entry.parent.index entry.right :=
  (congrArg (fun interval : Subdivision.ParameterEdge => interval.right.parameter) actual.property).trans
    entry.bounds.2.2.2.2.symm

/-- Retain the same actual left-node packet bank in the original saved polygon's BoundaryCurve preparation.

The local time belongs to the original coarse chord, even though the new
point has its own genuinely new rational sample. No new program, inverse,
path, polygon or collar is produced by this transport.
-/
public def prepareLeft (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    Preparation polygon entry.parent.index entry.left entry.bounds.1 :=
  prepare polygon entry.parent.index entry.left entry.bounds.1
    (actual.val.1.readingsAt (entry.points_left actual) (parameter_inside polygon entry.parent.index entry.bounds.1))

/-- Retain the same actual right-node packet bank in the original saved polygon's BoundaryCurve preparation. -/
public def prepareRight (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    Preparation polygon entry.parent.index entry.right entry.bounds.2.1 :=
  prepare polygon entry.parent.index entry.right entry.bounds.2.1
    (actual.val.2.readingsAt (entry.points_right actual) (parameter_inside polygon entry.parent.index entry.bounds.2.1))

/-- Left preparation preserves the complete same retained packet bank after scalar time transport. -/
public theorem prepareLeft_readings (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    HEq (entry.prepareLeft actual).readings actual.val.1.readings :=
  (heq_of_eq (prepare_readings polygon entry.parent.index entry.left entry.bounds.1 _)).trans
    (actual.val.1.readingsAt_heq (entry.points_left actual)
      (parameter_inside polygon entry.parent.index entry.bounds.1))

/-- Right preparation preserves the complete same retained packet bank after scalar time transport. -/
public theorem prepareRight_readings (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    HEq (entry.prepareRight actual).readings actual.val.2.readings :=
  (heq_of_eq (prepare_readings polygon entry.parent.index entry.right entry.bounds.2.1 _)).trans
    (actual.val.2.readingsAt_heq (entry.points_right actual)
      (parameter_inside polygon entry.parent.index entry.bounds.2.1))

/-- The left preparation reads exactly the supplied actual left packet bank at its transported scalar time. -/
public theorem prepareLeft_readings_eq (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    (entry.prepareLeft actual).readings = actual.val.1.readingsAt (entry.points_left actual)
      (parameter_inside polygon entry.parent.index entry.bounds.1) := by
  exact prepare_readings polygon entry.parent.index entry.left entry.bounds.1 _

/-- The right preparation reads exactly the supplied actual right packet bank at its transported scalar time. -/
public theorem prepareRight_readings_eq (entry : RefinedEntry polygon extra saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval}) :
    (entry.prepareRight actual).readings = actual.val.2.readingsAt (entry.points_right actual)
      (parameter_inside polygon entry.parent.index entry.bounds.2.1) := by
  exact prepare_readings polygon entry.parent.index entry.right entry.bounds.2.1 _

/-- The original bounded point reader returns the identical native child of the same saved spatial block.

Any proof of the same native bound reads that same complete child pair.
The supplied cache is not selected again by interval equality or rebuilt
from its endpoint parameters.
-/
public theorem points_val (entry : RefinedEntry polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (bound : entry.index.val < (spatial.get (position polygon entry.parent.index)).val.length) :
    (entry.points spatial).val =
      (spatial.get (position polygon entry.parent.index)).val[entry.index.val]'bound := by
  unfold points
  rfl

end RefinedEntry

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
