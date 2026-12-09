module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Points
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Realization
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Rat.Fraction

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Actual newly introduced outer vertices retain their shared packet nodes
and their original cap coordinates and one saved image each.
Both cached image channels keep their exact original program targets.
The original strip-coordinate comparison and image readback compose at consumers. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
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
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace RefinedEntry

variable {extra : Nat}

/-- One actual new outer point keeps its original child cache, same prepared packet bank and original retained image.

The supplied spatial refinement is an actual retained value. Its saved
child pair is looked up once; the original packet reading is transported
at the right local endpoint. Its SAME inverse cache and one paired image
are retained without constructing another strip coordinate.
-/
@[expose] public def OuterPoint (polygon : Polygon path)
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement extra)
    (entry : RefinedEntry polygon extra saved) : Type 2 :=
  (actual : {points : {value : ParameterChord overlaps path.sampling.stage //
      value.interval = entry.interval} // points = entry.points spatial}) ×
  (prepared : {value : Preparation polygon entry.parent.index entry.right entry.bounds.2.1 //
    value = entry.prepareRight actual.val}) ×
  {realized : Preparation.StripCoordinate.Realization overlaps.cap.neighborhoods
    (faces.holes[hole.val]'hole.isLt).index
    (prepared.val.readings.overlap (row polygon entry.parent.index)).input
    (fun stage => overlaps.cap.parameter_inside
      (prepared.val.readings.cap_inside (row polygon entry.parent.index) stage)) //
    realized.1 = prepared.val.coordinate}

/-- Retain the same original new-node inverse cache and materialize its paired image once.

The actual child packet already contains its original cap coordinate.
The supplied new node, complete packet bank and actual Progressive value
are reused; no second strip input, inverse or point program is produced.
-/
public def prepareOuterPoint (polygon : Polygon path)
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement extra)
    (entry : RefinedEntry polygon extra saved) : OuterPoint polygon spatial entry :=
  let actual := entry.points spatial
  let prepared := entry.prepareRight actual
  let coordinate := prepared.coordinate
  let image := coordinate.image
  ⟨⟨actual, rfl⟩, ⟨prepared, rfl⟩, ⟨⟨coordinate, image, rfl⟩, rfl⟩⟩

namespace OuterPoint

variable {polygon : Polygon path}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      subdivision polygon index)).reverse}}
  {spatial : path.SpatialRefinement extra}
  {entry : RefinedEntry polygon extra saved}

/-- Read the same saved child point pair selected from the actual shared spatial refinement. -/
@[expose] public def actual (point : OuterPoint polygon spatial entry) :
    {value : ParameterChord overlaps path.sampling.stage // value.interval = entry.interval} :=
  point.1.val

/-- The saved point pair is exactly the original lookup in the supplied retained spatial block. -/
public theorem actual_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) : point.actual = entry.points spatial := point.1.property

/-- Read the same original BoundaryCurve preparation on the old parent frame. -/
@[expose] public def prepared (point : OuterPoint polygon spatial entry) :
    Preparation polygon entry.parent.index entry.right entry.bounds.2.1 := point.2.1.val

/-- The saved preparation uses precisely the same actual retained right-node packet bank. -/
public theorem prepared_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) :
    point.prepared = entry.prepareRight point.actual := point.2.1.property

/-- Read the same original cap inverse cache retained at the actual new node. -/
public def coordinate (point : OuterPoint polygon spatial entry) :
    Progressive overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (point.prepared.readings.overlap (row polygon entry.parent.index)).input
      (fun stage => overlaps.cap.parameter_inside
        (point.prepared.readings.cap_inside (row polygon entry.parent.index) stage)) :=
  point.2.2.val.1

/-- The retained original inverse is precisely the supplied prepared packet's cache. -/
public theorem coordinate_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) :
    point.coordinate = point.prepared.coordinate := by
  exact point.2.2.property

/-- Read the same materialized paired image without repeating the original image operation. -/
public def image (point : OuterPoint polygon spatial entry) : CoherentNamed × CoherentNamed := point.2.2.val.2.val

/-- The retained paired image belongs to the same actual original packet coordinate. -/
public theorem image_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) :
    point.image = point.prepared.coordinate.image := by
  have original : point.image = point.coordinate.image := point.2.2.val.2.property
  exact original.trans (congrArg (fun coordinate => coordinate.image) point.coordinate_eq)

/-- The retained outer preparation reads exactly the transported same actual child packet bank. -/
public theorem readings_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) :
    point.prepared.readings = point.actual.val.2.readingsAt (entry.points_right point.actual)
      (parameter_inside polygon entry.parent.index entry.bounds.2.1) :=
  (congrArg Preparation.readings point.prepared_eq).trans (entry.prepareRight_readings_eq point.actual)

/-- The retained outer preparation reads the identical signed point program from the actual saved child cache. -/
public theorem value_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {extra : Nat}
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved}
    (point : OuterPoint polygon spatial entry) :
    (point.prepared.readings.samples (row polygon entry.parent.index)).value =
      (point.actual.val.2.readings.samples (row polygon entry.parent.index)).value :=
  (congrArg (fun readings => (readings.samples (row polygon entry.parent.index)).value)
    point.readings_eq).trans
      (point.actual.val.2.readingsAt_value (entry.points_right point.actual)
        (parameter_inside polygon entry.parent.index entry.bounds.2.1) _)

/-- The exact paired-image comparison for actual retained newly introduced outer vertices. -/
@[expose] public def PacketImages (polygon : Polygon path) : Type 2 :=
  ∀ {extra : Nat} {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    {spatial : path.SpatialRefinement extra}
    {entry : RefinedEntry polygon extra saved} (point : OuterPoint polygon spatial entry),
    NamedEquivalent point.image.1.name
      (Named.exact
        ((boundary.occurrence (cycle.source (row polygon entry.parent.index)).position).point
          point.actual.val.2.endpoint.parameter)) ×
    NamedEquivalent point.image.2.name
      (point.actual.val.2.readings.samples (row polygon entry.parent.index)).value.name

/-- Both saved outer image channels compare to the exact signed affine point and identical original point program.

The x target uses the actual retained child's right packet parameter.
The y target is that SAME actual node bank's samples.value program,
without replacing it by a finite rational observation.
-/
public def packet_images (polygon : Polygon path) : PacketImages polygon := by
  intro extra saved spatial entry point
  let original := point.prepared.packet_images
  have parameter := entry.points_right point.actual
  have base := congrArg (fun time => Named.exact
    ((boundary.occurrence (cycle.source (row polygon entry.parent.index)).position).point time))
      parameter.symm
  exact ⟨original.1.transport (congrArg (fun image => image.1.name) point.image_eq).symm base,
    original.2.transport (congrArg (fun image => image.2.name) point.image_eq).symm
      (congrArg (fun value => value.name) point.value_eq)⟩

end OuterPoint

end RefinedEntry

namespace OuterSubdivision

variable {extra : Nat}

/-- Actual newly introduced outer coordinates retain the exact original indexed entries in their original signed order.

Only the final native child is excluded from each original parent, since
its right endpoint is already the old outer target. Every remaining
entry keeps its cached parent, interval, inverse and local-time readings.
-/
@[expose] public def NewOuterPoints (polygon : Polygon path)
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (indexed : OuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra) : Type 2 :=
  {values : List ((entry : RefinedEntry polygon extra saved) ×
    RefinedEntry.OuterPoint polygon spatial entry) //
    values.map (fun value => value.1) = indexed.2.val.filter
      (fun entry => decide (entry.index.val + 1 < entry.parent.count))}

/-- Retain each genuinely new outer node coordinate and materialize its paired image once from the same cached entries.

The original retained entry list supplies the entire traversal. Filtering
only removes the old final endpoints; the same surviving entry values
supply the same original packet coordinate and one new saved image each.
No local time, parent arithmetic, interval bank, inverse or packet is rebuilt.
-/
public def prepareNewOuterPoints (polygon : Polygon path)
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (indexed : OuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra) : NewOuterPoints polygon indexed spatial :=
  let actual := indexed.2.val.filter (fun entry => decide (entry.index.val + 1 < entry.parent.count))
  let make := fun entry : RefinedEntry polygon extra saved =>
    (⟨entry, RefinedEntry.prepareOuterPoint polygon spatial entry⟩ :
      (entry : RefinedEntry polygon extra saved) × RefinedEntry.OuterPoint polygon spatial entry)
  let points := actual.map make
  ⟨points, by
    have read : ∀ entries : List (RefinedEntry polygon extra saved),
        (entries.map make).map (fun value => value.1) = entries := by
      intro entries
      induction entries with
      | nil => rfl
      | cons entry remaining previous => exact congrArg (List.cons entry) previous
    exact read actual⟩

end OuterSubdivision

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
