module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries.BoundaryWord
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Tactic.Ring

/-!
# Original inner filling boundary points at zero strip fibres

One original filling face list and one selected boundary owner are retained
before a parameter query. Each query prepares its actual stored side once,
then transports that same branch point to the original inner-edge reading.
The saved zero strip fibre compares to both of its original image channels.
This boundary attachment does not assert exclusion of positive strip fibres
from the filling.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.InnerFilling

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

/-- The original filling boundary contains the opposite of each retained inner collar edge. -/
private theorem boundary_edge_member {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (clearance : InnerClearance polygon collar) (prepared : InnerQueries polygon collar clearance)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (index : Fin polygon.joinedReadings.length) :
    (⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩ :
      Stokes.OrientedEdge polygon.joinedReadings.length) ∈ filled.val.1.val.boundary := by
  let positive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let edge : Stokes.OrientedEdge polygon.joinedReadings.length :=
    ⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩
  have wordSame : values = prepared.word polygon collar clearance :=
    word_eq.trans (prepared.word_eq polygon collar clearance).symm
  obtain ⟨selected, selectedSource, selectedTarget⟩ :=
    InnerQueries.reversed_edge_occurs polygon collar clearance prepared index
  have source := (congrArg
    (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) => word selected)
    wordSame).trans selectedSource
  have target := (congrArg
    (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      word (Successor.cyclicSuccessor positive selected)) wordSame).trans selectedTarget
  have reading : (⟨values selected, values (Successor.cyclicSuccessor positive selected)⟩ :
      Stokes.OrientedEdge polygon.joinedReadings.length) = edge :=
    congrArg₂ (fun first last : Fin polygon.joinedReadings.length =>
      (⟨first, last⟩ : Stokes.OrientedEdge polygon.joinedReadings.length)) source target
  have table : edge ∈ List.ofFn (fun position : Fin (collar.count - 3 + 3) =>
      (⟨values position, values (Successor.cyclicSuccessor positive position)⟩ :
        Stokes.OrientedEdge polygon.joinedReadings.length)) :=
    OfFn.Basic.mem_ofFn.mpr ⟨selected, reading⟩
  have wordMember : edge ∈ Stokes.VertexWord.boundary values :=
    Eq.mpr (congrArg (fun edges : List (Stokes.OrientedEdge polygon.joinedReadings.length) => edge ∈ edges)
      (Stokes.VertexWord.boundary_eq_ofFn positive values)) table
  exact Eq.mpr (congrArg (fun edges : List (Stokes.OrientedEdge polygon.joinedReadings.length) => edge ∈ edges)
    filled.val.1.property.1) wordMember

/-- The same original face list and one original selected owner of an opposite inner boundary edge.

The list has its exact original face-table identity. The selected owner
keeps its original bounded position and two corner indices, with the
actual side readback of the same finite lookup. No boundary point or
branch coordinate is prepared by this retained tuple.
-/
@[expose] public def BoundaryPreparation {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (index : Fin polygon.joinedReadings.length) : Type :=
  (triangles : {table : List (Stokes.OrientedTriangle polygon.joinedReadings.length) //
    table = List.ofFn filled.val.1.val.faces}) ×
  {owner : TriangleEdgeOwner triangles.val
      (⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩ :
        Stokes.OrientedEdge polygon.joinedReadings.length) //
    (triangles.val[owner.position.val]'owner.position.isLt).edge owner.first =
      ⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩}

/-- Materialize the original face list and select its original boundary host once. -/
private def prepare_boundary {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (clearance : InnerClearance polygon collar) (prepared : InnerQueries polygon collar clearance)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (index : Fin polygon.joinedReadings.length) : BoundaryPreparation polygon collar filled index :=
  let mesh := filled.val.1.val
  let triangles := List.ofFn mesh.faces
  let edge : Stokes.OrientedEdge polygon.joinedReadings.length :=
    ⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩
  have member := boundary_edge_member polygon collar clearance prepared values word_eq filled index
  have occurrence : edge ∈ triangles.flatMap Stokes.OrientedTriangle.boundary :=
    (Stokes.EdgeReordering.mem_iff mesh.incidence edge).mpr (Membership.mem_append.mpr (.inl member))
  let owner := TriangleEdgeOwner.find edge triangles occurrence
  ⟨⟨triangles, rfl⟩, ⟨owner, TriangleEdgeOwner.find_edge edge triangles occurrence⟩⟩

/-- Retain the actual final collar's original filling boundary host before its point queries.

The original final query family supplies opposite boundary membership
internally. Only the same retained filling face table is materialized;
its original executable edge-owner lookup runs once and is returned as
actual data, independently of every later point parameter.
-/
public def prepareBoundary (G : SeparatedBalancedPreparation cycle overlaps requested)
    (values : Data.Vector (Fin G.polygon.joinedReadings.length)
      (G.result.1.val.count - 3 + 3))
    (word_eq : values = innerWord G.polygon G.result.1.val)
    (filled : InnerFilling G.polygon G.result.1.val values)
    (index : Fin G.polygon.joinedReadings.length) :
    BoundaryPreparation G.polygon G.result.1.val filled index :=
  prepare_boundary G.polygon G.result.1.val G.result.2.1 G.result.2.2
    values word_eq filled index

namespace BoundaryPreparation

variable {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
  {filled : InnerFilling polygon collar values} {index : Fin polygon.joinedReadings.length}

/-- Read the same bounded face position saved by the original boundary-owner lookup. -/
public def face (prepared : BoundaryPreparation polygon collar filled index) : Fin (collar.count - 3 + 1) :=
  ⟨prepared.2.val.position.val, prepared.2.val.position.isLt.trans_eq
    ((congrArg List.length prepared.1.property).trans OfFn.Basic.length_ofFn)⟩

/-- The saved original face list reads the original retained mesh at that same bounded position. -/
public theorem face_read (prepared : BoundaryPreparation polygon collar filled index) :
    prepared.1.val[prepared.2.val.position.val]'prepared.2.val.position.isLt =
      filled.val.1.val.faces prepared.face := by
  have bound : prepared.face.val < (List.ofFn filled.val.1.val.faces).length :=
    prepared.face.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  exact (getElem_congr prepared.1.property (Eq.refl prepared.face.val) prepared.2.val.position.isLt).trans
    (OfFn.Basic.getElem_ofFn filled.val.1.val.faces prepared.face bound)

/-- The saved starting corner is the same original directed side of its original bounded face. -/
public theorem face_edge (prepared : BoundaryPreparation polygon collar filled index) :
    (filled.val.1.val.faces prepared.face).edge prepared.2.val.first =
      (⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩ :
        Stokes.OrientedEdge polygon.joinedReadings.length) :=
  (congrArg (fun triangle : Stokes.OrientedTriangle polygon.joinedReadings.length =>
    triangle.edge prepared.2.val.first) prepared.face_read).symm.trans prepared.2.property

/-- Complementary time on the selected opposite side reads the same original target collar's inner point.

Only the bounded edge readback, the original affine reversal and the
supplied identity of the same retained collar are transported. No whole
filling, coordinate bank or branch-point cache is rewritten.
-/
public theorem point_eq (prepared : BoundaryPreparation polygon collar filled index)
    (target : Collar polygon directions) (same : collar = target) (time : Fraction.Rational) :
    edgePoint polygon collar filled prepared.face prepared.2.val.first (1 - time) =
      innerPoint polygon target index time := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let evaluate (edge : Stokes.OrientedEdge polygon.joinedReadings.length) : Canonical :=
    Affine.line (collar.inner edge.start) (collar.inner edge.finish - collar.inner edge.start) (1 - time)
  have reading := edgePoint_eq polygon collar filled prepared.face prepared.2.val.first (1 - time)
  change edgePoint polygon collar filled prepared.face prepared.2.val.first (1 - time) =
    evaluate ((filled.val.1.val.faces prepared.face).edge prepared.2.val.first) at reading
  have original : evaluate (⟨next, index⟩ : Stokes.OrientedEdge polygon.joinedReadings.length) =
      innerPoint polygon collar index time :=
    (Affine.Segment.line_reverse (collar.inner index) (collar.inner next) time).trans
      (inner_point_eq polygon collar index time).symm
  exact reading.trans ((congrArg evaluate prepared.face_edge).trans
    (original.trans (congrArg
      (fun retained : Collar polygon directions => innerPoint polygon retained index time) same)))

end BoundaryPreparation

/-- One actual original filling-side preparation and its exact inner-point identity.

The single stored point retains its original public prepareEdge owner,
containment, inverse cache and complete image. Its scalar parameter identity
admits a transported point view without storing another copy of that cache.
-/
@[expose] public def BoundaryPoint {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) {index : Fin polygon.joinedReadings.length}
    (prepared : BoundaryPreparation polygon collar filled index) (target : Collar polygon directions)
    (time : Fraction.Rational) : Type 1 :=
  {_source : PSigma fun inside :
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        (edgePoint polygon collar filled prepared.face prepared.2.val.first (1 - time)) =>
      Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (edgePoint polygon collar filled prepared.face prepared.2.val.first (1 - time)) inside //
    edgePoint polygon collar filled prepared.face prepared.2.val.first (1 - time) =
      innerPoint polygon target index time}

/-- Prepare the same cached host's opposite side once and retain its scalar target-point identity. -/
private def prepare_boundary_point {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) {index : Fin polygon.joinedReadings.length}
    (prepared : BoundaryPreparation polygon collar filled index) (target : Collar polygon directions)
    (same : collar = target) (charted : ChartContains polygon collar)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    BoundaryPoint polygon collar filled prepared target time :=
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  let source := prepareEdge overlaps polygon collar filled charted prepared.face prepared.2.val.first
    (1 - time) complement
  ⟨source, prepared.point_eq target same time⟩

/-- Prepare one actual final filling-boundary point at the same original zero-fibre parameter.

The cached host supplies its face and side without another list or lookup.
The public final-collar chart certificate admits one prepareEdge call;
the original result-collar identity then transports only its scalar point.
-/
public def prepareBoundaryPoint (G : SeparatedBalancedPreparation cycle overlaps requested)
    {values : Data.Vector (Fin G.polygon.joinedReadings.length)
      (G.result.1.val.count - 3 + 3)}
    (filled : InnerFilling G.polygon G.result.1.val values)
    {index : Fin G.polygon.joinedReadings.length}
    (prepared : BoundaryPreparation G.polygon G.result.1.val filled index)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    BoundaryPoint G.polygon G.result.1.val filled prepared G.collar time :=
  prepare_boundary_point G.polygon G.result.1.val filled prepared G.collar
    G.result_collar G.result.1.property.2.2.2.1 time unit

namespace BoundaryPoint

variable {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
  {filled : InnerFilling polygon collar values} {index : Fin polygon.joinedReadings.length}
  {prepared : BoundaryPreparation polygon collar filled index} {target : Collar polygon directions}
  {time : Fraction.Rational}

/-- The same retained scalar identity admits the target inner point to the original branch box. -/
public theorem inside (retained : BoundaryPoint polygon collar filled prepared target time) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (innerPoint polygon target index time) :=
  Eq.mp (congrArg (fun point : Canonical =>
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains point) retained.property)
    retained.val.1

/-- Read the same original point cache at its scalar-identical target inner parameter. -/
public def point (retained : BoundaryPoint polygon collar filled prepared target time) :
    Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (innerPoint polygon target index time) retained.inside :=
  retained.val.2.transport (targetInside := retained.inside) retained.property

/-- Scalar point transport preserves both actual image programs of the single stored side preparation. -/
public theorem point_image (retained : BoundaryPoint polygon collar filled prepared target time) :
    retained.point.image = retained.val.2.image := by
  unfold point
  exact Cap.Point.transport_image retained.val.2 retained.property

/-- The same transported point coordinate reads the original stored filling-side image. -/
private theorem source_image (retained : BoundaryPoint polygon collar filled prepared target time) :
    retained.point.coordinate.image = retained.val.2.image :=
  (Cap.Point.image_eq retained.point).symm.trans retained.point_image

/-- Read two actual image comparisons at the original retained target point and preserve the source image.

The supplied comparison operation is applied once to the same transported
point coordinate. Its two original procedures are retained; only their
target names are transported through the original paired-image readback.
-/
private def image_comparisons (retained : BoundaryPoint polygon collar filled prepared target time)
    (image : CoherentNamed × CoherentNamed)
    (compare : {pointInside :
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
          (innerPoint polygon target index time)} →
      (point : Coordinate overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (innerPoint polygon target index time) pointInside) →
      NamedEquivalent image.1.name point.image.1.name ×
        NamedEquivalent image.2.name point.image.2.name) :
    NamedEquivalent image.1.name retained.val.2.image.1.name ×
      NamedEquivalent image.2.name retained.val.2.image.2.name := by
  let comparisons := compare retained.point.coordinate
  have imageRead := source_image retained
  have firstRead := congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) imageRead
  have secondRead := congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) imageRead
  exact ⟨comparisons.1.transport rfl firstRead, comparisons.2.transport rfl secondRead⟩

/-- The complete original filling-boundary comparison over a supplied saved strip family and its actual images.

The polygon, original source and target collars, strip type family and
saved image getter are actual parameters of this exact function view.
The remaining original word, face host, preparation and saved strip values
retain their original dependent indices and coordinate owners.
-/
@[expose] public def RetainedZeroImages {localPath : ParameterPath overlaps requested}
    (sourcePolygon : Polygon localPath) (sourceDirections : sourcePolygon.CornerDirections)
    (sourceCollar targetCollar : Collar sourcePolygon sourceDirections)
    (stripType : {sourceIndex : Fin sourcePolygon.joinedReadings.length} →
      {edgeTime : Fraction.Rational} → {edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1} →
      BoundaryCurve.Preparation sourcePolygon sourceIndex edgeTime edgeUnit → Type 1)
    (images : {sourceIndex : Fin sourcePolygon.joinedReadings.length} →
      {edgeTime : Fraction.Rational} → {edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1} →
      {reading : BoundaryCurve.Preparation sourcePolygon sourceIndex edgeTime edgeUnit} →
      stripType reading → CoherentNamed × CoherentNamed) : Type 2 :=
  ∀ {values : Data.Vector (Fin sourcePolygon.joinedReadings.length) (sourceCollar.count - 3 + 3)}
    {filled : InnerFilling sourcePolygon sourceCollar values}
    {index : Fin sourcePolygon.joinedReadings.length}
    {prepared : BoundaryPreparation sourcePolygon sourceCollar filled index}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {atTime : BoundaryCurve.Preparation sourcePolygon index time unit}
    (retained : BoundaryPoint sourcePolygon sourceCollar filled prepared targetCollar time)
    (strip : stripType atTime),
    NamedEquivalent (images strip).1.name retained.val.2.image.1.name ×
      NamedEquivalent (images strip).2.name retained.val.2.image.2.name

/-- The same supplied zero-strip comparison operation targets the single stored filling-side image.

The complete dependent comparison family is supplied as a value. It is
applied through the original image_comparisons exactly once, to the same
transported source coordinate. No strip, input, image pair or branch
coordinate is constructed by this function adapter.
-/
private def zero_images_of_family {localPath : ParameterPath overlaps requested}
    (sourcePolygon : Polygon localPath) (sourceDirections : sourcePolygon.CornerDirections)
    (sourceCollar targetCollar : Collar sourcePolygon sourceDirections)
    (stripType : {sourceIndex : Fin sourcePolygon.joinedReadings.length} →
      {edgeTime : Fraction.Rational} → {edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1} →
      BoundaryCurve.Preparation sourcePolygon sourceIndex edgeTime edgeUnit → Type 1)
    (images : {sourceIndex : Fin sourcePolygon.joinedReadings.length} →
      {edgeTime : Fraction.Rational} → {edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1} →
      {reading : BoundaryCurve.Preparation sourcePolygon sourceIndex edgeTime edgeUnit} →
      stripType reading → CoherentNamed × CoherentNamed)
    (compare : ∀ {sourceIndex : Fin sourcePolygon.joinedReadings.length}
      {edgeTime : Fraction.Rational} {edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1}
      {reading : BoundaryCurve.Preparation sourcePolygon sourceIndex edgeTime edgeUnit}
      (strip : stripType reading)
      {pointInside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        (innerPoint sourcePolygon targetCollar sourceIndex edgeTime)}
      (point : Coordinate overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (innerPoint sourcePolygon targetCollar sourceIndex edgeTime) pointInside),
      NamedEquivalent (images strip).1.name point.image.1.name ×
        NamedEquivalent (images strip).2.name point.image.2.name) :
    RetainedZeroImages sourcePolygon sourceDirections sourceCollar targetCollar stripType images := by
  intro values filled index prepared time unit atTime retained strip
  exact image_comparisons retained (images strip) (compare strip)

/-- Both saved zero-strip images compare to the single original filling-side image.

This exact complete function type preserves the original argument order,
modes, word and face indices, supplied strip realization and original
paired image names. The two collars are read once from their same saved G.
-/
@[expose] public def ZeroImages (G : SeparatedBalancedPreparation cycle overlaps requested) : Type 2 :=
  RetainedZeroImages (overlaps := overlaps) (requested := G.samplingPreparation.budget)
    G.polygon G.directions G.result.1.val G.collar
    (fun {index time unit} (atTime : BoundaryCurve.Preparation G.polygon index time unit) =>
      BoundaryCurve.Preparation.StripCoordinate (overlaps := overlaps) (requested := requested) G atTime 0)
    (fun {index time unit} {atTime : BoundaryCurve.Preparation G.polygon index time unit}
      (strip : BoundaryCurve.Preparation.StripCoordinate G atTime 0) =>
      BoundaryCurve.Preparation.StripCoordinate.image (overlaps := overlaps) (requested := requested)
        (G := G) (index := index) (time := time) (unit := unit) (prepared := atTime) (fibreTime := 0) strip)

/-- Both saved zero-fibre image programs compare to the original stored filling-side image.

Only G is bound before the generic complete-function adapter. The original
StripCoordinate image getter and zero_image operation consume the same
supplied strip and actual source coordinate. The original procedures,
comparison budgets and selected indices are unchanged by this adapter.
-/
public def zero_image (G : SeparatedBalancedPreparation cycle overlaps requested) : ZeroImages G :=
  zero_images_of_family (overlaps := overlaps) (requested := G.samplingPreparation.budget)
    G.polygon G.directions G.result.1.val G.collar
    (fun {index time unit} (atTime : BoundaryCurve.Preparation G.polygon index time unit) =>
      BoundaryCurve.Preparation.StripCoordinate (overlaps := overlaps) (requested := requested) G atTime 0)
    (fun {index time unit} {atTime : BoundaryCurve.Preparation G.polygon index time unit}
      (strip : BoundaryCurve.Preparation.StripCoordinate G atTime 0) =>
      BoundaryCurve.Preparation.StripCoordinate.image (overlaps := overlaps) (requested := requested)
        (G := G) (index := index) (time := time) (unit := unit) (prepared := atTime) (fibreTime := 0) strip)
    (fun {index time unit} {atTime : BoundaryCurve.Preparation G.polygon index time unit}
      (strip : BoundaryCurve.Preparation.StripCoordinate G atTime 0) {pointInside} point =>
      BoundaryCurve.Preparation.StripCoordinate.zero_image (overlaps := overlaps) (requested := requested)
        (G := G) (index := index) (time := time) (unit := unit) (prepared := atTime)
        strip (pointInside := pointInside) point)

end BoundaryPoint

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
