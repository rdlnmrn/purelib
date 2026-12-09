module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.OuterFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Data.Vector.Dependent
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord

/-! # Materialized branch queries on the native outer fan's directed clock word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank

open AnnularQuery (OuterFanPoint prepareOuterFan)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

section
variable {depth : Nat}
  (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
  {Family : Subdivision.Endpoint → Type u}
  (start : Unit → Family Subdivision.Endpoint.first) (finish : Unit → Family Subdivision.Endpoint.last)
  (interior : (position : Fin word.val.length) → Family (word.get position))

/-- Choose either saved endpoint, or use the original interior callback at the selected word position. -/
@[inline] private def chooseOuterWordEndpoint (position : Fin word.val.length) : Family (word.get position) :=
  if initial : position = word.first then
    cast (congrArg Family ((congrArg word.get initial).trans word.get_first).symm) (start ())
  else if terminal : position = word.last then
    cast (congrArg Family ((congrArg word.get terminal).trans word.get_last).symm) (finish ())
  else
    interior position

/-- Transport over an endpoint identity preserves any dependent scalar readback at that endpoint. -/
private theorem outerWordEndpoint_read_cast {Result : Type v} {first last : Subdivision.Endpoint}
    (read : (point : Subdivision.Endpoint) → Family point → Result) (same : first = last) (input : Family first) :
    read last (cast (congrArg Family same) input) = read first input := by
  cases same
  rfl

/-- Choosing the initial position reads the saved start value. -/
private theorem chooseOuterWordEndpoint_first {Result : Type v}
    (read : (point : Subdivision.Endpoint) → Family point → Result) :
    read (word.get word.first) (chooseOuterWordEndpoint word start finish interior word.first) =
      read Subdivision.Endpoint.first (start ()) := by
  rw [chooseOuterWordEndpoint, dite_eq_left rfl]
  exact outerWordEndpoint_read_cast read word.get_first.symm (start ())

/-- Choosing the terminal position reads the saved finish value. -/
private theorem chooseOuterWordEndpoint_last {Result : Type v}
    (read : (point : Subdivision.Endpoint) → Family point → Result) :
    read (word.get word.last) (chooseOuterWordEndpoint word start finish interior word.last) =
      read Subdivision.Endpoint.last (finish ()) := by
  have different : Subdivision.Endpoint.first ≠ Subdivision.Endpoint.last := by
    intro equal
    exact (show (0 : Rational) ≠ 1 by decide) (congrArg Subdivision.Endpoint.parameter equal)
  have differentPositions := (word.first_ne_last different).symm
  rw [chooseOuterWordEndpoint, dite_eq_right differentPositions, dite_eq_left rfl]
  exact outerWordEndpoint_read_cast read word.get_last.symm (finish ())

/-- Materialize the original candidate at every bounded position of the same word. -/
@[inline] private def saveOuterWord : DependentVector (fun i : Fin word.val.length => Family (word.get i)) :=
  DependentVector.ofFn (chooseOuterWordEndpoint word start finish interior)

/-- Read the original endpoints of the materialized word by the same scalar observation. -/
private theorem saveOuterWord_endpoints {Result : Type v}
    (read : (point : Subdivision.Endpoint) → Family point → Result) :
    let saved := saveOuterWord word start finish interior
    read (word.get word.first) (saved.get word.first) = read Subdivision.Endpoint.first (start ()) ∧
      read (word.get word.last) (saved.get word.last) = read Subdivision.Endpoint.last (finish ()) := by
  intro saved
  let choose := chooseOuterWordEndpoint word start finish interior
  have first := congrArg (read (word.get word.first)) (DependentVector.ofFn_get choose word.first)
  have last := congrArg (read (word.get word.last)) (DependentVector.ofFn_get choose word.last)
  exact ⟨first.trans (chooseOuterWordEndpoint_first word start finish interior read),
    last.trans (chooseOuterWordEndpoint_last word start finish interior read)⟩

end

/-- Equal endpoint samples yield equal evaluated differences. -/
private theorem evaluated_increment_of_endpoints (evaluate : Canonical → Canonical)
    {firstPoint lastPoint firstCorner lastCorner : Canonical}
    (endpoints : firstPoint = firstCorner ∧ lastPoint = lastCorner) :
    evaluate lastCorner - evaluate firstCorner = evaluate lastPoint - evaluate firstPoint :=
  congrArg₂ (fun finish start : Canonical => evaluate finish - evaluate start)
    endpoints.2.symm endpoints.1.symm

attribute [local irreducible]
  PreparedCapAt.triangles PreparedCapAt.indexed
  PreparedCapAt.interior PreparedCapAt.annularIndex
  FaceQuery CornerBank chartParameter

set_option cleanup.letToHave false in
/-- Closed callable signature for `prepareOuterFanWord`. -/
@[expose] public def PrepareOuterFanWord : Type _ :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells} {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {depth : Nat}
    (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last),
    CornerBank G cap →
    ∀ (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
      (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1),
      DependentVector (fun i : Fin word.val.length =>
        OuterFanPoint G cap index fan (word.get i).parameter (word.get i).inside zero)

set_option cleanup.letToHave false in
/-- Materialize the original cap queries in directed word order, keeping both native endpoint queries. -/
public def prepareOuterFanWord : PrepareOuterFanWord :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap {_} word bank index fan zero =>
    saveOuterWord word
      (Family := fun point => OuterFanPoint G cap index fan point.parameter point.inside zero)
      (fun _ => outerFanStart G cap bank index fan Subdivision.Endpoint.first.inside zero)
      (fun _ => outerFanFinish G cap bank index fan Subdivision.Endpoint.last.inside zero)
      (fun i => prepareOuterFan G cap index fan (word.get i).parameter (word.get i).inside zero)

set_option cleanup.letToHave false in
/-- Closed statement that the two original word endpoints read the same parameters as the saved cap corners. -/
@[expose] public def prepareOuterFanWord_endpointsStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells} {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {depth : Nat}
    (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) (stage : Nat),
    let points := prepareOuterFanWord G cap word bank index fan zero
    let face := cap.annularIndex index fan.castSucc
    (points.get word.first).2.2.input.sample stage =
      chartParameter G cap (queries G cap bank face 0) stage ∧
    (points.get word.last).2.2.input.sample stage =
      chartParameter G cap (queries G cap bank face 1) stage

set_option cleanup.letToHave false in
/-- The two original word endpoints read the same parameters as the saved cap corners at the supplied stage. -/
public theorem prepareOuterFanWord_endpoints : prepareOuterFanWord_endpointsStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap {_} word bank index fan zero stage =>
    let family (endpoint : Subdivision.Endpoint) :=
      OuterFanPoint G cap index fan endpoint.parameter endpoint.inside zero
    let read (endpoint : Subdivision.Endpoint) (query : family endpoint) :=
      query.2.2.input.sample stage
    let start (_ : Unit) := outerFanStart G cap bank index fan Subdivision.Endpoint.first.inside zero
    let finish (_ : Unit) := outerFanFinish G cap bank index fan Subdivision.Endpoint.last.inside zero
    let interior (i : Fin word.val.length) : family (word.get i) :=
      prepareOuterFan G cap index fan (word.get i).parameter (word.get i).inside zero
    have selected := saveOuterWord_endpoints word (Family := family) start finish interior read
    ⟨selected.1.trans (outerFanStart_sample G cap bank index fan Subdivision.Endpoint.first.inside zero stage),
      selected.2.trans (outerFanFinish_sample G cap bank index fan Subdivision.Endpoint.last.inside zero stage)⟩

attribute [local irreducible] prepareOuterFanWord

set_option cleanup.letToHave false in
/-- Closed statement that the evaluated directed word has the same increment as its saved start and finish corners. -/
@[expose] public def prepareOuterFanWord_evaluated_incrementStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells} {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {depth : Nat}
    (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (evaluate : Canonical → Canonical) (stage : Nat),
    let points := prepareOuterFanWord G cap word bank index fan zero
    let face := cap.annularIndex index fan.castSucc
    evaluate (chartParameter G cap (queries G cap bank face 1) stage) -
      evaluate (chartParameter G cap (queries G cap bank face 0) stage) =
    evaluate ((points.get word.last).2.2.input.sample stage) -
      evaluate ((points.get word.first).2.2.input.sample stage)

set_option cleanup.letToHave false in
/-- The evaluated directed word has the same increment as its original saved start and finish corners. -/
public theorem prepareOuterFanWord_evaluated_increment :
    prepareOuterFanWord_evaluated_incrementStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap {_} word bank index fan zero evaluate stage =>
    evaluated_increment_of_endpoints evaluate
      (prepareOuterFanWord_endpoints G cap word bank index fan zero stage)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
