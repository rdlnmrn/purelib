module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.SourceTerm
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.ErrorTerm
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBoundsSourceTerm.Observation
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBoundsErrorTerm.Evaluations

open Purelib.Approximation

open Purelib.Roots.Continuation

/-!
# The paid error of the exact original annular outer contact
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Roots
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open CellMeshes.Refinement
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

/-- Transport a corner-sum norm bound when two face-value tables agree on the cap edge's face. -/
private theorem normSq_add_le_of_face_eq {faceCount : Nat} {edge : SourceEdge faceCount}
    {left right : Fin faceCount → PrimitiveValues 3} {host : Canonical} {bound : Fraction.Rational}
    (same : left edge.source = right edge.source)
    (paid : normSq (edge.increment right + host) ≤ bound) :
    normSq (edge.increment left + host) ≤ bound :=
  (congrArg (fun face : PrimitiveValues 3 => normSq ((face edge.last - face edge.first) + host))
    same).trans_le paid

set_option cleanup.letToHave false in
/-- Closed statement that the signed cap and host increments obey the paid pullback error at a sample stage. -/
@[expose] public def outer_leaf_corner_error_atStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {fineMeshes : fineIdentified.Meshes} {blockCount : Nat}
    {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {coordinates : CellMeshes.Refinement.Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current ordinarySeed : Nat}
    {models : Coordinates.LeafModels coordinates sources current ordinarySeed}
    {tolerance : Fraction.Rational}
    {paid : Coordinates.LeafRefinements
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    (primitives : Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineMeshes)
    (queries : FaceQuery.CornerQueries G cap),
    sources.depth ≤ cells.depth + common →
    ∀ (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
      (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
      (sampleStage pointStage : Nat),
      centerStage ≤ pointStage →
      normSq (outerLeafCornerSum G cap index fan primitives assembly
        (FaceQuery.cornerValuesAt G cap primitive queries sampleStage)) ≤
        outerLeafCornerPullbackError G cap index fan model primitive primitives queries zeroUnit oneUnit
          sampleStage pointStage

set_option cleanup.letToHave false in
/-- Bound the original signed cap and ordinary host increments at an independent sample stage.

The actual stationary cap samples are read from the saved annular
queries, and the paid ordinary primitive reads its original host endpoints.
-/
public theorem outer_leaf_corner_error_at : outer_leaf_corner_error_atStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _fineMeshes
    _blockCount _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows
    _centerStage model primitive _coordinates _savedPolynomial _constants _ceiling _sources _current _ordinarySeed
    _models _tolerance _paid primitives assembly queries ordered zeroUnit oneUnit sampleStage pointStage later
  exact (congrArg normSq
    (outer_leaf_corner_sum_at G cap index fan model primitive primitives assembly queries
      zeroUnit oneUnit sampleStage)).trans_le
    (outer_leaf_corner_evaluations_error G cap index fan model primitive primitives queries ordered
      zeroUnit oneUnit sampleStage pointStage later)

set_option cleanup.letToHave false in
/-- Closed statement that the signed cap and host increments obey the paid pullback error at the model stage. -/
@[expose] public def outer_leaf_corner_error_at_model_stageStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {fineMeshes : fineIdentified.Meshes} {blockCount : Nat}
    {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {coordinates : CellMeshes.Refinement.Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current ordinarySeed : Nat}
    {models : Coordinates.LeafModels coordinates sources current ordinarySeed}
    {tolerance : Fraction.Rational}
    {paid : Coordinates.LeafRefinements
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    (primitives : Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineMeshes)
    (queries : FaceQuery.CornerQueries G cap),
    sources.depth ≤ cells.depth + common →
    ∀ (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
      (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
      (pointStage : Nat),
      centerStage ≤ pointStage →
      normSq (outerLeafCornerSum G cap index fan primitives assembly
        (FaceQuery.cornerValues G cap primitive queries)) ≤
        outerLeafCornerPullbackError G cap index fan model primitive primitives queries zeroUnit oneUnit
          centerStage pointStage

set_option cleanup.letToHave false in
/-- Bound the original signed cap and host increments at the primitive's model stage. -/
public theorem outer_leaf_corner_error_at_model_stage : outer_leaf_corner_error_at_model_stageStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _fineMeshes
    _blockCount _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows
    centerStage model primitive _coordinates _savedPolynomial _constants _ceiling _sources _current _ordinarySeed
    _models _tolerance _paid primitives assembly queries ordered zeroUnit oneUnit pointStage later
  exact normSq_add_le_of_face_eq
    (edge := ⟨cap.annularIndex index fan.castSucc, 0, 1⟩)
    (FaceQuery.cornerValues_at_model_stage G cap primitive queries (cap.annularIndex index fan.castSucc))
    (outer_leaf_corner_error_at G cap index fan model primitive primitives assembly queries
      ordered zeroUnit oneUnit centerStage pointStage later)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
