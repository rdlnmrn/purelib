module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Components
public import Purelib.Curves.Superelliptic.Topology.Profile
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
public import Purelib.Topology.BranchedCover.Ramified.Monodromy
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Multiplication
import Purelib.Tactic.QuotientFreeOmega

/-!
# Polygon cells with the actual saved infinity components

Finite branch vertices remain the original polynomial's bounded labels.
Every infinity vertex is an actual saved return-component occurrence.
The same loop permutation determines lower edges, while the materialized
component positions certify the closing endpoint of every lower face.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Components

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Data.Vector
open Purelib.Topology.BranchedCover
open Purelib.Topology.Chain

variable {sheets : Nat} {curve : Curve sheets}

/-- Original finite branch labels together with actual saved infinity-component occurrences. -/
abbrev Vertex (prepared : Components curve) :=
  Sum (Fin curve.polynomial.natDegree) (Fin prepared.components.length)

/-- Read the original cached component occurrence containing one retained unit-root label. -/
@[expose] def componentOf (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (sheet : Fin sheets) : Fin prepared.components.length := (positions.get sheet).1

/-- Read the original finite branch vertex or the saved component above infinity. -/
@[expose] def vertexAbove (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (base : Fin (curve.polynomial.natDegree + 1)) (sheet : Fin sheets) : prepared.Vertex :=
  Fin.cases (Sum.inr (prepared.componentOf positions sheet)) (fun branch => Sum.inl branch) base

/-- The same saved component is preserved by the degree-th power of the original loop permutation. -/
theorem componentOf_power (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (sheet : Fin sheets) :
    prepared.componentOf positions
      ((Bijection.power prepared.loop.phase.permutation curve.polynomial.natDegree).forward sheet) =
      prepared.componentOf positions sheet := by
  let last := (Bijection.power prepared.loop.phase.permutation curve.polynomial.natDegree).forward sheet
  have returned : prepared.action.forward last = sheet :=
    (congrArg (fun action : Bijection sheets sheets => action.forward last) prepared.action_eq).trans
      ((Bijection.power_reverse_forward prepared.loop.phase.permutation curve.polynomial.natDegree last).trans
        ((Bijection.power prepared.loop.phase.permutation curve.polynomial.natDegree).backward_forward sheet))
  exact (positions.component_forward last).symm.trans
    (congrArg (prepared.componentOf positions) returned)

/-- Lower edge sheets are the original successive powers of the same retained loop permutation. -/
@[expose] def lowerBijection (prepared : Components curve) (base : Fin (curve.polynomial.natDegree + 1)) :
    Bijection sheets sheets := Ramified.Polygon.cyclicLower prepared.loop.phase.permutation base

/-- The original lower-edge bijections materialized once with their exact power readbacks. -/
abbrev LowerBijections (prepared : Components curve) :=
  DependentVector (fun base : Fin (curve.polynomial.natDegree + 1) =>
    {matching : Bijection sheets sheets // matching = prepared.lowerBijection base})

/-- Materialize the original lower-edge powers before any face-boundary queries. -/
def prepareLowerBijections (prepared : Components curve) : prepared.LowerBijections :=
  DependentVector.ofFn (fun base => ⟨prepared.lowerBijection base, rfl⟩)

/-- Read the same retained lower-edge bijection without recomputing its power. -/
@[expose] def LowerBijections.get {prepared : Components curve}
    (lowers : prepared.LowerBijections) (base : Fin (curve.polynomial.natDegree + 1)) :
    Bijection sheets sheets := (DependentVector.get lowers base).val

/-- A retained lower-edge bijection is exactly the original power at that base. -/
theorem LowerBijections.get_eq {prepared : Components curve}
    (lowers : prepared.LowerBijections) (base : Fin (curve.polynomial.natDegree + 1)) :
    lowers.get base = prepared.lowerBijection base := (DependentVector.get lowers base).property

/-- The initial endpoint retains its original base and cached infinity component. -/
@[expose] def edgeStart (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) : prepared.Vertex :=
  prepared.vertexAbove positions edge.base edge.sheet

/-- The final endpoint retains its actual successor base and cached infinity component. -/
@[expose] def edgeFinish (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) : prepared.Vertex :=
  prepared.vertexAbove positions (Successor.cyclicSuccessor (Nat.zero_lt_succ _) edge.base) edge.sheet

/-- Two labels over the same base agree when their saved components agree at infinity. -/
private theorem vertexAbove_eq (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (base : Fin (curve.polynomial.natDegree + 1)) (first last : Fin sheets)
    (atInfinity : base = 0 → prepared.componentOf positions first = prepared.componentOf positions last) :
    prepared.vertexAbove positions base first = prepared.vertexAbove positions base last := by
  refine Fin.cases_induction
    (motive := fun base : Fin (curve.polynomial.natDegree + 1) =>
      (base = 0 → prepared.componentOf positions first = prepared.componentOf positions last) →
        prepared.vertexAbove positions base first = prepared.vertexAbove positions base last)
    (fun same => congrArg Sum.inr (same rfl)) (fun _ _ => rfl) base atInfinity

/-- Attach the actual lifted hemisphere using the same original edge sheets and saved infinity components. -/
def faceAttachment (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections)
    (face : Attachment.Face sheets) :
    Attachment.CyclicAttachment sheets (curve.polynomial.natDegree + 1) prepared.Vertex
      (prepared.edgeStart positions) (prepared.edgeFinish positions) where
  basePositive := Nat.zero_lt_succ _
  edgeAt := fun base => ⟨base, Ramified.Polygon.faceSheet lowers.get face base⟩
  followsBase := fun _ => rfl
  continuous := by
    intro base
    cases face with
    | mk hemisphere sheet =>
        cases hemisphere with
        | upper => rfl
        | lower =>
            let next := Successor.cyclicSuccessor (Nat.zero_lt_succ _) base
            apply prepared.vertexAbove_eq positions next
              ((lowers.get base).forward sheet) ((lowers.get next).forward sheet)
            intro closing
            have lastBase : base = Fin.last curve.polynomial.natDegree :=
              (Successor.bijection (Nat.zero_lt_succ _)).forward_injective
                (closing.trans (Successor.cyclicSuccessor_last (Nat.zero_lt_succ _)).symm)
            have firstRead := congrArg (fun base => prepared.componentOf positions
              ((lowers.get base).forward sheet)) lastBase
            have lastRead := congrArg (fun base => prepared.componentOf positions
              ((lowers.get base).forward sheet)) closing
            have atLast : prepared.componentOf positions
                ((lowers.get (Fin.last curve.polynomial.natDegree)).forward sheet) =
                prepared.componentOf positions sheet :=
              (congrArg (fun matching : Bijection sheets sheets =>
                prepared.componentOf positions (matching.forward sheet)) (lowers.get_eq _)).trans
                  (prepared.componentOf_power positions sheet)
            have atFirst : prepared.componentOf positions ((lowers.get 0).forward sheet) =
                prepared.componentOf positions sheet :=
              congrArg (fun matching : Bijection sheets sheets =>
                prepared.componentOf positions (matching.forward sheet)) (lowers.get_eq 0)
            exact firstRead.trans (atLast.trans (atFirst.symm.trans lastRead.symm))

/-- Read the original lifted edge at the retained base position of a hemisphere boundary. -/
theorem faceAttachment_edgeAt (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    (prepared.faceAttachment positions lowers face).edgeAt base =
      ⟨base, Ramified.Polygon.faceSheet lowers.get face base⟩ := by rfl

/-- Enumerate the actual finite branch and infinity vertices, original lifted edges and exact hemisphere boundaries. -/
def cellComplex (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) :
    Attachment.CellComplex sheets (curve.polynomial.natDegree + 1) prepared.Vertex
      (prepared.edgeStart positions) (prepared.edgeFinish positions) where
  vertices := (List.ofFn fun branch : Fin curve.polynomial.natDegree => Sum.inl branch) ++
    (List.ofFn fun component : Fin prepared.components.length => Sum.inr component)
  edges := Attachment.liftedEdges sheets (curve.polynomial.natDegree + 1)
  faces := Attachment.liftedFaces sheets
  faceBoundary := prepared.faceAttachment positions lowers

/-- The actual cell enumeration has one vertex per finite branch and one per saved infinity component. -/
theorem cellComplex_vertexCount (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) :
    (prepared.cellComplex positions lowers).vertices.length =
      curve.polynomial.natDegree + curve.ramificationDivisor :=
  (Append.length_append _ _).trans
    ((congrArg₂ Nat.add OfFn.Basic.length_ofFn OfFn.Basic.length_ofFn).trans
      (congrArg (curve.polynomial.natDegree + ·) prepared.components_length))

/-- Every original base edge retains all of its original sheet labels in the cell enumeration. -/
theorem cellComplex_edgeCount (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) :
    (prepared.cellComplex positions lowers).edges.length = (curve.polynomial.natDegree + 1) * sheets :=
  Attachment.liftedEdges_length _ _

/-- Both original hemispheres retain all sheet-labelled faces. -/
theorem cellComplex_faceCount (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) :
    (prepared.cellComplex positions lowers).faces.length = 2 * sheets := Attachment.liftedFaces_length _

/-- Every actual cyclic attaching word has zero integral vertex boundary. -/
theorem face_boundary_zero (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) (face : Attachment.Face sheets) (vertex : prepared.Vertex) :
    PathBoundary.wordBoundaryAt (prepared.edgeStart positions) (prepared.edgeFinish positions)
      ((prepared.cellComplex positions lowers).faceBoundary face).edges vertex = 0 :=
  PathBoundary.attachment_boundary_zero
    ((prepared.cellComplex positions lowers).faceBoundary face) vertex

/-- The original cached lower-edge link has the same scalar action as its specified power labels. -/
private theorem lowerLink_forward (prepared : Components curve) (lowers : prepared.LowerBijections)
    (base : Fin (curve.polynomial.natDegree + 1)) (sheet : Fin sheets) :
    (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) lowers.get base).forward sheet =
      (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) prepared.lowerBijection base).forward sheet := by
  let previous := Predecessor.cyclicPredecessor (Nat.zero_lt_succ curve.polynomial.natDegree) base
  exact (congrArg (fun matching : Bijection sheets sheets =>
    matching.forward ((lowers.get previous).backward sheet)) (lowers.get_eq base)).trans
      (congrArg (prepared.lowerBijection base).forward
        (congrArg (fun matching : Bijection sheets sheets => matching.backward sheet) (lowers.get_eq previous)))

/-- The local sheet range of a finite branch or an actual saved infinity-component occurrence. -/
@[expose] def linkSize (prepared : Components curve) : prepared.Vertex → Nat :=
  Sum.elim (fun _ => sheets) (fun component => (prepared.component component).2.labels.length)

/-- Read a local link flag as its same original sheet label. -/
@[expose] def linkLabel (prepared : Components curve) :
    (vertex : prepared.Vertex) → Fin (prepared.linkSize vertex) → Fin sheets :=
  Sum.rec (motive := fun vertex => Fin (prepared.linkSize vertex) → Fin sheets)
    (fun _ sheet => sheet) (fun component => (prepared.component component).2.get)

/-- Local link turns use the same cached lower edges or the same saved component's cyclic positions. -/
@[expose] def vertexLink (prepared : Components curve) (lowers : prepared.LowerBijections) :
    (vertex : prepared.Vertex) → Bijection (prepared.linkSize vertex) (prepared.linkSize vertex) :=
  Sum.rec (motive := fun vertex => Bijection (prepared.linkSize vertex) (prepared.linkSize vertex))
    (fun branch => Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) lowers.get branch.succ)
    (fun component => Successor.bijection (prepared.component component).2.labels_positive)

/-- Every finite branch link has the original single-loop action on its original sheet labels. -/
theorem finiteLink_forward (prepared : Components curve) (lowers : prepared.LowerBijections)
    (branch : Fin curve.polynomial.natDegree) (sheet : Fin sheets) :
    (prepared.vertexLink lowers (.inl branch)).forward sheet = prepared.loop.phase.permutation.forward sheet :=
  (prepared.lowerLink_forward lowers branch.succ sheet).trans
    (Ramified.Polygon.cyclic_vertexLink_succ (Nat.zero_lt_succ _) prepared.loop.phase.permutation branch sheet)

/-- The original lower-edge turn at infinity is exactly the same stored reverse-degree action. -/
private theorem closingLink_forward (prepared : Components curve) (lowers : prepared.LowerBijections)
    (sheet : Fin sheets) :
    (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) lowers.get 0).forward sheet =
      prepared.action.forward sheet :=
  (prepared.lowerLink_forward lowers 0 sheet).trans
    ((Ramified.Polygon.cyclic_vertexLink_zero (Nat.zero_lt_succ _) prepared.loop.phase.permutation sheet).trans
      (congrArg (fun matching : Bijection sheets sheets => matching.forward sheet) prepared.action_eq).symm)

/-- Every local infinity turn reads the actual same closing lower-edge action on its original label. -/
theorem infinityLink_forward (prepared : Components curve) (lowers : prepared.LowerBijections)
    (component : Fin prepared.components.length) (position : Fin (prepared.component component).2.labels.length) :
    prepared.linkLabel (.inr component) ((prepared.vertexLink lowers (.inr component)).forward position) =
      (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) lowers.get 0).forward
        (prepared.linkLabel (.inr component) position) :=
  (prepared.component_successor component position).symm.trans (prepared.closingLink_forward lowers _).symm

/-- Every local infinity flag belongs to that same actual cached infinity vertex. -/
theorem infinityLink_vertex (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (component : Fin prepared.components.length) (position : Fin (prepared.component component).2.labels.length) :
    prepared.vertexAbove positions 0 (prepared.linkLabel (.inr component) position) = .inr component :=
  congrArg Sum.inr (positions.component_eq_of_mem ((prepared.component component).2.get position) component
    ((prepared.component component).2.get_mem position))

/-- Every original finite branch and actual infinity component has one connected combinatorial link.

Finite branches use the original single-loop permutation. Each infinity
component uses its own original nonempty first-return word, including
length-one components; no coprimality assumption on the original degree is needed.
-/
theorem vertexLink_isSingleCycle (prepared : Components curve) (lowers : prepared.LowerBijections)
    (vertex : prepared.Vertex) : Bijection.IsSingleCycle (prepared.vertexLink lowers vertex) := by
  cases vertex with
  | inl branch =>
      have cycle := curve.powerMonodromy_isSingleCycle.of_same
        (Bijection.same_symm prepared.loop.phase.permutation_agrees)
      exact cycle.of_same (fun sheet => (prepared.finiteLink_forward lowers branch sheet).symm)
  | inr component => exact Successor.bijection_isSingleCycle (prepared.component component).2.labels_positive

/-- The actual retained cell counts have the Euler balance of the original corrected profile genus.

This is a count of these enumerated cells and their exact attachments.
It does not assert geometric coverage or that their vertex links form a surface.
-/
theorem cellComplex_euler_balance (prepared : Components curve)
    (positions : prepared.decomposition.Positions) (lowers : prepared.LowerBijections) :
    (prepared.cellComplex positions lowers).vertices.length +
      (prepared.cellComplex positions lowers).faces.length + 2 * curve.genusCertificate.genus =
      (prepared.cellComplex positions lowers).edges.length + 2 := by
  rewrite [prepared.cellComplex_vertexCount positions lowers,
    prepared.cellComplex_faceCount positions lowers, prepared.cellComplex_edgeCount positions lowers]
  have twice := curve.twice_genus_add_ramification
  have divisorPositive := curve.ramificationDivisor_pos
  have productBalance := Purelib.Data.Nat.Multiplication.pred_product_add
    (show 0 < sheets by have bound := curve.sheetsAtLeastTwo; omega0) curve.degreePositive
  have edgeProduct : (curve.polynomial.natDegree + 1) * sheets = sheets * curve.polynomial.natDegree + sheets :=
    (Nat.succ_mul _ _).trans (congrArg (· + sheets) (Nat.mul_comm _ _))
  clear prepared positions lowers
  omega0

end Purelib.Curves.Superelliptic.Charts.Infinity.Components

namespace Purelib.Curves.Superelliptic

open Charts.Infinity
open Purelib.Topology.BranchedCover

set_option genInjectivity false in
/-- The original components, cached label positions and lower powers, and materialized polygon cells.

The cell complex is retained alongside its exact construction identity
and original finite enumerations.
-/
structure Curve.CellPreparation {sheets : Nat} (curve : Curve sheets) where
  /-- Original saved infinity components retained by the cell preparation. -/
  components : Components curve
  /-- Materialized label lookup in those original component orbits. -/
  positions : components.decomposition.Positions
  /-- Materialized original lower-edge powers retained before face queries. -/
  lowers : components.LowerBijections
  /-- Stored polygon cell complex, without rebuilding its finite enumerations. -/
  complex : Attachment.CellComplex sheets (curve.polynomial.natDegree + 1) components.Vertex
    (components.edgeStart positions) (components.edgeFinish positions)
  /-- Exact construction identity of the retained complex from its original inputs. -/
  complex_eq : complex = components.cellComplex positions lowers

/-- Prepare the original components, lookup, lower powers and actual polygon cells once from the curve alone. -/
def Curve.prepareCells {sheets : Nat} (curve : Curve sheets) : curve.CellPreparation :=
  let components := Components.ofCurve curve
  let positions := components.decomposition.preparePositions
  let lowers := components.prepareLowerBijections
  let complex := components.cellComplex positions lowers
  ⟨components, positions, lowers, complex, rfl⟩

namespace Curve.CellPreparation

variable {sheets : Nat} {curve : Curve sheets}

/-- The retained face spine is the complete original enumeration of both sheet-labelled hemispheres. -/
theorem faces_eq (prepared : curve.CellPreparation) :
    prepared.complex.faces = Attachment.liftedFaces sheets :=
  congrArg (fun complex => complex.faces) prepared.complex_eq

/-- Every saved face reads its original lifted edge through the retained lower-sheet bijection. -/
theorem faceBoundary_edgeAt (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    (prepared.complex.faceBoundary face).edgeAt base =
      ⟨base, Ramified.Polygon.faceSheet prepared.lowers.get face base⟩ :=
  (congrArg (fun complex => (complex.faceBoundary face).edgeAt base) prepared.complex_eq).trans
    (prepared.components.faceAttachment_edgeAt prepared.positions prepared.lowers face base)

/-- The same stored cell complex satisfies the original corrected profile's Euler count. -/
theorem euler_balance (prepared : curve.CellPreparation) :
    prepared.complex.vertices.length + prepared.complex.faces.length + 2 * curve.genusCertificate.genus =
      prepared.complex.edges.length + 2 := by
  rewrite [prepared.complex_eq]
  exact prepared.components.cellComplex_euler_balance prepared.positions prepared.lowers

end Curve.CellPreparation

end Purelib.Curves.Superelliptic
