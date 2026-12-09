module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
public import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
public import Purelib.Data.Fin.Family
public import Purelib.Topology.Surface.Sewing.VertexSewing.Identification
public import Purelib.Topology.Polygon.Stokes.Map
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region

/-! Consecutive finite vertex indices retain their original uniformly
refined cell and bounded local index. Cached original root programs and
coordinate readbacks certify every subsequent vertex identification. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.VertexSewing
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Polygon

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

/-- An original ordinary face and one of that same cell's original bounded lifted vertices. -/
@[expose] def LocalVertex (refined : Refinement cells chosenDepth) : Type :=
  (face : Fin faces.regulars.length) × Fin (refined.mesh face).vertices.count

/-- The original cell vertex counts, their retained total and every same prepared root-program cache.

The refinement remains the nominal parent. Consecutive indices use the
stored original family sizes; each root-program vector is indexed by its
same original cell vertex bank and retains exact original readback laws.
-/
@[expose] def VertexBank (refined : Refinement cells chosenDepth) : Type 2 :=
  (sizes : {sizes : Data.Vector Nat faces.regulars.length //
    ∀ face, sizes face = (refined.mesh face).vertices.count}) ×
  (_total : {total : Nat // total = Fin.Family.total faces.regulars.length
    (fun index => if below : index < faces.regulars.length then sizes.val ⟨index, below⟩ else 0)}) ×
    DependentVector fun face => Region.Budget.Vertices.Values (refined.mesh face).vertices

namespace VertexBank

variable {refined : Refinement cells chosenDepth}

/-- Read the same retained original cell-size table on its natural indices, with zero outside the original range. -/
@[expose] def sizes (vertices : VertexBank refined) (index : Nat) : Nat :=
  if below : index < faces.regulars.length then vertices.1.val ⟨index, below⟩ else 0

/-- Every bounded size-table read is the original same cell vertex count. -/
theorem sizes_eq (vertices : VertexBank refined) (face : Fin faces.regulars.length) :
    vertices.sizes face.val = (refined.mesh face).vertices.count := by
  unfold sizes
  rewrite [dite_eq_left face.isLt]
  exact vertices.1.property face

/-- Read the stored complete vertex count without summing its family sizes again. -/
@[expose] def count (vertices : VertexBank refined) : Nat := vertices.2.1.val

/-- The retained complete count is the exact consecutive total of the same stored original family sizes. -/
theorem count_eq (vertices : VertexBank refined) :
    vertices.count = Fin.Family.total faces.regulars.length vertices.sizes := vertices.2.1.property

/-- Materialize the original vertex counts and root-program vectors once from the same retained cell meshes. -/
def ofRefinement (refined : Refinement cells chosenDepth) (ambient : Box)
    (ambient_eq : ambient = bank.ambient) :
    VertexBank refined :=
  let sizes := Data.Vector.Basic.vectorOfFn fun face => (refined.mesh face).vertices.count
  let retained : {sizes : Data.Vector Nat faces.regulars.length //
      ∀ face, sizes face = (refined.mesh face).vertices.count} :=
    ⟨sizes, Data.Vector.Basic.vectorOfFn_apply _⟩
  let count := Fin.Family.total faces.regulars.length
    (fun index => if below : index < faces.regulars.length then sizes ⟨index, below⟩ else 0)
  let atAmbient := fun (cell : ClearGrid.Cell curve.polynomial ambient)
    (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
    (budget : Region.Budget cell clearance degree) (firstFloor commonFloor : Nat)
    (mesh : Region.Budget.Mesh (budget.withDepthFloor firstFloor |>.withDepthFloor commonFloor)) =>
      Region.Budget.Vertices.Values.ofVertices mesh.vertices
  let prepare := Eq.ndrec
    (motive := fun ambient => ∀ (cell : ClearGrid.Cell curve.polynomial ambient)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
      (budget : Region.Budget cell clearance degree) (firstFloor commonFloor : Nat)
      (mesh : Region.Budget.Mesh (budget.withDepthFloor firstFloor |>.withDepthFloor commonFloor)),
      Region.Budget.Vertices.Values mesh.vertices)
    atAmbient ambient_eq
  let values := DependentVector.ofFn fun face =>
    let original := cells.get face
    prepare (faces.regularAt face).cell (faces.regularAt face).clearance original.budget
      original.comparison.floor chosenDepth (refined.mesh face)
  ⟨retained, ⟨count, rfl⟩, values⟩

/-- Transport a stored family coordinate to its identical original cell vertex bound. -/
@[expose] def toOriginal (vertices : VertexBank refined)
    (original : Fin.Family.Coordinate faces.regulars.length vertices.sizes) : LocalVertex refined :=
  ⟨original.1, Fin.cast (vertices.sizes_eq original.1) original.2⟩

/-- Decode a common bounded vertex into its original face and that same cell's original bounded vertex. -/
@[expose] def decode (vertices : VertexBank refined) (index : Fin vertices.count) : LocalVertex refined :=
  vertices.toOriginal (Fin.Family.decode faces.regulars.length vertices.sizes (Fin.cast vertices.count_eq index))

/-- Embed one original bounded cell vertex in the same complete consecutive vertex bank. -/
@[expose] def encode (vertices : VertexBank refined) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) : Fin vertices.count :=
  Fin.cast vertices.count_eq.symm (Fin.Family.encode faces.regulars.length vertices.sizes
    ⟨face, Fin.cast (vertices.sizes_eq face).symm index⟩)

/-- An original vertex embedding decodes to the identical original face and bounded local vertex. -/
theorem decode_encode (vertices : VertexBank refined) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) :
    vertices.decode (vertices.encode face index) = ⟨face, index⟩ := by
  have restored :
      Fin.cast vertices.count_eq
      (Fin.cast vertices.count_eq.symm (Fin.Family.encode faces.regulars.length vertices.sizes
        ⟨face, Fin.cast (vertices.sizes_eq face).symm index⟩)) =
      Fin.Family.encode faces.regulars.length vertices.sizes
        ⟨face, Fin.cast (vertices.sizes_eq face).symm index⟩ := Fin.ext rfl
  exact congrArg vertices.toOriginal
    ((congrArg (Fin.Family.decode faces.regulars.length vertices.sizes) restored).trans
      (Fin.Family.decode_encode faces.regulars.length vertices.sizes
        ⟨face, Fin.cast (vertices.sizes_eq face).symm index⟩))

/-- Read the exact original coordinate of one original bounded local vertex. -/
@[expose] def coordinateAt (_vertices : VertexBank refined) (original : LocalVertex refined) :
    Gaussian.Basic.Canonical := (refined.mesh original.1).vertices.coordinate original.2

/-- Read the original exact coordinate of a common bounded vertex through its retained cell and local index. -/
@[expose] def coordinate (vertices : VertexBank refined) (index : Fin vertices.count) : Gaussian.Basic.Canonical :=
  vertices.coordinateAt (vertices.decode index)

/-- An embedded original vertex retains its identical exact coordinate. -/
theorem coordinate_encode (vertices : VertexBank refined) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) :
    vertices.coordinate (vertices.encode face index) = (refined.mesh face).vertices.coordinate index :=
  congrArg vertices.coordinateAt (vertices.decode_encode face index)

/-- Read the same cached original root program of one original bounded local vertex. -/
@[expose] def valueAt (vertices : VertexBank refined) (original : LocalVertex refined) : CoherentNamed :=
  (vertices.2.2.get original.1).get original.2

/-- Read the same cached original prepared root program of a common bounded vertex. -/
@[expose] def value (vertices : VertexBank refined) (index : Fin vertices.count) : CoherentNamed :=
  vertices.valueAt (vertices.decode index)

/-- The original prepared fibre at a common vertex certifies its same nonzero polynomial value. -/
theorem nonzero (vertices : VertexBank refined) (index : Fin vertices.count) :
    curve.polynomial.eval (vertices.coordinate index) ≠ 0 :=
  (refined.mesh (vertices.decode index).1).vertices.nonzero (vertices.decode index).2

/-- Read the original power-root occurrence belonging to the common vertex's retained face and local sheet index. -/
@[expose] def occurrence (vertices : VertexBank refined) (index : Fin vertices.count) :
    RootIsolation.Power.Occurrence (curve.polynomial.eval (vertices.coordinate index)) degree :=
  let original := vertices.decode index
  (refined.mesh original.1).vertices.occurrence original.2

/-- The common bank's actual cached vertex value is its original retained occurrence's complete root program. -/
theorem value_eq_occurrence (vertices : VertexBank refined) (index : Fin vertices.count) :
    vertices.value index = (vertices.occurrence index).value (vertices.nonzero index) :=
  ((vertices.2.2.get (vertices.decode index).1).get_eq (vertices.decode index).2).trans
    ((refined.mesh (vertices.decode index).1).vertices.value_eq_occurrence (vertices.decode index).2)

/-- Read the actual base-coordinate area of a triangle on the same common vertex bank. -/
@[expose] def triangleArea (vertices : VertexBank refined) (triangle : Stokes.OrientedTriangle vertices.count) :
    Rat.Fraction.Rational :=
  coordinateTriangleArea (vertices.coordinate triangle.first)
    (vertices.coordinate triangle.second) (vertices.coordinate triangle.third)

/-- An embedded original vertex retains its actual original prepared root program. -/
theorem value_encode (vertices : VertexBank refined) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) :
    vertices.value (vertices.encode face index) = (refined.mesh face).vertices.value index :=
  (congrArg vertices.valueAt (vertices.decode_encode face index)).trans ((vertices.2.2.get face).get_eq index)

/-- Exact coordinate agreement and actual whole-root-program agreement of two original common-bank vertices. -/
@[expose] def Agreement (vertices : VertexBank refined) (first last : Fin vertices.count) : Type :=
  PSigma fun _same : vertices.coordinate first = vertices.coordinate last =>
    NamedEquivalent (vertices.value first).name (vertices.value last).name

namespace Agreement

variable {vertices : VertexBank refined}

/-- An original vertex agrees with its own exact coordinate and retained root program. -/
def refl (index : Fin vertices.count) : vertices.Agreement index index :=
  ⟨rfl, NamedEquivalent.refl _⟩

/-- Reverse both original coordinate and root-program comparisons. -/
def symm {first last : Fin vertices.count} (agreement : vertices.Agreement first last) :
    vertices.Agreement last first := ⟨agreement.1.symm, agreement.2.symm⟩

/-- Compose the actual two retained coordinate and root-program comparisons through their same middle vertex. -/
def trans {first middle last : Fin vertices.count} (left : vertices.Agreement first middle)
    (right : vertices.Agreement middle last) : vertices.Agreement first last :=
  ⟨left.1.trans right.1, left.2.trans right.2⟩

end Agreement

/-- Construct a common-bank agreement from the original two cell vertices and their actual comparisons. -/
def compare (vertices : VertexBank refined) (firstFace lastFace : Fin faces.regulars.length)
    (first : Fin (refined.mesh firstFace).vertices.count) (last : Fin (refined.mesh lastFace).vertices.count)
    (same : (refined.mesh firstFace).vertices.coordinate first = (refined.mesh lastFace).vertices.coordinate last)
    (equivalent : NamedEquivalent ((refined.mesh firstFace).vertices.value first).name
      ((refined.mesh lastFace).vertices.value last).name) :
    vertices.Agreement (vertices.encode firstFace first) (vertices.encode lastFace last) :=
  ⟨(vertices.coordinate_encode firstFace first).trans
      (same.trans (vertices.coordinate_encode lastFace last).symm),
    Eq.ndrec (motive := fun source => NamedEquivalent source
      (vertices.value (vertices.encode lastFace last)).name)
      (Eq.ndrec (motive := fun target => NamedEquivalent
        ((refined.mesh firstFace).vertices.value first).name target) equivalent
        (congrArg CoherentNamed.name (vertices.value_encode lastFace last)).symm)
      (congrArg CoherentNamed.name (vertices.value_encode firstFace first)).symm⟩

/-- A common identification state preserves the exact original coordinate of every vertex. -/
theorem coordinate_preserved (vertices : VertexBank refined)
    (state : VertexSewing.Identification.State vertices.Agreement) (index : Fin vertices.count) :
    vertices.coordinate index = vertices.coordinate (state.target index) := (state.agreement index).1

/-- A common identification state retains the actual original root-program comparison at every mapped vertex. -/
def value_preserved (vertices : VertexBank refined)
    (state : VertexSewing.Identification.State vertices.Agreement) (index : Fin vertices.count) :
    NamedEquivalent (vertices.value index).name (vertices.value (state.target index)).name :=
  (state.agreement index).2

/-- Semantically certified vertex identification is injective within every same original cell bank.

Equal mapped vertices compose their retained original agreements. Exact
coordinate readback and the same complete frame's root-program distinction
then recover the original bounded cell vertices.
-/
theorem cell_injective (vertices : VertexBank refined)
    (state : VertexSewing.Identification.State vertices.Agreement) (face : Fin faces.regulars.length) :
    Function.Injective (fun index => state.target (vertices.encode face index)) := by
  intro first last same
  change state.target (vertices.encode face first) = state.target (vertices.encode face last) at same
  have firstAgreement := Eq.ndrec
    (motive := fun target => vertices.Agreement (vertices.encode face first) target)
    (state.agreement (vertices.encode face first)) same
  have lastAgreement := state.agreement (vertices.encode face last)
  have compared := Agreement.trans firstAgreement (Agreement.symm lastAgreement)
  have coordinates := (vertices.coordinate_encode face first).symm.trans
    (compared.1.trans (vertices.coordinate_encode face last))
  have firstValue := congrArg CoherentNamed.name (vertices.value_encode face first)
  have lastValue := congrArg CoherentNamed.name (vertices.value_encode face last)
  have equivalent := Eq.ndrec (motive := fun source => NamedEquivalent source
      ((refined.mesh face).vertices.value last).name)
    (Eq.ndrec (motive := fun target => NamedEquivalent
      (vertices.value (vertices.encode face first)).name target) compared.2 lastValue) firstValue
  exact (refined.mesh face).vertices.value_distinguish first last coordinates equivalent

/-- Identify the same original grid sheet at two original local corners with identical base coordinates.

Both local labels come from the original retained corner classifications.
Their whole-program comparison passes through the same cached global grid
root, including when the two cells meet only at this corner.
-/
def cornerPair (vertices : VertexBank refined) (first last : refined.Corner) (same : first.point = last.point)
    (sheet : Fin degree.value) : Identification.Pair vertices.Agreement :=
  ⟨⟨vertices.encode first.face (first.index sheet), vertices.encode last.face (last.index sheet)⟩,
    vertices.compare first.face last.face (first.index sheet) (last.index sheet)
      ((first.index_coordinate sheet).trans (same.trans (last.index_coordinate sheet).symm))
      (first.index_compare last same sheet)⟩

/-- Materialize all common original-corner identifications from the same retained corner and sheet labels.

The finite corner spine is computed once. Equal-coordinate pairs read the
original cached classifications, and each actual sheet pair is retained
once in the resulting spine. No frame selection or root comparison runs.
-/
def cornerPairs (vertices : VertexBank refined) : List (Identification.Pair vertices.Agreement) :=
  let corners := refined.corners
  corners.flatMap fun first => corners.flatMap fun last =>
    if same : first.point = last.point then List.ofFn fun sheet => vertices.cornerPair first last same sheet
    else []

/-- Every common original-corner pair occurs in the same materialized corner-identification spine. -/
theorem cornerPair_mem (vertices : VertexBank refined) (first last : refined.Corner) (same : first.point = last.point)
    (sheet : Fin degree.value) : vertices.cornerPair first last same sheet ∈ vertices.cornerPairs := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨first, corner_mem first, ?_⟩
  apply Flatten.mem_flatMap.mpr
  refine ⟨last, corner_mem last, ?_⟩
  rewrite [dite_eq_left same]
  exact OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩

/-- The same retained vertex map identifies every shared original corner at each original global sheet label. -/
@[expose] def CornersIdentified (vertices : VertexBank refined)
    (state : Identification.State vertices.Agreement) : Prop :=
  ∀ first last : refined.Corner, first.point = last.point → ∀ sheet : Fin degree.value,
    state.target (vertices.encode first.face (first.index sheet)) =
      state.target (vertices.encode last.face (last.index sheet))

end VertexBank

namespace Exteriors.Sewing

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}

/-- The original first source and opposite target, with their same cached whole-program and coordinate agreement. -/
def sourcePair (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) : Identification.Pair vertices.Agreement :=
  let candidate := sewing.candidateAt index
  let seam := sewing.get index
  let first := (seam.first.1.indexedEdge seam.first.2.val sheet).start
  let last := (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish
  ⟨⟨vertices.encode candidate.first.face first, vertices.encode candidate.last.face last⟩,
    vertices.compare candidate.first.face candidate.last.face first last
      (seam.source_coordinate sheet) (seam.source_equivalent sheet)⟩

/-- The original first target and opposite source, with their same cached whole-program and coordinate agreement. -/
def targetPair (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) : Identification.Pair vertices.Agreement :=
  let candidate := sewing.candidateAt index
  let seam := sewing.get index
  let first := (seam.first.1.indexedEdge seam.first.2.val sheet).finish
  let last := (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start
  ⟨⟨vertices.encode candidate.first.face first, vertices.encode candidate.last.face last⟩,
    vertices.compare candidate.first.face candidate.last.face first last
      (seam.target_coordinate sheet) (seam.target_equivalent sheet)⟩

/-- Materialize all original seam endpoints and shared original corners in the same complete identification spine. -/
def vertexPairs (sewing : exteriors.Sewing) (vertices : VertexBank refined) :
    List (Identification.Pair vertices.Agreement) :=
  ((List.ofFn fun index : Fin sewing.candidates.length => index).flatMap fun index =>
    (List.ofFn fun sheet : Fin degree.value => sheet).flatMap fun sheet =>
      [sewing.sourcePair vertices index sheet, sewing.targetPair vertices index sheet]) ++ vertices.cornerPairs

/-- Every original seam source identification occurs in the same complete computed endpoint spine. -/
theorem sourcePair_mem (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) :
    sewing.sourcePair vertices index sheet ∈ sewing.vertexPairs vertices :=
  Membership.mem_append.mpr (Or.inl
    (Flatten.mem_flatMap.mpr ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩,
      Flatten.mem_flatMap.mpr ⟨sheet, OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩, List.mem_cons_self⟩⟩))

/-- Every original seam target identification occurs in that same complete computed endpoint spine. -/
theorem targetPair_mem (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) :
    sewing.targetPair vertices index sheet ∈ sewing.vertexPairs vertices :=
  Membership.mem_append.mpr (Or.inl
    (Flatten.mem_flatMap.mpr ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩,
      Flatten.mem_flatMap.mpr
        ⟨sheet, OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))

/-- Every shared original-corner pair is retained alongside the original seam endpoints. -/
theorem cornerPair_mem (sewing : exteriors.Sewing) (vertices : VertexBank refined) (first last : refined.Corner)
    (same : first.point = last.point) (sheet : Fin degree.value) :
    vertices.cornerPair first last same sheet ∈ sewing.vertexPairs vertices :=
  Membership.mem_append.mpr (Or.inr (vertices.cornerPair_mem first last same sheet))

/-- A common materialized vertex map retaining all original agreements and every original seam identification.

Both endpoints of every original sheet seam have equal mapped images.
Every shared original cell corner also has the same image at its original
global sheet label, including cells with no common side.
The state retains the exact coordinate and whole-root-program witness from
each original vertex to its actual representative in the same finite bank.
-/
@[expose] def Vertices (sewing : exteriors.Sewing) (vertices : VertexBank refined) : Type 1 :=
  {state : Identification.State vertices.Agreement //
    (∀ index sheet,
      state.target (sewing.sourcePair vertices index sheet).first =
        state.target (sewing.sourcePair vertices index sheet).last ∧
      state.target (sewing.targetPair vertices index sheet).first =
        state.target (sewing.targetPair vertices index sheet).last) ∧ vertices.CornersIdentified state}

/-- Construct all common vertex identifications from the same retained seam and original-corner comparisons.

The complete endpoint spine is materialized once before folding. Every
identification consumes its actual coordinate and root-program certificate;
the fold preserves previously identified endpoints and all original readings.
-/
def identifyVertices (sewing : exteriors.Sewing) (vertices : VertexBank refined) : sewing.Vertices vertices :=
  let pairs := sewing.vertexPairs vertices
  let initial := Identification.State.identity (VertexBank.Agreement.refl (vertices := vertices))
  let state := Identification.State.along VertexBank.Agreement.refl VertexBank.Agreement.symm
    VertexBank.Agreement.trans initial pairs
  ⟨state, (fun index sheet =>
    ⟨Identification.State.along_pair _ _ _ pairs initial _ (sewing.sourcePair_mem vertices index sheet),
      Identification.State.along_pair _ _ _ pairs initial _ (sewing.targetPair_mem vertices index sheet)⟩),
    fun first last same sheet =>
      Identification.State.along_pair _ _ _ pairs initial _ (sewing.cornerPair_mem vertices first last same sheet)⟩

namespace Vertices

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- Read the same actual final common-bank vertex map. -/
@[expose] def target (identified : sewing.Vertices vertices) (index : Fin vertices.count) : Fin vertices.count :=
  identified.val.target index

/-- Each original cell embeds injectively into the same final common vertex bank. -/
theorem cell_injective (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length) :
    Function.Injective (fun index => identified.target (vertices.encode face index)) :=
  vertices.cell_injective identified.val face

/-- The common map retains every original exact coordinate. -/
theorem coordinate_preserved (identified : sewing.Vertices vertices) (index : Fin vertices.count) :
    vertices.coordinate index = vertices.coordinate (identified.target index) :=
  vertices.coordinate_preserved identified.val index

/-- The common map retains the actual original whole-root-program comparison at every vertex. -/
def value_preserved (identified : sewing.Vertices vertices) (index : Fin vertices.count) :
    NamedEquivalent (vertices.value index).name (vertices.value (identified.target index)).name :=
  vertices.value_preserved identified.val index

/-- Embed the same original cell vertex through the stored common identification table. -/
@[expose] def cellMap (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) : Fin vertices.count :=
  identified.target (vertices.encode face index)

/-- Shared original cell corners have literally equal mapped vertices at every same original global sheet label. -/
theorem corner_eq (identified : sewing.Vertices vertices) (first last : refined.Corner)
    (same : first.point = last.point) (sheet : Fin degree.value) :
    identified.cellMap first.face (first.index sheet) = identified.cellMap last.face (last.index sheet) :=
  identified.property.2 first last same sheet

/-- Map a retained local coordinate and sheet through that original face's stored common vertex map. -/
@[expose] def pointMap (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates)
    (sheet : Fin degree.value) : Fin vertices.count :=
  identified.cellMap face ((refined.mesh face).vertices.index point member sheet)

/-- Equal original faces and coordinates give the same mapped local vertex at every identical local sheet. -/
theorem pointMap_congr (identified : sewing.Vertices vertices) {firstFace lastFace : Fin faces.regulars.length}
    (sameFace : firstFace = lastFace) {first last : Gaussian.Basic.Canonical} (samePoint : first = last)
    (firstMember : first ∈ (refined.mesh firstFace).vertices.coordinates)
    (lastMember : last ∈ (refined.mesh lastFace).vertices.coordinates) (sheet : Fin degree.value) :
    identified.pointMap firstFace first firstMember sheet = identified.pointMap lastFace last lastMember sheet := by
  cases sameFace
  exact congrArg (identified.cellMap firstFace)
    ((refined.mesh firstFace).vertices.index_same firstMember lastMember samePoint sheet)

/-- Every local source-sheet corner maps to the same common vertex as its constructed target-sheet transport.

The original source classification supplies a bounded preimage label.
Shared-corner identification at that same original grid label then gives
literal equality of the two mapped local vertices.
-/
theorem corner_transport (identified : sewing.Vertices vertices) (first last : refined.Corner)
    (same : first.point = last.point) (sheet : Fin degree.value) :
    identified.cellMap first.face ((refined.mesh first.face).vertices.index first.point first.member sheet) =
      identified.cellMap last.face ((refined.mesh last.face).vertices.index last.point last.member
        ((first.transport last same).forward sheet)) := by
  let matching := ((cells.get first.face).comparison.corners first.right first.top).matching
  let source := matching.backward sheet
  have restored : first.label source = sheet := matching.forward_backward sheet
  have shared := identified.corner_eq first last same source
  change identified.cellMap first.face
    ((refined.mesh first.face).vertices.index first.point first.member (first.label source)) =
      identified.cellMap last.face ((refined.mesh last.face).vertices.index last.point last.member
        (last.label source)) at shared
  rewrite [restored] at shared
  rewrite [first.transport_forward last same sheet]
  exact shared

/-- Every mapped original cell vertex retains its exact original base coordinate. -/
theorem cellMap_coordinate (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) :
    (refined.mesh face).vertices.coordinate index = vertices.coordinate (identified.cellMap face index) :=
  (vertices.coordinate_encode face index).symm.trans (identified.coordinate_preserved (vertices.encode face index))

/-- Every mapped original cell vertex retains its same complete root-program comparison in the common bank. -/
def cellMap_value (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).vertices.count) :
    NamedEquivalent ((refined.mesh face).vertices.value index).name
      (vertices.value (identified.cellMap face index)).name :=
  (identified.value_preserved (vertices.encode face index)).transport
    (congrArg CoherentNamed.name (vertices.value_encode face index)) rfl

/-- Map the same original signed exterior occurrence at its actual source sheet into the retained common vertex bank. -/
@[expose] def occurrenceEdge (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence)
    (sheet : Fin degree.value) : Stokes.OrientedEdge vertices.count :=
  VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
    (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet)

/-- Every mapped original occurrence edge retains its exact directed base-coordinate key. -/
theorem occurrenceEdge_coordinates (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence)
    (sheet : Fin degree.value) :
    (vertices.coordinate (identified.occurrenceEdge occurrence sheet).start,
      vertices.coordinate (identified.occurrenceEdge occurrence sheet).finish) = occurrence.key :=
  (Prod.ext (identified.cellMap_coordinate occurrence.face
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet).start).symm
    (identified.cellMap_coordinate occurrence.face
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet).finish).symm).trans
    (occurrence.entry.1.indexedEdge_coordinates occurrence.entry.2 sheet)

/-- Different original source sheets of one retained occurrence remain different actual common-bank vertices. -/
theorem occurrenceEdge_start_injective (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence) :
    Function.Injective (fun sheet => (identified.occurrenceEdge occurrence sheet).start) := by
  intro first last same
  have retained := identified.cell_injective occurrence.face same
  have labels := congrArg (refined.mesh occurrence.face).vertices.sheet retained
  exact (occurrence.entry.1.indexedEdge_sheets occurrence.entry.2 first).1.symm.trans
    (labels.trans (occurrence.entry.1.indexedEdge_sheets occurrence.entry.2 last).1)

/-- Materialize the same original cell triangulation on the common vertex bank, retaining its original incidence. -/
@[expose] def cellTriangulation (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length) :
    Stokes.Triangulation vertices.count (refined.mesh face).triangles.length :=
  (refined.mesh face).triangulation.map (identified.cellMap face)

/-- Every mapped cell triangle has exactly the base-coordinate area of its same original retained triangle. -/
theorem cellTriangle_area (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    vertices.triangleArea ((identified.cellTriangulation face).faces index) =
      (refined.mesh face).vertices.triangleArea ((refined.mesh face).triangulation.faces index) := by
  let triangle := (refined.mesh face).triangulation.faces index
  have mapped := (refined.mesh face).triangulation.map_faces (identified.cellMap face) index
  have first := (identified.cellMap_coordinate face triangle.first).symm
  have second := (identified.cellMap_coordinate face triangle.second).symm
  have third := (identified.cellMap_coordinate face triangle.third).symm
  exact (congrArg vertices.triangleArea mapped).trans
    ((congrArg (fun firstPoint => coordinateTriangleArea firstPoint
        (vertices.coordinate (identified.cellMap face triangle.second))
        (vertices.coordinate (identified.cellMap face triangle.third))) first).trans
      ((congrArg (fun secondPoint => coordinateTriangleArea
          ((refined.mesh face).vertices.coordinate triangle.first) secondPoint
          (vertices.coordinate (identified.cellMap face triangle.third))) second).trans
        (congrArg (fun thirdPoint => coordinateTriangleArea
          ((refined.mesh face).vertices.coordinate triangle.first)
          ((refined.mesh face).vertices.coordinate triangle.second) thirdPoint) third)))

/-- Every mapped original cell triangle retains its same strictly positive coordinate orientation. -/
theorem cellTriangle_positive (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    0 < vertices.triangleArea ((identified.cellTriangulation face).faces index) :=
  Eq.ndrec (motive := fun area => 0 < area) ((refined.mesh face).triangle_positive index)
    (identified.cellTriangle_area face index).symm

/-- Materialized same original cell triangulations on the actual common vertex bank, with their exact defining laws. -/
@[expose] def Meshes (identified : sewing.Vertices vertices) : Type 1 :=
  {meshes : DependentVector fun face =>
    Stokes.Triangulation vertices.count (refined.mesh face).triangles.length //
      ∀ face, meshes.get face = identified.cellTriangulation face}

namespace Meshes

variable {identified : sewing.Vertices vertices}

/-- Materialize each original mapped cell triangulation once from the same common vertex map. -/
def ofVertices (identified : sewing.Vertices vertices) : identified.Meshes :=
  ⟨DependentVector.ofFn identified.cellTriangulation, DependentVector.ofFn_get identified.cellTriangulation⟩

/-- Read the same stored mapped triangulation of an original bounded cell. -/
@[expose] def get (meshes : identified.Meshes) (face : Fin faces.regulars.length) := meshes.val.get face

/-- Every mapped triangulation read is the same original cell construction on that actual common map. -/
theorem get_eq (meshes : identified.Meshes) (face : Fin faces.regulars.length) :
    meshes.get face = identified.cellTriangulation face := meshes.property face

/-- Every stored mapped cell face has its same original strictly positive coordinate orientation. -/
theorem triangle_positive (meshes : identified.Meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    0 < vertices.triangleArea ((meshes.get face).faces index) :=
  Eq.ndrec (motive := fun mesh : Stokes.Triangulation vertices.count (refined.mesh face).triangles.length =>
    0 < vertices.triangleArea (mesh.faces index))
    (identified.cellTriangle_positive face index) (meshes.get_eq face).symm

end Meshes

/-- Every original retained seam has literally opposite edge images in the same final vertex bank.

Both maps use the same final table. Their endpoint equalities come from
the complete certified identification fold, preserving the original source
and target entries and the actual stored second starting sheet.
-/
theorem indexed_opposite (identified : sewing.Vertices vertices)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) :
    let candidate := sewing.candidateAt index
    let seam := sewing.get index
    VertexSewing.OrientedEdge.map (fun localIndex => identified.target
      (vertices.encode candidate.last.face localIndex))
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)) =
      (VertexSewing.OrientedEdge.map (fun localIndex => identified.target
        (vertices.encode candidate.first.face localIndex))
        (seam.first.1.indexedEdge seam.first.2.val sheet)).reverse := by
  have endpoints := identified.property.1 index sheet
  exact congrArg₂ Topology.Polygon.Stokes.OrientedEdge.mk endpoints.2.symm endpoints.1.symm

end Vertices

/-- Construct the original root-program bank and one simultaneous vertex map for every same retained cell seam. -/
def vertexBank (sewing : exteriors.Sewing) (ambient : Box)
    (ambient_eq : ambient = bank.ambient) :
    Sigma.{2, 1} fun vertices : VertexBank refined => sewing.Vertices vertices :=
  let vertices := VertexBank.ofRefinement refined ambient ambient_eq
  ⟨vertices, sewing.identifyVertices vertices⟩

end Exteriors.Sewing

end PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes

variable {degree : Nat.Positive.RootDegree}

open PuncturedFaces.CellMeshes (Refinement)
open PuncturedFaces.CellMeshes.Refinement (VertexBank Exteriors)

/-- The original retained seam inventory, common vertex bank, certified simultaneous map and mapped cell caches.

The original complete cell preparation remains the nominal parent. A
supplied actual refinement may raise its retained common depth; the default
is the same original saved refinement. Coordinate and root-program
comparisons remain in the map, and each mapped cell cache retains that
actual refinement's original faces and incidence.
-/
@[expose] def VertexPreparation (prepared : LiftedMeshes bank degree)
    (refinement : (depth : Nat) × Refinement prepared.cells depth :=
      ⟨prepared.cells.depth, prepared.refined⟩) : Type 2 :=
  (sewn : Sigma.{2, 2} fun exteriors : Exteriors refinement.2 => exteriors.Sewing) ×
  (vertices : VertexBank refinement.2) ×
  (identified : sewn.2.Vertices vertices) × identified.Meshes

/-- Construct all ordinary-cell seams, common vertex identifications and original mapped triangulations internally.

The same retained preparation supplies every source cell and ambient
cache. The optional refinement is an actual saved row bank at its retained
depth; the default keeps the original saved rows. Its original exterior,
seam, vertex and mapped-face operations run once in order, with no cell,
path, polygon or collar reconstruction. No sewing or injectivity
certificate is requested from the caller.
-/
def prepareVertices (prepared : LiftedMeshes bank degree)
    (refinement : (depth : Nat) × Refinement prepared.cells depth :=
      ⟨prepared.cells.depth, prepared.refined⟩) : prepared.VertexPreparation refinement :=
  let sewn := refinement.2.sewAll prepared.ambient prepared.ambient_eq
  let common := sewn.2.vertexBank prepared.ambient prepared.ambient_eq
  let vertices := common.1
  let identified := common.2
  let meshes := Exteriors.Sewing.Vertices.Meshes.ofVertices identified
  ⟨sewn, vertices, identified, meshes⟩

namespace VertexPreparation

variable {prepared : LiftedMeshes bank degree}
  {refinement : (depth : Nat) × Refinement prepared.cells depth}

/-- Read the same retained complete ordinary-cell exterior and seam inventory. -/
@[expose] def sewn (realized : prepared.VertexPreparation refinement) :
    Sigma.{2, 2} fun exteriors : Exteriors refinement.2 => exteriors.Sewing :=
  realized.1

/-- Read the same retained common vertex-count and original root-program bank. -/
@[expose] def vertices (realized : prepared.VertexPreparation refinement) :
    VertexBank refinement.2 :=
  realized.2.1

/-- Read the same actual certified simultaneous vertex map. -/
@[expose] def identified (realized : prepared.VertexPreparation refinement) :
    realized.sewn.2.Vertices realized.vertices :=
  realized.2.2.1

/-- Read the same cached original cell triangulations mapped into that common bank. -/
@[expose] def meshes (realized : prepared.VertexPreparation refinement) :
    realized.identified.Meshes :=
  realized.2.2.2

end VertexPreparation

end LiftedMeshes

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
