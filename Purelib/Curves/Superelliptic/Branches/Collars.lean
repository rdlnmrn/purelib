module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Faces
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Membership

/-!
# Retained collars for every original branch hole

The original finite hole bank supplies every boundary, return family and
unique packet. Each row retains that packet's actual overlap and automatic
collar preparation before the same original ordinary refinement consumes
their stored subdivision depths. The existing host lookup runs once per
original packet source, independently of its later dyadic intervals.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Framed (ChartDomains)
open PuncturedFaces
open CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices}

/-- Materialize the original dependent family using an actual retained dimension.

Only the complete callable's dimension is transported. Its entry family
and every resulting stored payload keep the original bounded indices.
-/
private def materialize {originalCount : Nat} (count : Nat) (same : count = originalCount)
    {family : Fin originalCount → Type u} (entries : (index : Fin originalCount) → family index) :
    DependentVector family :=
  let collect : (family : Fin count → Type u) →
      ((index : Fin count) → family index) → DependentVector family :=
    fun _ reading => DependentVector.ofFn reading
  (Eq.ndrec (motive := fun size => (family : Fin size → Type u) →
    ((index : Fin size) → family index) → DependentVector family) collect same) family entries

public section

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

set_option genInjectivity false in
/-- One original hole's unique saved packet, automatic collar and original source hosts.

The same retained continuation and return-family caches identify the
actual sole packet. Its overlap keeps the original inverse-bank value,
and its original automatic collar and source hosts remain indexed by
that exact packet. Reading a field prepares no packet, cap or mesh.
-/
structure CollarPreparation (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (square : Geometry.Rational.Box := neighborhoods.capBox (faces.holes[hole.val]'hole.isLt).index) : Type 2 where
  /-- The same original cyclic continuation bank. -/
  continuations : boundary.Continuations identified
  /-- The same original sheet paths and return bijection. -/
  lift : continuations.Lift
  /-- The same actual complete decomposition into closed return packets. -/
  family : lift.Cycles
  /-- The actual original packet selected from this retained return family. -/
  packet : (base : Fin sheets) × lift.Cycle base
  /-- The same original family consists exactly of the selected packet. -/
  singleton : family.cycles = [packet]
  /-- The same original occurrence inverse banks. -/
  coordinates : Coordinates boundary
  /-- The actual overlap preparation on that same original packet. -/
  overlaps : BranchOverlaps packet.2 start square
  /-- The original overlap retains this identical coordinate-bank value. -/
  coordinates_eq : overlaps.coordinates = coordinates
  /-- The original automatic collar preparation on that actual packet and overlap. -/
  geometry : Collar.SeparatedBalancedPreparation packet.2 overlaps requested
  /-- One actual original local host for each same retained packet-source position. -/
  hosts : DependentVector (fun index : Fin packet.2.edges.length => (packet.2.source index).Host)

section


constructive_injectivity CollarPreparation

end

namespace CollarPreparation

variable {boundary : exteriors.HoleBoundary neighbors hole} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}

/-- Read the actual retained path's subdivision depth. -/
@[expose] def subdivisionDepth (prepared : boundary.CollarPreparation identified start requested square) : Nat :=
  prepared.geometry.retainedPath.sampling.depth

/-- Read the signed cap charge at the actual retained folded coefficient and collar depth. -/
@[expose] def energyCharge (prepared : boundary.CollarPreparation identified start requested square)
    (slope : Fraction.Rational) : Fraction.Rational :=
  slope * (1 / 2 : Fraction.Rational) ^ prepared.subdivisionDepth *
    Collar.annularEnergyScale prepared.geometry.localPreparation.balanced.1.val prepared.packet.2.edges.length

/-- Every original hole occurrence at every original sheet belongs to the same saved packet.

The original complete return-family coverage is transported through its
same stored singleton identity. No new orbit or path is selected.
-/
theorem covers (prepared : boundary.CollarPreparation identified start requested square)
    (index : Fin boundary.keys.length) (sheet : Fin sheets) :
    identified.occurrenceEdge (boundary.occurrence index) sheet ∈ prepared.packet.2.edges := by
  obtain ⟨packet, member, contained⟩ := prepared.family.covers index sheet
  have retained : packet ∈ [prepared.packet] := Eq.mp
    (congrArg (fun packets => packet ∈ packets) prepared.singleton) member
  have same : packet = prepared.packet := List.Membership.mem_singleton.mp retained
  exact Eq.mp (congrArg (fun packet =>
    identified.occurrenceEdge (boundary.occurrence index) sheet ∈ packet.2.edges) same) contained

end CollarPreparation

section Preparation

variable (domains faces cells refined)

/-- Assemble the original row from its same already retained actual stages.

Every original producer has finished before this helper receives its
values. The helper retains every original stage value and transports no
owner, cache, parameter, coefficient, request or chosen packet.
-/
private def assembleCollar (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (continuations : boundary.Continuations identified) (lifted : continuations.Lift)
    (family : lifted.Cycles)
    (packet : {packet : (base : Fin sheets) × lifted.Cycle base // family.cycles = [packet]})
    (coordinates : Coordinates boundary)
    {square : Geometry.Rational.Box}
    (overlaps : {overlaps : BranchOverlaps packet.val.2 start square // overlaps.coordinates = coordinates})
    (geometry : Collar.SeparatedBalancedPreparation packet.val.2 overlaps.val requested)
    (hosts : DependentVector (fun index : Fin packet.val.2.edges.length =>
      (packet.val.2.source index).Host)) : boundary.CollarPreparation identified start requested square :=
  { continuations := continuations
    lift := lifted
    family := family
    packet := packet.val
    singleton := packet.property
    coordinates := coordinates
    overlaps := overlaps.val
    coordinates_eq := overlaps.property
    geometry := geometry
    hosts := hosts }

set_option cleanup.letToHave false in
/-- Prepare the original hole collar with its supplied overlap and geometry payments.

All callers share the same continuation, actual return family, sole
packet, coordinate bank and original host build. The supplied geometry
uses that one overlap on its exact selected cap square.
-/
private def prepareCollarUsing (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (square : Geometry.Rational.Box)
    (retains : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index → Prop)
    (prepareOverlap : {continuations : boundary.Continuations identified} → {lifted : continuations.Lift} →
      {base : Fin sheets} → (cycle : lifted.Cycle base) → (coordinates : Coordinates boundary) →
      { overlaps : BranchOverlaps cycle start square //
        overlaps.coordinates = coordinates ∧ retains overlaps.cap })
    (claim : {continuations : boundary.Continuations identified} → {lifted : continuations.Lift} →
      {base : Fin sheets} → (cycle : lifted.Cycle base) → (overlaps : BranchOverlaps cycle start square) →
      Collar.SeparatedBalancedPreparation cycle overlaps requested → Prop)
    (prepareGeometry : {continuations : boundary.Continuations identified} → {lifted : continuations.Lift} →
      {base : Fin sheets} → (cycle : lifted.Cycle base) → (overlaps : BranchOverlaps cycle start square) →
      {geometry : Collar.SeparatedBalancedPreparation cycle overlaps requested // claim cycle overlaps geometry}) :
    { prepared : boundary.CollarPreparation identified start requested square //
      retains prepared.overlaps.cap ∧ claim prepared.packet.2 prepared.overlaps prepared.geometry } :=
  let continuations := boundary.continueAll identified
  let lifted := Continuations.Lift.ofContinuations continuations
  let family := Continuations.Lift.Cycles.ofLift lifted
  let packet := family.only
  let cycle := packet.val.2
  let coordinates := Coordinates.ofBoundary cells refined boundary
  let overlaps := prepareOverlap cycle coordinates
  let geometry := prepareGeometry cycle overlaps.val
  let hosts := materialize overlaps.val.count overlaps.val.count_eq
    (fun index => (cycle.source index).prepareHost)
  ⟨assembleCollar (domains := domains) (faces := faces) (cells := cells) (refined := refined)
    boundary identified start requested continuations lifted family packet coordinates
    ⟨overlaps.val, overlaps.property.1⟩ geometry.val hosts, overlaps.property.2, geometry.property⟩

/-- Prepare one original hole's unique packet, collar and one host per original source.

The complete family is built once from the original retained lift. Its
existing single-cycle theorem selects the actual sole packet at the
original positive sheet count. All source hosts are materialized after
the same overlap and collar, before any ordinary depth extension.
-/
private def prepareCollar (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested) :
    boundary.CollarPreparation identified start requested :=
  let branch := (faces.holes[hole.val]'hole.isLt).index
  (prepareCollarUsing domains faces cells refined boundary identified start requested
    (neighborhoods.capBox branch) (fun _ => True) (fun cycle coordinates =>
      let overlap := BranchOverlaps.ofCycle (domains := domains) (cells := cells) (refined := refined)
        (boundary := boundary) cycle coordinates start
      ⟨overlap.val, overlap.property, True.intro⟩)
    (fun _ _ _ => True) (fun cycle overlaps =>
      ⟨Collar.prepareSeparated boundary cycle overlaps requested positive, True.intro⟩)).val

/-- Realize the actual separated collar on a selected paid branch cap.

The original returned packet supplies both curve channels at the selected
allowance. The same balanced-collar builder uses its actual radius and
retains the original host word and exact selected cap.
-/
def prepareCollarAtCap (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (positive : 0 < requested) (paid : domains.CapPayment (faces.holes[hole.val]'hole.isLt).index) :
    { prepared : boundary.CollarPreparation identified start requested paid.cap.box //
      prepared.overlaps.cap = paid.cap } :=
  let retained := prepareCollarUsing domains faces cells refined boundary identified start requested
    paid.cap.box (fun cap => cap = paid.cap) (fun cycle coordinates =>
      BranchOverlaps.ofCycleAtCap (domains := domains) (cells := cells) (refined := refined)
        (boundary := boundary) cycle coordinates start paid)
    (fun _ _ _ => True) (fun cycle overlaps =>
      ⟨Collar.prepareSeparated boundary cycle overlaps requested positive, True.intro⟩)
  ⟨retained.val, retained.property.1⟩

set_option cleanup.letToHave false in
/-- Realize the selected branch cap's original collar at one strictly paid signed reserve.

The original overlap and all its local hosts are prepared once. The
supplied slope and reserve determine the tighter initial target on the
same retained packet that indexes the resulting cap and path.
-/
def prepareCollarAtCapForEnergy (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (positive : 0 < requested) (paid : domains.CapPayment (faces.holes[hole.val]'hole.isLt).index)
    (slope reserve : Fraction.Rational) (slopeNonnegative : 0 ≤ slope) (reservePositive : 0 < reserve) :
    { prepared : boundary.CollarPreparation identified start requested paid.cap.box //
      prepared.overlaps.cap = paid.cap ∧
      slope * (1 / 2 : Fraction.Rational) ^ prepared.subdivisionDepth *
        Collar.annularEnergyScale prepared.geometry.localPreparation.balanced.1.val prepared.packet.2.edges.length
        < reserve } :=
  prepareCollarUsing domains faces cells refined boundary identified start requested
    paid.cap.box (fun cap => cap = paid.cap) (fun cycle coordinates =>
      BranchOverlaps.ofCycleAtCap (domains := domains) (cells := cells) (refined := refined)
        (boundary := boundary) cycle coordinates start paid)
    (fun cycle _ geometry => slope * (1 / 2 : Fraction.Rational) ^ geometry.retainedPath.sampling.depth *
      Collar.annularEnergyScale geometry.localPreparation.balanced.1.val cycle.edges.length < reserve)
    (fun cycle overlaps => Collar.prepareSeparatedForEnergy boundary cycle overlaps requested positive
      slope reserve slopeNonnegative reservePositive)

end Preparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundaries

/-- One retained original packet and collar row for every actual original hole. -/
@[expose] def Collars (boundaries : exteriors.HoleBoundaries neighbors)
    (identified : sewing.Vertices vertices) (start : Nat) (requested : Fraction.Rational)
    (squareAt : Fin faces.holes.length → Box :=
      fun hole => neighborhoods.capBox (faces.holes[hole.val]'hole.isLt).index) : Type 3 :=
  DependentVector fun hole => (boundaries.get hole).CollarPreparation identified start requested (squareAt hole)

section Preparation

variable (domains faces cells refined)

/-- Materialize all actual hole collars before choosing a common additional ordinary depth.

The actual saved hole list supplies the finite dimension outside the row
callback. Each row consumes its same already retained hole boundary and
the same original cell, default refinement and identified vertex caches.
-/
private def prepareCollars (boundaries : exteriors.HoleBoundaries neighbors)
    (identified : sewing.Vertices vertices)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested) :
    boundaries.Collars identified start requested :=
  let count := faces.holes.length
  DependentVector.ofFn (size := count) fun hole =>
    HoleBoundary.prepareCollar (domains := domains) (faces := faces) (cells := cells) (refined := refined)
      (boundaries.get hole) identified start requested positive

end Preparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundaries

end

public section

namespace LiftedMeshes.VertexPreparation

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}

/-- The same original neighbor bank, all hole words and their stored actual collar rows. -/
@[expose] def Collars (realized : prepared.VertexPreparation) (start : Nat)
    (requested : Fraction.Rational)
    (squareAt : Fin prepared.faces.holes.length → Box :=
      fun hole => neighborhoods.capBox (prepared.faces.holes[hole.val]'hole.isLt).index) : Type 3 :=
  (neighbors : prepared.faces.HoleNeighborBank) ×
  (boundaries : realized.sewn.1.HoleBoundaries neighbors) ×
    boundaries.Collars realized.identified start requested squareAt

/-- Construct every actual hole packet and collar from the original saved ordinary realization.

The original framed grid constructs its actual neighbor bank and hole
words internally. Their stored rows retain the supplied cell preparation,
default ordinary refinement and identified root-program caches. No
coverage, host, winding or topology certificate is supplied by the caller.
-/
def prepareCollars (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested) :
    realized.Collars start requested :=
  let neighbors := domains.val.holeNeighbors prepared.faces
  let boundaries := Exteriors.HoleBoundaries.ofNeighbors realized.sewn.1 neighbors
  let rows := Exteriors.HoleBoundaries.prepareCollars
    (domains := domains) (faces := prepared.faces) (cells := prepared.cells) (refined := prepared.refined)
    boundaries realized.identified start requested positive
  ⟨neighbors, boundaries, rows⟩

namespace Collars

variable {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}

/-- The original ordinary refinement retaining every actual saved hole subdivision depth.

The exact view keeps the original cell preparation and default refinement
as parents. Its same common depth extension preserves old fibres and
leaf-side propagation while bounding every retained collar path depth.
-/
@[expose] def Refinement (saved : realized.Collars start requested squareAt) : Type 2 :=
  (extra : Nat) ×
    {fine : CellMeshes.Refinement prepared.cells (prepared.cells.depth + extra) //
      CellMeshes.Refinement.Retains prepared.refined fine ∧
        CellMeshes.Refinement.RefinesSides prepared.refined fine ∧
          ∀ hole, (saved.2.2.get hole).subdivisionDepth ≤ extra}

/-- Refine the same original ordinary rows once using the already stored hole depths.

One maximum reads only the retained collar paths. The original actual
ambient box is supplied to the original refinement operation, so this
step neither rebuilds the ambient bound nor prepares another cap or path.
-/
def refine (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt) :
    saved.Refinement :=
  prepared.refined.forSubdivisions prepared.ambient prepared.ambient_eq saved.2.2
    (fun _ row => row.subdivisionDepth)

end Collars

/-- Prepare every actual hole collar before one cache-preserving ordinary depth extension.

The saved bank is a value before the maximum reads any depth. Both the
original bank and the actual finer original refinement are returned,
with no replay of packet, overlap, path or collar preparation.
-/
def prepareRefinedCollars (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested) :
    (saved : realized.Collars start requested) × saved.Refinement :=
  let saved := prepareCollars domains prepared realized start requested positive
  let fine := Collars.refine prepared realized
    (squareAt := fun hole => neighborhoods.capBox (prepared.faces.holes[hole.val]'hole.isLt).index) saved
  ⟨saved, fine⟩

/-- Prepare the saved hole collars and realize their same ordinary refinement's vertices.

The original collar bank and its complete common-depth receipt remain
values before the original vertex constructor receives that exact finer
row bank. The old collars and all their packet, path and program caches
remain attached to the supplied original realization.
-/
def prepareRefinedVertices (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested) :
    (saved : realized.Collars start requested) ×
      (fine : saved.Refinement) ×
        prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩ :=
  let retained := prepareRefinedCollars domains prepared realized start requested positive
  let saved := retained.1
  let fine := retained.2
  let refinement : (depth : Nat) × CellMeshes.Refinement prepared.cells depth :=
    ⟨prepared.cells.depth + fine.1, fine.2.val⟩
  let vertices := prepared.prepareVertices refinement
  ⟨saved, fine, vertices⟩

end LiftedMeshes.VertexPreparation

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
