module

public import Purelib.RootIsolation.Power.Mesh.Exterior
public import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent

/-! Geometrically opposite exterior occurrences of independent cell meshes
retain their original cached entries and internally constructed endpoint
classifications. Their actual sheet edges sew through the explicit finite
endpoint gluing, preserving both original input banks. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}

/-- Two selected original exterior entries and their constructed opposite endpoint comparison.

Each selection retains membership in its same original complete move bank
and its actual signed coordinate key. The comparison retains both endpoint
root-program classifications and proves reversal of the stored sheet maps.
-/
@[expose] def Seam (bank : EdgeBank mesh) (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge) : Type 1 :=
  (first : SelectedEdge bank.entries edge) ×
  (last : SelectedEdge other.entries edge.swap) ×
    first.1.OppositeComparison first.2.val last.1 last.2.val
      (last.2.property.2.trans (congrArg Prod.swap first.2.property.2).symm)

namespace Seam

variable {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}

/-- Construct the opposite comparison using the same two already selected original bank entries.

The selections retain their original bank memberships and opposite signed
keys. Both endpoint classifications are constructed internally; neither
entry is selected again or replaced by a new transport.
-/
def ofEntries (first : SelectedEdge bank.entries edge) (last : SelectedEdge other.entries edge.swap) :
    Seam bank other edge :=
  let opposite := last.2.property.2.trans (congrArg Prod.swap first.2.property.2).symm
  ⟨first, last, first.1.compareOpposite first.2.val last.1 last.2.val mesh.atLeastTwo opposite⟩

/-- The same retained signed occurrence selected from the original first move bank. -/
@[expose] def first (seam : Seam bank other edge) := seam.1

/-- The same retained signed occurrence selected from the original second move bank. -/
@[expose] def last (seam : Seam bank other edge) := seam.2.1

/-- The same two materialized endpoint classifications and their original cached-move reversal law. -/
@[expose] def comparison (seam : Seam bank other edge) := seam.2.2

/-- The original seam builder retains both supplied signed entry payloads exactly. -/
theorem ofEntries_entries (first : SelectedEdge bank.entries edge) (last : SelectedEdge other.entries edge.swap) :
    ((ofEntries first last).first.1, (ofEntries first last).first.2.val) = (first.1, first.2.val) ∧
      ((ofEntries first last).last.1, (ofEntries first last).last.2.val) = (last.1, last.2.val) := ⟨rfl, rfl⟩

/-- Read the second edge's actual starting sheet from the retained target endpoint classification. -/
@[expose] def lastSheet (seam : Seam bank other edge) (sheet : Fin degree.value) : Fin degree.value :=
  seam.comparison.2.val.target ((signedMatching seam.first.1 seam.first.2.val).forward sheet)

/-- Every original second-bank starting sheet is reached by the same stored endpoint classification and first move. -/
theorem lastSheet_surjective (seam : Seam bank other edge) (target : Fin degree.value) :
    ∃ source, seam.lastSheet source = target := by
  let before := seam.comparison.2.val.matching.backward target
  let source := (signedMatching seam.first.1 seam.first.2.val).backward before
  refine ⟨source, ?_⟩
  exact (congrArg seam.comparison.2.val.target
    ((signedMatching seam.first.1 seam.first.2.val).forward_backward before)).trans
      ((seam.comparison.2.val.matching_forward before).symm.trans
        (seam.comparison.2.val.matching.forward_backward target))

/-- The same second stored traversal returns the first starting occurrence's retained endpoint classification. -/
theorem sheet_return (seam : Seam bank other edge) (sheet : Fin degree.value) :
    (signedMatching seam.last.1 seam.last.2.val).forward (seam.lastSheet sheet) =
      seam.comparison.1.target sheet := seam.comparison.2.property sheet

/-- The actual first indexed edge retains the supplied geometric edge at every original sheet. -/
theorem first_coordinates (seam : Seam bank other edge) (sheet : Fin degree.value) :
    (mesh.vertices.coordinate (seam.first.1.indexedEdge seam.first.2.val sheet).start,
      mesh.vertices.coordinate (seam.first.1.indexedEdge seam.first.2.val sheet).finish) = edge :=
  (seam.first.1.indexedEdge_coordinates seam.first.2.val sheet).trans seam.first.2.property.2

/-- The actual second indexed edge retains the reversed geometric edge at its constructed starting sheet. -/
theorem last_coordinates (seam : Seam bank other edge) (sheet : Fin degree.value) :
    (otherMesh.vertices.coordinate (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start,
      otherMesh.vertices.coordinate (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish) =
      edge.swap :=
  (seam.last.1.indexedEdge_coordinates seam.last.2.val (seam.lastSheet sheet)).trans seam.last.2.property.2

/-- The first source and opposite target retain exactly the same original geometric coordinate. -/
theorem source_coordinate (seam : Seam bank other edge) (sheet : Fin degree.value) :
    mesh.vertices.coordinate (seam.first.1.indexedEdge seam.first.2.val sheet).start =
      otherMesh.vertices.coordinate (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish :=
  (congrArg Prod.fst (seam.first_coordinates sheet)).trans
    (congrArg Prod.snd (seam.last_coordinates sheet)).symm

/-- The first target and opposite source retain exactly the same original geometric coordinate. -/
theorem target_coordinate (seam : Seam bank other edge) (sheet : Fin degree.value) :
    mesh.vertices.coordinate (seam.first.1.indexedEdge seam.first.2.val sheet).finish =
      otherMesh.vertices.coordinate (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start :=
  (congrArg Prod.snd (seam.first_coordinates sheet)).trans
    (congrArg Prod.fst (seam.last_coordinates sheet)).symm

/-- The first source and opposite target retain their actual stored whole-root-program agreement. -/
def source_equivalent (seam : Seam bank other edge) (sheet : Fin degree.value) :
    NamedEquivalent (mesh.vertices.value (seam.first.1.indexedEdge seam.first.2.val sheet).start).name
      (otherMesh.vertices.value
        (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish).name := by
  have firstValue := congrArg CoherentNamed.name
    (congrArg Prod.fst (seam.first.1.indexedEdge_values seam.first.2.val sheet))
  have lastValue := congrArg CoherentNamed.name
    (congrArg Prod.snd (seam.last.1.indexedEdge_values seam.last.2.val (seam.lastSheet sheet)))
  have returned := congrArg (fun label => (otherMesh.vertices.valueAt
    (signedKey seam.last.1 seam.last.2.val).2 (seam.last.1.signedLastMember seam.last.2.val) label).name)
    (seam.sheet_return sheet)
  exact Eq.ndrec (motive := fun source => NamedEquivalent source
      (otherMesh.vertices.value
        (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish).name)
    (Eq.ndrec (motive := fun target => NamedEquivalent
      (mesh.vertices.valueAt (signedKey seam.first.1 seam.first.2.val).1
        (seam.first.1.signedFirstMember seam.first.2.val) sheet).name target)
      (seam.comparison.source_equivalent sheet) (lastValue.trans returned).symm) firstValue.symm

/-- The first target and opposite source retain their actual stored whole-root-program agreement. -/
def target_equivalent (seam : Seam bank other edge) (sheet : Fin degree.value) :
    NamedEquivalent (mesh.vertices.value (seam.first.1.indexedEdge seam.first.2.val sheet).finish).name
      (otherMesh.vertices.value
        (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start).name := by
  have firstValue := congrArg CoherentNamed.name
    (congrArg Prod.snd (seam.first.1.indexedEdge_values seam.first.2.val sheet))
  have lastValue := congrArg CoherentNamed.name
    (congrArg Prod.fst (seam.last.1.indexedEdge_values seam.last.2.val (seam.lastSheet sheet)))
  exact Eq.ndrec (motive := fun source => NamedEquivalent source
      (otherMesh.vertices.value
        (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start).name)
    (Eq.ndrec (motive := fun target => NamedEquivalent
      (mesh.vertices.valueAt (signedKey seam.first.1 seam.first.2.val).2
        (seam.first.1.signedLastMember seam.first.2.val)
        ((signedMatching seam.first.1 seam.first.2.val).forward sheet)).name target)
      (seam.comparison.target_equivalent _) lastValue.symm) firstValue.symm

/-- A nonzero geometric seam has distinct endpoints in its same original first indexed bank. -/
theorem first_distinct (seam : Seam bank other edge) (sheet : Fin degree.value) (distinct : edge.1 ≠ edge.2) :
    (seam.first.1.indexedEdge seam.first.2.val sheet).start ≠
      (seam.first.1.indexedEdge seam.first.2.val sheet).finish := by
  apply seam.first.1.indexedEdge_distinct seam.first.2.val sheet
  intro same
  exact distinct ((congrArg Prod.fst seam.first.2.property.2).symm.trans
    (same.trans (congrArg Prod.snd seam.first.2.property.2)))

/-- A nonzero geometric seam has distinct endpoints in its same original second indexed bank. -/
theorem last_distinct (seam : Seam bank other edge) (sheet : Fin degree.value) (distinct : edge.1 ≠ edge.2) :
    (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).start ≠
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)).finish := by
  apply seam.last.1.indexedEdge_distinct seam.last.2.val (seam.lastSheet sheet)
  intro same
  exact distinct ((congrArg Prod.snd seam.last.2.property.2).symm.trans
    (same.symm.trans (congrArg Prod.fst seam.last.2.property.2)))

/-- The two original indexed seam edges have opposite orientations under explicit finite endpoint gluing.

The second starting sheet is the same retained target classification. Both
original vertex counts remain explicit in this exact proposition view,
preserving the complete gluing equation without repeated dependent inference.
-/
@[expose] def IndexedOpposite (seam : Seam bank other edge) (sheet : Fin degree.value) : Prop :=
  VertexSewing.OrientedEdge.map
    (VertexSewing.EndpointGluing.right (seam.first.1.indexedEdge seam.first.2.val sheet)
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)))
    (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)) =
    (VertexSewing.OrientedEdge.map (VertexSewing.EndpointGluing.left (secondCount := otherMesh.vertices.count))
      (seam.first.1.indexedEdge seam.first.2.val sheet)).reverse

/-- Explicit endpoint gluing makes the same two actual indexed seam edges literally opposite.

The second starting sheet is computed by the retained endpoint comparison.
Both original edge payloads survive; a distinct geometric seam supplies the
only nondegeneracy needed by the original finite endpoint-gluing operation.
-/
theorem indexed_opposite (seam : Seam bank other edge) (sheet : Fin degree.value) (distinct : edge.1 ≠ edge.2) :
    seam.IndexedOpposite sheet :=
  VertexSewing.EndpointGluing.opposite _ _ (seam.last_distinct sheet distinct)

/-- Sewing a nonzero seam preserves distinct vertices within its same original second bank. -/
theorem right_injective (seam : Seam bank other edge) (sheet : Fin degree.value) (distinct : edge.1 ≠ edge.2) :
    Function.Injective (VertexSewing.EndpointGluing.right (seam.first.1.indexedEdge seam.first.2.val sheet)
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet))) :=
  VertexSewing.EndpointGluing.right_injective _ _ (seam.first_distinct sheet distinct)
    (seam.last_distinct sheet distinct)

end Seam

/-- Select the two actual exterior occurrences and construct their complete endpoint comparisons internally.

Only membership of the geometric edge and its reverse in the two original
exteriors is supplied. Exact endpoint search reads the retained move banks;
the original cell budgets prove agreement without a supplied sheet match.
-/
def sew (bank : EdgeBank mesh) (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge)
    (firstMember : edge ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box)
    (lastMember : edge.swap ∈ PreparedBoxBoundary.boundaryEdges otherBudget.depth otherCell.box) :
    Seam bank other edge :=
  let first := selectEdge edge bank.entries (bank.exterior_supported edge firstMember)
  let last := selectEdge edge.swap other.entries (other.exterior_supported edge.swap lastMember)
  Seam.ofEntries first last

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
