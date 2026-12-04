module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Clearance
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Corner
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Data.Vector.Dependent

/-! # Inspect the actual unframed side directions and corner joints -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted}

/-- One metric-free scanner for each of the original directed face occurrences. -/
abbrev EdgeJetBank.NativeScans (jets : EdgeJetBank layout) :=
  DependentVector (fun code : Fin (layout.occurrences.length * 3) =>
    Comparison (jets.atCorner (Corner.ofCode layout.triangulation code)).tangentSource.edge 1)

namespace EdgeJetBank.NativeScans

variable {jets : EdgeJetBank layout}

/-- Scan the original directions using their chart-derived clearance and retain every occurrence once. -/
@[noinline] def ofBanks (jets : EdgeJetBank layout) (banks : CheckedBanks layout) : NativeScans jets :=
  DependentVector.ofFn fun code =>
    let corner := Corner.ofCode layout.triangulation code
    let jet := jets.atCorner corner
    let original := (banks (layout.source corner.face).1).2
    jet.nativeScan (jet.jetBounds original) original

/-- The native scanner at an original occurrence reuses that occurrence's saved row. -/
@[expose] def atCorner (scans : NativeScans jets) (corner : Corner layout.triangulation) :
    Comparison (jets.atCorner corner).tangentSource.edge 1 :=
  Corner.ofCode_code corner ▸ scans.get corner.code

/-- Select an exterior side's scanner from the same original all-occurrences bank. -/
def exterior (scans : NativeScans jets) (index : Fin layout.triangulation.boundary.length) :
    Comparison ((jets.exterior prepared accepted).edges.get index).tangentSource.edge 1 :=
  let corner := layout.incidence.property.boundaryCorner index
  let same := congrArg (fun jet : EdgeJet layout corner => jet.tangentSource.edge)
    (jets.exterior_get prepared accepted index).symm
  (scans.atCorner corner).cast same

/-- The exterior projection retains the turn of the exact original face occurrence. -/
theorem exterior_turn (scans : NativeScans jets) (index : Fin layout.triangulation.boundary.length) :
    (scans.exterior (accepted := accepted) index).traversal.turn =
      (scans.atCorner (layout.incidence.property.boundaryCorner index)).traversal.turn := by
  unfold exterior
  exact Comparison.cast_turn _ _

end EdgeJetBank.NativeScans

namespace BoundaryJets

variable {jets : BoundaryJets prepared accepted}
variable (sides : ∀ index : Fin layout.triangulation.boundary.length,
  Comparison (jets.edges.get index).tangentSource.edge 1)

/-- The two actual unit-clock tangent rays at the original joint are antipodal. -/
@[expose] def Antipodal (jets : BoundaryJets prepared accepted)
    (sides : ∀ index : Fin layout.triangulation.boundary.length,
      Comparison (jets.edges.get index).tangentSource.edge 1) (index : Fin layout.triangulation.boundary.length) :
    Prop :=
  let first : Pair Rational 1 := ⟨(jets.incomingRay index).x, (jets.incomingRay index).y⟩
  let last : Pair Rational 1 := ⟨(jets.outgoingRay index).x, (jets.outgoingRay index).y⟩
  let nonzero := jets.cornerRays_nonzero index sides
  (Direction.ofPair first nonzero.1).opposite = Direction.ofPair last nonzero.2

/-- Decide the exact rational relation between the original endpoint directions. -/
instance antipodalDecidable (index : Fin layout.triangulation.boundary.length) :
    Decidable (jets.Antipodal sides index) := by
  unfold Antipodal
  infer_instance

/-- Check that the original affine corner segments can be scanned without passing through zero. -/
def checkCorners (jets : BoundaryJets prepared accepted)
    (sides : ∀ index : Fin layout.triangulation.boundary.length,
      Comparison (jets.edges.get index).tangentSource.edge 1) :
    Purelib.Data.Fin.Check (fun index => ¬ jets.Antipodal sides index) :=
  Purelib.Data.Fin.Check.check (fun index => ¬ jets.Antipodal sides index)

/-- The failed joint test retains the exact antipodal equality of its original rays. -/
theorem antipodal_of_failed (index : Fin layout.triangulation.boundary.length)
    (failed : ¬ (¬ jets.Antipodal sides index)) : jets.Antipodal sides index :=
  match antipodalDecidable sides index with
  | .isTrue equality => equality
  | .isFalse different => False.elim (failed different)

/-- Scan each actual native corner once using the original adjoining sides. -/
@[noinline] def nativeCorners (jets : BoundaryJets prepared accepted)
    (sides : ∀ index : Fin layout.triangulation.boundary.length,
      Comparison (jets.edges.get index).tangentSource.edge 1)
    (paid : ∀ index, ¬ jets.Antipodal sides index) :
    DependentVector (fun index : Fin layout.triangulation.boundary.length =>
      Comparison (jets.nativeCornerEdge index) 1) :=
  DependentVector.ofFn fun index =>
    let nonzero := jets.cornerRays_nonzero index sides
    jets.nativeCornerScan index nonzero.1 nonzero.2 (paid index)

/-- Read the proof-bearing native scanner of each original item in the actual exterior word. -/
@[expose] def retainNativeScans (jets : BoundaryJets prepared accepted)
    (sides : ∀ index : Fin layout.triangulation.boundary.length,
      Comparison (jets.edges.get index).tangentSource.edge 1)
    (corners : DependentVector (fun index : Fin layout.triangulation.boundary.length =>
      Comparison (jets.nativeCornerEdge index) 1)) :
    ∀ item, Comparison (jets.nativeSourceEdge item) 1
  | .inl index => sides index
  | .inr index => corners.get index

end BoundaryJets

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

end
