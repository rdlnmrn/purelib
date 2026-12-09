module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualPlacement
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Triangles.SignedArea

/-! # Complete the actual unmatched target cells by a checked strip subdivision -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge.Bound

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open BoxRefinement.AreaAlignment (BoundaryInspection)
open BoxRefinement.RectangleCover (TriangleScan)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {patch : Patch equation sourceBox source} {triangle : Triangle} {side : Fin 3}
  {edge : Subedge patch triangle side} {ranges : DerivativeRanges equation sourceBox} {residual : Rational}

/-- The original strip triangle at one of its two retained slots. -/
@[expose] public def face (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    (slot : Fin 2) : CoordinateTriangle :=
  AffineStrip.face (fixedAxis source target) (chart.project edge.start) (chart.project edge.finish)
    saved.radius slot

/-- Propose complementary atoms by cutting a strip triangle against the exact supplied target atoms.

Each whole cut atom assigned to the supplied target bank is removed
from the proposed filler. All other original cut atoms are retained
for the separate directed-boundary check.
-/
public def unassigned {debt : List CoordinateTriangle} {strip : CoordinateTriangle}
    (scan : TriangleScan (fun occurrence : Fin debt.length => debt.get occurrence) strip) : List CoordinateTriangle :=
  (List.ofFn fun atom : Fin scan.work.leaves.length =>
    match scan.placements.get atom with
    | .placed .. => none
    | .unresolved _ => some (scan.work.leaves.get atom)).filterMap id

set_option genInjectivity false in
/-- The exact original strip scans and checked completion of one assigned target residue.

Each scan cuts the original strip triangle at the original target atom
lines. The proposed fillers and the actual directed-boundary check
reuse those same retained scans.
-/
public structure Completion (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    (debt : List CoordinateTriangle) where
  /-- The first original strip triangle's retained subatoms and placements. -/
  first : TriangleScan (fun slot : Fin debt.length => debt.get slot) (saved.face chart 0)
  /-- The other original strip triangle's retained subatoms and placements. -/
  last : TriangleScan (fun slot : Fin debt.length => debt.get slot) (saved.face chart 1)
  /-- The actual candidate complementary atom list in its retained order. -/
  fillers : List CoordinateTriangle
  /-- The fillers are the actual two unassigned strip scans. -/
  fillers_eq : fillers = unassigned first ++ unassigned last
  /-- The exact directed-boundary test on the original debt and those candidate complementary atoms. -/
  boundary : BoundaryInspection (debt ++ fillers) (saved.faces chart)
  /-- The actual directed strip orientation, computed once for all retained atom checks. -/
  orientationFactor : Rational
  /-- The selected sign matches the actual strip's signed area and is positive at zero area. -/
  orientationFactor_eq : orientationFactor =
    if CoordinateFan.areaSum (saved.faces chart) < 0 then -1 else 1

/-- Cut the actual strip by the supplied residue and check its computed complementary atoms. -/
public def inspectCompletion (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    (debt : List CoordinateTriangle) : Completion saved chart debt :=
  let source := fun index : Fin debt.length => debt.get index
  let first := TriangleScan.inspect source (saved.face chart 0)
  let last := TriangleScan.inspect source (saved.face chart 1)
  let fillers := unassigned first ++ unassigned last
  let factor : Rational := if CoordinateFan.areaSum (saved.faces chart) < 0 then -1 else 1
  ⟨first, last, fillers, rfl, saved.inspectResidual chart debt fillers, factor, rfl⟩

namespace Completion

variable {saved : Bound edge ranges residual} {chart : Patch equation targetBox target}
  {debt : List CoordinateTriangle}

/-- The actual selected factor is one of the two unit signs. -/
public theorem orientationFactor_unit (trial : Completion saved chart debt) :
    trial.orientationFactor = 1 ∨ trial.orientationFactor = -1 := by
  rw [trial.orientationFactor_eq]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The original and complementary atoms use their actual original directed areas. -/
@[expose] public def OrientedAt (trial : Completion saved chart debt)
    (index : Fin (debt ++ trial.fillers).length) : Prop :=
  let face := (debt ++ trial.fillers).get index
  0 ≤ trial.orientationFactor * coordinateTriangleArea face.first face.second face.third

/-- Check the complete ordered retained atom bank for any original orientation failure. -/
public def checkOrientation (trial : Completion saved chart debt) : FiniteCheck trial.OrientedAt :=
  letI : DecidablePred trial.OrientedAt := fun index => by
    unfold OrientedAt
    infer_instance
  FiniteCheck.check trial.OrientedAt

/-- Read the verified common orientation at any actual debt or complementary triangle occurrence. -/
public theorem orientation_of_checked (trial : Completion saved chart debt)
    (oriented : ∀ index, trial.OrientedAt index) (face : CoordinateTriangle)
    (member : face ∈ debt ++ trial.fillers) :
    0 ≤ trial.orientationFactor * coordinateTriangleArea face.first face.second face.third := by
  obtain ⟨index, read⟩ := List.mem_iff_get.mp member
  have paid := oriented index
  unfold OrientedAt at paid
  rw [read] at paid
  exact paid

set_option genInjectivity false in
/-- The automatic completion checks original boundary and signed areas separately. -/
public inductive Outcome (trial : Completion saved chart debt) where
  /-- The actual directed boundary matched and every checked atom has the retained orientation. -/
  | accepted (matched : trial.boundary.residual = []) (oriented : ∀ index, trial.OrientedAt index)
  /-- The proposed completion retains a nonempty unmatched directed boundary. -/
  | unmatched (unmatched : ¬ trial.boundary.residual = [])
  /-- The indicated actual atom failed the retained orientation after matching the original boundary. -/
  | orientation (matched : trial.boundary.residual = []) (atom : Fin (debt ++ trial.fillers).length)
      (bad : ¬ trial.OrientedAt atom)

/-- Reuse the exact retained boundary decision and check the actual original atom signs. -/
public def verify (trial : Completion saved chart debt) : Outcome trial :=
  match trial.boundary.checked with
  | .isFalse unmatched => .unmatched unmatched
  | .isTrue matched =>
    match trial.checkOrientation with
    | .valid oriented => .accepted matched oriented
    | .invalid atom bad => .orientation matched atom bad

/-- An accepted completion pays the original independently retained target-area residue. -/
public theorem debt_mass_le (trial : Completion saved chart debt) (matched : trial.boundary.residual = [])
    (oriented : ∀ index, trial.OrientedAt index) :
    ClippedTriangle.Fan.absoluteAreaSum debt ≤ saved.area chart :=
  saved.residual_absoluteArea_le chart trial.boundary matched trial.orientationFactor trial.orientationFactor_unit
    (trial.orientation_of_checked oriented)

/-- Read the verified strip payment at the actual target tags of the original unmatched atoms. -/
public theorem debt_reading_le (trial : Completion saved chart debt) (matched : trial.boundary.residual = [])
    (oriented : ∀ index, trial.OrientedAt index)
    {derivatives : DerivativeRanges equation targetBox} (jet : PolynomialJet derivatives)
    (grid : QuarterPeriod.Quadrature) (tag : Fin debt.length → Fin 3 → Rational)
    (inside : ∀ index, targetBox.Contains (tag index)) :
    Fraction.abs (sumFin (fun index =>
      let face := debt.get index
      coordinateTriangleArea face.first face.second face.third * chart.orientedFullTurnAt jet grid (tag index))) ≤
      saved.area chart * (chart.curvatureRange jet grid).val.magnitude :=
  saved.abs_residual_reading_le chart trial.boundary matched trial.orientationFactor trial.orientationFactor_unit
    (trial.orientation_of_checked oriented) jet grid tag inside

end Completion

/-- Check the exact automatic completion of all accepted target atoms assigned to one original strip. -/
public def inspectPlacedCompletion {sourceCount stripCount faceCount : Nat}
    {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
    {edges : ∀ index, Subedge patch (triangles index) (sides index)}
    {projected : Fin sourceCount → CoordinateTriangle} {bounds : ∀ index, Bound (edges index) ranges residual}
    {chart : Patch equation targetBox target} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (strip : Fin stripCount) :
    Completion (bounds strip) chart (residueFaces scans complete strip) :=
  (bounds strip).inspectCompletion chart (residueFaces scans complete strip)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge.Bound
