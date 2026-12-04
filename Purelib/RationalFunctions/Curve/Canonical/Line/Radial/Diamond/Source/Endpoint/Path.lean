module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Direction

/-!
# Original source occurrences as an exact endpoint path

The existing quarter occurrences and final genuine prefix keep their original
owners. Five bounded slots index those four original quarter parents and the
one actual prefix endpoint. Their executable readbacks and exact path use the
same original occurrence list; no new graph or path owner is introduced.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Chain
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The actual selected phase prefix retains its supplied raw folds without a terminal positive-cut subtraction.

The general endpoint operation still subtracts its original period on the
quadrant-three/time-one presentation. This equality uses the genuine
Prefix selection fields to exclude exactly that case, without changing
or rebuilding either supplied fold.
-/
theorem ofFolds_prefix {parameter : Rational} (source : Source parameter) (phase : Direction parameter)
    (arc : Prefix source phase)
    (raw period : CoherentNamed × GeometricApproximation) :
    ofFolds arc.quadrant arc.time raw period = raw := by
  by_cases last : arc.quadrant.val = 3
  · rewrite [ofFolds, ite_eq_left last, ite_eq_right (arc.time_ne_one_of_last (Fin.ext last))]
    rfl
  · rewrite [ofFolds, ite_eq_right last]
    rfl

/-- Index an original quarter occurrence or the one actual final prefix in the same bounded bank. -/
@[expose] def edgeIndex : Option Quadrant → Fin 5
  | some entry => ⟨entry.val, Nat.lt_trans entry.isLt (by decide)⟩
  | none => 4

/-- Read the original quarter or actual prefix parent from its same bounded bank position. -/
@[expose] def edgeOccurrence (entry : Fin 5) : Option Quadrant :=
  if inside : entry.val < 4 then some ⟨entry.val, inside⟩ else none

/-- The bounded bank view retains every original occurrence parent exactly. -/
theorem edgeOccurrence_index (item : Option Quadrant) : edgeOccurrence (edgeIndex item) = item := by
  cases item with
  | none => rfl
  | some entry =>
      dsimp only [edgeIndex, edgeOccurrence]
      rewrite [dite_eq_left entry.isLt]
      rfl

/-- Every actual bounded bank position is recovered from its original occurrence readback. -/
theorem edgeIndex_occurrence (entry : Fin 5) : edgeIndex (edgeOccurrence entry) = entry := by
  have positions : ∀ entry : Fin 5, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 ∨ entry = 4 := by decide
  rcases positions entry with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Retain the existing preceding-quarter and final-prefix word in its exact original order. -/
@[expose] def word (entry : Quadrant) : List (Fin 5) := (occurrences entry).map edgeIndex

/-- Read the actual source vertex of the original quarter or final-prefix edge occurrence. -/
@[expose] def start (entry : Quadrant) (edge : Fin 5) : Fin 5 :=
  match edgeOccurrence edge with
  | some original => edgeIndex (some original)
  | none => edgeIndex (some entry)

/-- Read the original next quarter vertex or the actual final prefix endpoint. -/
@[expose] def finish (edge : Fin 5) : Fin 5 :=
  match edgeOccurrence edge with
  | some original => edgeIndex (some (Quadrant.next original))
  | none => 4

/-- An original full-quarter occurrence starts at that same original bounded vertex. -/
theorem start_quarter (entry original : Quadrant) :
    start entry (edgeIndex (some original)) = edgeIndex (some original) := by
  dsimp only [start]
  rewrite [edgeOccurrence_index]
  rfl

/-- An original full-quarter occurrence finishes at its same original next-quarter vertex. -/
theorem finish_quarter (original : Quadrant) : finish (edgeIndex (some original)) =
    edgeIndex (some (Quadrant.next original)) := by
  dsimp only [finish]
  rewrite [edgeOccurrence_index]
  rfl

/-- The actual prefix starts at its same original selected-quarter vertex. -/
theorem start_prefix (entry : Quadrant) : start entry 4 = edgeIndex (some entry) := rfl

/-- The actual prefix finishes at its same original retained endpoint vertex. -/
theorem finish_prefix : finish 4 = 4 := rfl

/-- The same original occurrence word is an exact path from the initial axis to its actual final endpoint.

Every original shared quarter endpoint is retained by the same bounded
index. All four possible selected quadrants are checked by the original
finite endpoint constructors, including the single constant prefix word.
-/
theorem path (entry : Quadrant) : PathBoundary.PathEndpoints (start entry) finish (word entry) 0 4 := by
  have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
  rcases positions entry with rfl | rfl | rfl | rfl
  · exact .cons (.nil 4)
  · exact .cons (.cons (.nil 4))
  · exact .cons (.cons (.cons (.nil 4)))
  · exact .cons (.cons (.cons (.cons (.nil 4))))

variable {parameter : Rational} (source : Source parameter) (phase : Direction parameter)
  (arc : Prefix source phase)

/-- Materialize the original quarter initial points and same actual prefix endpoint once.

The existing original curve bank supplies every coordinate evaluation.
The final point reads the genuine retained prefix parameter on its original
curve; no normalized replacement point or shadow curve is computed.
-/
def points : VectorData Canonical 5 :=
  .cons ((source.curves 0).point 0) (.cons ((source.curves 1).point 0)
    (.cons ((source.curves 2).point 0) (.cons ((source.curves 3).point 0)
      (.cons ((source.curves arc.quadrant).point arc.time) .nil))))

/-- Projection proof for the same original point bank's four quarter entries and actual prefix endpoint. -/
private theorem points_readback_proof :
    (∀ entry : Quadrant, points source phase arc (edgeIndex (some entry)) = (source.curves entry).point 0) ∧
      points source phase arc 4 = (source.curves arc.quadrant).point arc.time := by
  constructor
  · intro entry
    have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases positions entry with rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-- Every original quarter point reads its same retained original curve parent. -/
theorem points_quarter (entry : Quadrant) :
    points source phase arc (edgeIndex (some entry)) = (source.curves entry).point 0 :=
  (points_readback_proof source phase arc).1 entry

/-- The final bounded point reads the actual original prefix endpoint without selecting another quadrant. -/
theorem points_prefix : points source phase arc 4 = (source.curves arc.quadrant).point arc.time :=
  (points_readback_proof source phase arc).2

/-- The same actual stored prefix point is the original direction's precise coordinates. -/
theorem points_direction : points source phase arc 4 = ⟨phase.value.re, phase.value.im⟩ :=
  (points_prefix source phase arc).trans arc.point_eq

/-- Original quarter geometry identifies the same stored starting point with its actual indexed axis. -/
theorem points_axis (entry : Quadrant) : points source phase arc (edgeIndex (some entry)) =
    ⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩ := by
  rewrite [points_quarter, source.curves_eq]
  exact (segment_endpoints _ _).1

/-- Adjacent original quarter curves meet at the same stored original source point. -/
theorem quarter_finish (entry : Quadrant) :
    (source.curves entry).point 1 = points source phase arc (edgeIndex (some (Quadrant.next entry))) := by
  rewrite [points_axis, source.curves_eq]
  exact (segment_endpoints _ _).2

/-- Adopt the four same original quarter curves and one supplied actual prefix curve without constructing any curve. -/
def curvesOfPrefix (initialCurve : RationalCurve) : VectorData RationalCurve 5 :=
  .cons (source.curves 0) (.cons (source.curves 1) (.cons (source.curves 2)
    (.cons (source.curves 3) (.cons initialCurve .nil))))

/-- Projection proof for the original curve records retained by the prefix adopter. -/
private theorem curvesOfPrefix_readback_proof (initialCurve : RationalCurve) :
    (∀ entry : Quadrant, curvesOfPrefix source initialCurve (edgeIndex (some entry)) = source.curves entry) ∧
      curvesOfPrefix source initialCurve 4 = initialCurve := by
  constructor
  · intro entry
    have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases positions entry with rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-- Each full-quarter slot adopts its complete same original curve record. -/
theorem curvesOfPrefix_quarter (initialCurve : RationalCurve) (entry : Quadrant) :
    curvesOfPrefix source initialCurve (edgeIndex (some entry)) = source.curves entry :=
  (curvesOfPrefix_readback_proof source initialCurve).1 entry

/-- The prefix slot retains the complete supplied actual original curve literally. -/
theorem curvesOfPrefix_prefix (initialCurve : RationalCurve) : curvesOfPrefix source initialCurve 4 = initialCurve :=
  (curvesOfPrefix_readback_proof source initialCurve).2

/-- Compute only the actual endpoint-prefix segment once and adopt the four original quarter curves.

Both endpoints read the supplied original point caches. The shared adopter
retains every actual curve record; no source quarter curve is reconstructed.
-/
def curves (pointData : VectorData Canonical 5)
    (_points_original : ∀ vertex, pointData vertex = points source phase arc vertex) : VectorData RationalCurve 5 :=
  let initialCurve := segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4)
  curvesOfPrefix source initialCurve

/-- Projection proof for the computing constructor's exact shared curve adopter. -/
private theorem curves_readback_proof (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex) :
    curves source phase arc pointData points_original = curvesOfPrefix source
      (segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4)) := rfl

/-- Every computing full-quarter slot adopts its same original curve record. -/
theorem curves_quarter (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex) (entry : Quadrant) :
    curves source phase arc pointData points_original (edgeIndex (some entry)) = source.curves entry :=
  (congrArg (fun bank : VectorData RationalCurve 5 => bank (edgeIndex (some entry)))
    (curves_readback_proof source phase arc pointData points_original)).trans (curvesOfPrefix_quarter source _ entry)

/-- The computing prefix slot retains its same once-constructed actual endpoint segment. -/
theorem curves_prefix (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex) :
    curves source phase arc pointData points_original 4 =
      segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4) :=
  (congrArg (fun bank : VectorData RationalCurve 5 => bank 4)
    (curves_readback_proof source phase arc pointData points_original)).trans (curvesOfPrefix_prefix source _)

/-- Every supplied actual source curve is the genuine segment between its original endpoint occurrences.

The actual curve bank remains supplied. Four exact original curve-parent
readbacks and the actual prefix-curve equation derive the endpoint path;
no replacement curve bank or desired source comparison is constructed.
-/
theorem curves_endpoints (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (edge : Fin 5) : curveData edge =
      segment (pointData (start arc.quadrant edge)) (pointData (finish edge)) := by
  have recovered := edgeIndex_occurrence edge
  cases original : edgeOccurrence edge with
  | none =>
      have index : (4 : Fin 5) = edge := (congrArg edgeIndex original).symm.trans recovered
      rewrite [← index, prefix_original]
      rfl
  | some entry =>
      have index : edgeIndex (some entry) = edge := (congrArg edgeIndex original).symm.trans recovered
      rewrite [← index, quarters_original]
      dsimp only [start, finish]
      rewrite [edgeOccurrence_index, points_original, points_original, points_axis, points_axis, source.curves_eq]
      rfl

/-- Adopt four complete original quarter preparations and one supplied actual prefix preparation.

The actual curve bank remains the family index. Only exact original curve
transports are used. Every derivative and cleared-polynomial cache remains
supplied; no curve, preparation or differential factory runs in this adopter.
-/
def preparations (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) :
    DependentVector fun edge : Fin 5 => Prepared (curveData edge) 0 1 :=
  .cons (Eq.ndrec (motive := fun curve => Prepared curve 0 1) (source.preparations.get 0)
      (quarters_original 0).symm)
    (.cons (Eq.ndrec (motive := fun curve => Prepared curve 0 1) (source.preparations.get 1)
        (quarters_original 1).symm)
      (.cons (Eq.ndrec (motive := fun curve => Prepared curve 0 1) (source.preparations.get 2)
          (quarters_original 2).symm)
        (.cons (Eq.ndrec (motive := fun curve => Prepared curve 0 1) (source.preparations.get 3)
            (quarters_original 3).symm)
          (.cons initialInterval .nil))))

/-- Exact curve-index transport retains the complete actual supplied preparation. -/
private theorem preparation_transport {first last : RationalCurve} (same : first = last)
    (original : Prepared first 0 1) :
    HEq (Eq.ndrec (motive := fun curve => Prepared curve 0 1) original same) original := by
  cases same
  rfl

/-- Projection proof for the five same original supplied preparations. -/
private theorem preparations_readback_proof (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) :
    (∀ entry : Quadrant, HEq ((preparations source curveData quarters_original initialInterval).get
      (edgeIndex (some entry))) (source.preparations.get entry)) ∧
      HEq ((preparations source curveData quarters_original initialInterval).get 4) initialInterval := by
  constructor
  · intro entry
    have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases positions entry with rfl | rfl | rfl | rfl
    · exact preparation_transport (quarters_original 0).symm (source.preparations.get 0)
    · exact preparation_transport (quarters_original 1).symm (source.preparations.get 1)
    · exact preparation_transport (quarters_original 2).symm (source.preparations.get 2)
    · exact preparation_transport (quarters_original 3).symm (source.preparations.get 3)
  · rfl

/-- Each full-quarter slot adopts its complete same original supplied preparation through the exact curve index. -/
theorem preparations_quarter (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) (entry : Quadrant) :
    HEq ((preparations source curveData quarters_original initialInterval).get (edgeIndex (some entry)))
      (source.preparations.get entry) :=
  (preparations_readback_proof source curveData quarters_original initialInterval).1 entry

/-- The actual final slot adopts the complete supplied prefix preparation. -/
theorem preparations_prefix (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) :
    HEq ((preparations source curveData quarters_original initialInterval).get 4) initialInterval :=
  (preparations_readback_proof source curveData quarters_original initialInterval).2

/-- Exact original curve transport preserves the same prepared polynomial edge cache. -/
private theorem preparation_transport_edge {first last : RationalCurve} (same : first = last)
    (original : Prepared first 0 1) :
    (Eq.ndrec (motive := fun curve => Prepared curve 0 1) original same).edge = original.edge := by
  cases same
  rfl

/-- Projection proof for the same five original polynomial edge caches. -/
private theorem preparations_edge_readback_proof (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) :
    (∀ entry : Quadrant, ((preparations source curveData quarters_original initialInterval).get
      (edgeIndex (some entry))).edge = (source.preparations.get entry).edge) ∧
      ((preparations source curveData quarters_original initialInterval).get 4).edge = initialInterval.edge := by
  constructor
  · intro entry
    have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases positions entry with rfl | rfl | rfl | rfl
    · exact preparation_transport_edge (quarters_original 0).symm (source.preparations.get 0)
    · exact preparation_transport_edge (quarters_original 1).symm (source.preparations.get 1)
    · exact preparation_transport_edge (quarters_original 2).symm (source.preparations.get 2)
    · exact preparation_transport_edge (quarters_original 3).symm (source.preparations.get 3)
  · rfl

/-- Each full-quarter polynomial edge is the same retained original source preparation's edge. -/
theorem preparations_quarter_edge (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) (entry : Quadrant) :
    ((preparations source curveData quarters_original initialInterval).get (edgeIndex (some entry))).edge =
      (source.preparations.get entry).edge :=
  (preparations_edge_readback_proof source curveData quarters_original initialInterval).1 entry

/-- The actual prefix polynomial edge is the same supplied original prefix preparation's edge. -/
theorem preparations_prefix_edge (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (initialInterval : Prepared (curveData 4) 0 1) :
    ((preparations source curveData quarters_original initialInterval).get 4).edge = initialInterval.edge :=
  (preparations_edge_readback_proof source curveData quarters_original initialInterval).2

/-- Store the four original full-quarter programs and actual admitted prefix without constructing any source. -/
def programs : VectorData RefinementProgram 5 :=
  .cons (source.programs 0) (.cons (source.programs 1) (.cons (source.programs 2)
    (.cons (source.programs 3) (.cons arc.program .nil))))

/-- Projection proof for the exact original program parent at every bounded slot. -/
private theorem programs_readback_proof (edge : Fin 5) :
    programs source phase arc edge = program source arc.program (edgeOccurrence edge) := by
  have positions : ∀ edge : Fin 5, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 ∨ edge = 4 := by decide
  rcases positions edge with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every stored bounded program is the same original quarter or actual prefix program literally. -/
theorem programs_original (edge : Fin 5) :
    programs source phase arc edge = program source arc.program (edgeOccurrence edge) :=
  programs_readback_proof source phase arc edge

/-- The exact bounded program word retains all original ordered source occurrences, including its one genuine prefix. -/
theorem word_programs : (word arc.quadrant).map (programs source phase arc) =
    (occurrences arc.quadrant).map (program source arc.program) := by
  rewrite [word, Map.map_map]
  apply Map.map_congr_left
  intro item _member
  exact (programs_original source phase arc (edgeIndex item)).trans
    (congrArg (program source arc.program) (edgeOccurrence_index item))

/-- Genuine admission survives the complete original preparation's exact curve-index transport. -/
private theorem admitted_transport {first last : RationalCurve} (same : first = last)
    (original : Prepared first 0 1) (actual : RefinementProgram)
    (admitted : actual.Admits (original.turningCoefficient parameter)) :
    actual.Admits ((Eq.ndrec (motive := fun curve => Prepared curve 0 1) original same).turningCoefficient
      parameter) := by
  cases same
  exact admitted

/-- An actual preparation's genuine admission is read back through its exact original curve-index view. -/
private theorem admitted_transport_back {first last : RationalCurve} (same : first = last)
    (original : Prepared first 0 1) (actual : RefinementProgram)
    (admitted : actual.Admits ((Eq.ndrec (motive := fun curve => Prepared curve 0 1) original same).turningCoefficient
      parameter)) : actual.Admits (original.turningCoefficient parameter) := by
  cases same
  exact admitted

/-- Projection proof deriving genuine source admission on every actual supplied path curve. -/
private theorem admitted_proof (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (initialInterval : Prepared (curveData 4) 0 1) (edge : Fin 5) :
    (programs source phase arc edge).Admits
      (((preparations source curveData quarters_original initialInterval).get edge).turningCoefficient parameter) := by
  have positions : ∀ edge : Fin 5, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 ∨ edge = 4 := by decide
  rcases positions edge with rfl | rfl | rfl | rfl | rfl
  · exact admitted_transport (quarters_original 0).symm (source.preparations.get 0) (source.programs 0)
      (source.admitted 0)
  · exact admitted_transport (quarters_original 1).symm (source.preparations.get 1) (source.programs 1)
      (source.admitted 1)
  · exact admitted_transport (quarters_original 2).symm (source.preparations.get 2) (source.programs 2)
      (source.admitted 2)
  · exact admitted_transport (quarters_original 3).symm (source.preparations.get 3) (source.programs 3)
      (source.admitted 3)
  · apply admitted_transport_back prefix_original initialInterval arc.program
    exact segment_interval_admitted (source.curves arc.quadrant)
      ⟨(Quadrant.axis arc.quadrant).x, (Quadrant.axis arc.quadrant).y⟩
      ⟨(Quadrant.axis (Quadrant.next arc.quadrant)).x, (Quadrant.axis (Quadrant.next arc.quadrant)).y⟩
      (source.curves_eq arc.quadrant) 0 arc.time
      (pointData (edgeIndex (some arc.quadrant))) (pointData 4)
      ((points_original _).trans (points_quarter source phase arc arc.quadrant))
      ((points_original _).trans (points_prefix source phase arc)) arc.prepared
      (Eq.ndrec (motive := fun curve => Prepared curve 0 1) initialInterval prefix_original)
      parameter arc.program arc.admitted

/-- Every same original program genuinely admits its actual supplied source-path preparation.

Four original curve-parent equalities retain all supplied quarter caches.
The genuine prefix curve and original point-bank readbacks derive its
actual affine coefficient from the original admitted prefix, including its
constant zero-width case. No desired source or scanner comparison is input.
-/
theorem admitted (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (initialInterval : Prepared (curveData 4) 0 1) (edge : Fin 5) :
    (programs source phase arc edge).Admits
      (((preparations source curveData quarters_original initialInterval).get edge).turningCoefficient parameter) :=
  admitted_proof source phase arc pointData points_original curveData quarters_original prefix_original
    initialInterval edge

/-- The actual original prefix endpoint determinant is its same retained canonical side parameter. -/
private theorem prefix_determinant :
    (Quadrant.axis arc.quadrant).x * phase.value.im - (Quadrant.axis arc.quadrant).y * phase.value.re =
      arc.time := by
  have actual := Quadrant.unrotate_determinant arc.quadrant (Quadrant.axis arc.quadrant)
    ⟨phase.value.re, phase.value.im⟩
  rewrite [Quadrant.axis, Quadrant.unrotate_rotate] at actual
  have scalar : (1 : Rational) * (Quadrant.unrotate arc.quadrant ⟨phase.value.re, phase.value.im⟩).y -
      0 * (Quadrant.unrotate arc.quadrant ⟨phase.value.re, phase.value.im⟩).x =
      (Quadrant.unrotate arc.quadrant ⟨phase.value.re, phase.value.im⟩).y := by ring1
  exact actual.symm.trans (scalar.trans arc.time_eq.symm)

/-- Every retained source-path endpoint determinant is its genuine original quarter or prefix width.

The same bounded source and target occurrence indices determine the two
actual endpoints. Full original quarters have determinant one; the final
prefix has its actual retained side parameter, including zero width.
-/
theorem points_determinant (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = points source phase arc vertex) (edge : Fin 5) :
    (pointData (start arc.quadrant edge)).re * (pointData (finish edge)).im -
        (pointData (start arc.quadrant edge)).im * (pointData (finish edge)).re =
      match edgeOccurrence edge with
      | some _ => 1
      | none => arc.time := by
  have coordinates (entry : Quadrant) : pointData (edgeIndex (some entry)) =
      ⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩ :=
    (points_original _).trans (points_axis source phase arc entry)
  have final : pointData 4 = ⟨phase.value.re, phase.value.im⟩ :=
    (points_original _).trans (points_direction source phase arc)
  have positions : ∀ edge : Fin 5, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 ∨ edge = 4 := by decide
  rcases positions edge with rfl | rfl | rfl | rfl | rfl
  · change (pointData (edgeIndex (some 0))).re * (pointData (edgeIndex (some 1))).im -
        (pointData (edgeIndex (some 0))).im * (pointData (edgeIndex (some 1))).re = 1
    rewrite [coordinates 0, coordinates 1]
    exact Quadrant.axis_determinant 0
  · change (pointData (edgeIndex (some 1))).re * (pointData (edgeIndex (some 2))).im -
        (pointData (edgeIndex (some 1))).im * (pointData (edgeIndex (some 2))).re = 1
    rewrite [coordinates 1, coordinates 2]
    exact Quadrant.axis_determinant 1
  · change (pointData (edgeIndex (some 2))).re * (pointData (edgeIndex (some 3))).im -
        (pointData (edgeIndex (some 2))).im * (pointData (edgeIndex (some 3))).re = 1
    rewrite [coordinates 2, coordinates 3]
    exact Quadrant.axis_determinant 2
  · change (pointData (edgeIndex (some 3))).re * (pointData (edgeIndex (some 0))).im -
        (pointData (edgeIndex (some 3))).im * (pointData (edgeIndex (some 0))).re = 1
    rewrite [coordinates 3, coordinates 0]
    exact Quadrant.axis_determinant 3
  · change (pointData (edgeIndex (some arc.quadrant))).re * (pointData 4).im -
        (pointData (edgeIndex (some arc.quadrant))).im * (pointData 4).re = arc.time
    rewrite [coordinates arc.quadrant, final]
    exact prefix_determinant source phase arc

/-- A genuine zero-width original prefix retains the same actual starting and final point occurrence values. -/
theorem points_prefix_of_zero (zero : arc.time = 0) :
    points source phase arc 4 = points source phase arc (edgeIndex (some arc.quadrant)) := by
  rewrite [points_prefix, points_quarter, zero]
  rfl

/-- Every original quarter axis has nonzero actual Gaussian coordinates. -/
private theorem axis_nonzero (entry : Quadrant) :
    (⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩ : Canonical) ≠ 0 := by
  intro zero
  have first := congrArg Purelib.Data.Gaussian.Basic.re zero
  have last := congrArg Purelib.Data.Gaussian.Basic.im zero
  have radius := Quadrant.axis_radius entry
  change (Quadrant.axis entry).x = 0 at first
  change (Quadrant.axis entry).y = 0 at last
  rewrite [first, last] at radius
  exact (by decide : (0 : Rational) * 0 + 0 * 0 ≠ 1) radius

/-- Every actual original phase-path vertex excludes zero, including its genuine final normalized phase. -/
theorem points_nonzero (vertex : Fin 5) : points source phase arc vertex ≠ 0 := by
  have positions : ∀ vertex : Fin 5, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨ vertex = 3 ∨ vertex = 4 := by decide
  rcases positions vertex with rfl | rfl | rfl | rfl | rfl
  · have actual : points source phase arc 0 = ⟨(Quadrant.axis 0).x, (Quadrant.axis 0).y⟩ :=
      points_axis source phase arc 0
    exact fun zero => axis_nonzero 0 (actual.symm.trans zero)
  · have actual : points source phase arc 1 = ⟨(Quadrant.axis 1).x, (Quadrant.axis 1).y⟩ :=
      points_axis source phase arc 1
    exact fun zero => axis_nonzero 1 (actual.symm.trans zero)
  · have actual : points source phase arc 2 = ⟨(Quadrant.axis 2).x, (Quadrant.axis 2).y⟩ :=
      points_axis source phase arc 2
    exact fun zero => axis_nonzero 2 (actual.symm.trans zero)
  · have actual : points source phase arc 3 = ⟨(Quadrant.axis 3).x, (Quadrant.axis 3).y⟩ :=
      points_axis source phase arc 3
    exact fun zero => axis_nonzero 3 (actual.symm.trans zero)
  · intro zero
    apply phase.nonzero
    have actual := (points_direction source phase arc).symm.trans zero
    exact Purelib.Algebra.Quadratic.Pair.ext (congrArg Purelib.Data.Gaussian.Basic.re actual)
      (congrArg Purelib.Data.Gaussian.Basic.im actual)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
