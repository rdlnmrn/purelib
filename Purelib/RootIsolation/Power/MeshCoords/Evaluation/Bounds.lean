module

public import Purelib.RootIsolation.Power.MeshCoords.Evaluation
public import Purelib.Geometry.Rational.Box.Separation.Family
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Pairwise
import Purelib.Data.Vector.Basic

/-!
# Uniform sample-node bounds from one saved full-fibre inverse bank

Every original sheet output remains in its original retained inverse source
box. One materialized original separation family supplies a positive
all-stage quadrance floor; the same boxes supply one cached radius bound.
All later node vectors retain their actual original sheet occurrences.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian (NonzeroEvaluation)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace QueryAt

/-- Every sample of a saved whole-face output lies in the same sheet's original retained inverse source box. -/
theorem geometric_inside {mesh : Mesh budget} {coordinates : Coordinates mesh}
    {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) (stage : Nat) :
    ((coordinates.get mesh position.1).inverse position.2.1).state.box.Contains
      (query.geometric.sample stage) := by
  have inside := query.original.geometric_inside stage
  exact (congrArg (fun output : GeometricApproximation =>
    ((coordinates.get mesh position.1).inverse position.2.1).state.box.Contains (output.sample stage))
    query.geometric_eq).mpr inside

end QueryAt

namespace Evaluations

variable {mesh : Mesh budget} {coordinates : Coordinates mesh} {target : CoefficientPolynomial}
  {selected : NonzeroEvaluation.SegmentEvaluation target
    (probeOrigin mesh coordinates) (probeDirection mesh coordinates)}

/-- Read an original sheet's same retained inverse source box at the selected original leaf. -/
@[expose] def sourceBox (mesh : Mesh budget) (coordinates : Coordinates mesh) (sheet : Fin degree.value) : Box :=
  ((coordinates.get mesh (firstRow mesh coordinates)).inverse sheet).state.box

/-- Materialize the original inverse source boxes once in original sheet order.

The actual inverse-bank value is read before the callback. Each row reads
its original stored inverse state, without root or inverse preparation.
-/
def sourceBoxes (mesh : Mesh budget) (coordinates : Coordinates mesh) : List Box :=
  let inverse := coordinates.get mesh (firstRow mesh coordinates)
  List.ofFn fun sheet : Fin degree.value => (inverse.inverse sheet).state.box

/-- The retained source-box list has exactly the original root degree's sheet count. -/
theorem sourceBoxes_length (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    (sourceBoxes mesh coordinates).length = degree.value := OfFn.Basic.length_ofFn

/-- The original inverse bank separates every increasing pair of its same saved sheet boxes. -/
theorem sourceBoxes_separated (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    (sourceBoxes mesh coordinates).Pairwise Box.Separated := by
  change (List.ofFn fun sheet : Fin degree.value => sourceBox mesh coordinates sheet).Pairwise Box.Separated
  apply OfFn.Pairwise.pairwise_ofFn_direct
  intro first last ordered
  apply (coordinates.get mesh (firstRow mesh coordinates)).source_boxes_separated
  intro same
  have values := congrArg Fin.val same
  have increasing : first.val < last.val := ordered
  exact Nat.lt_irrefl last.val (values ▸ increasing)

/-- The same saved source boxes, original coordinate-gap family and their cached nonnegative radius.

The only family is the original Box.Separation.Family. Its retained positive
minimum bounds all later points in these boxes. The radius is the maximum
of the same actual box bounds, not a new root or polynomial computation.
-/
@[expose] def Bounds (mesh : Mesh budget) (coordinates : Coordinates mesh) : Type :=
  (boxes : {values : List Box // values = sourceBoxes mesh coordinates}) ×
  (_family : Box.Separation.Family boxes.val
    (Eq.mpr (congrArg (fun values : List Box => values.Pairwise Box.Separated) boxes.property)
      (sourceBoxes_separated mesh coordinates))) ×
    {radius : Fraction.Rational //
      radius = Maximum.nonnegativeMaximum (boxes.val.map Box.normSqBound) ∧ 0 ≤ radius}

/-- Cache the same inverse source list, original separation certificate bank and radius once.

The complete original separation procedure consumes the stored box list.
Its quantitative floor and the maximum of its original box norm bounds
are retained for every later common-stage observation.
-/
def prepareBounds (mesh : Mesh budget) (coordinates : Coordinates mesh) : Bounds mesh coordinates :=
  let boxes := sourceBoxes mesh coordinates
  let family := Box.Separation.Family.prepare boxes (sourceBoxes_separated mesh coordinates)
  let radius := Maximum.nonnegativeMaximum (boxes.map Box.normSqBound)
  ⟨⟨boxes, rfl⟩, family, ⟨radius, rfl, Maximum.nonnegativeMaximum_nonneg _⟩⟩

namespace Bounds

variable (bounds : Bounds mesh coordinates)

/-- Read the same stored original box list with its exact construction identity. -/
@[expose] def boxes : {values : List Box // values = sourceBoxes mesh coordinates} := bounds.1

/-- The stored box-list length is the original sheet count. -/
theorem length : bounds.boxes.val.length = degree.value :=
  (congrArg List.length bounds.boxes.property).trans (sourceBoxes_length mesh coordinates)

/-- Read the same original coordinate-gap family without rebuilding any separation certificate. -/
@[expose] def family : Box.Separation.Family bounds.boxes.val
    (Eq.mpr (congrArg (fun values : List Box => values.Pairwise Box.Separated) bounds.boxes.property)
      (sourceBoxes_separated mesh coordinates)) := bounds.2.1

/-- Read the same original family's cached positive squared-distance floor. -/
@[expose] def separation : Fraction.Rational := bounds.family.bound

/-- The same retained separation floor is strictly positive. -/
theorem separation_positive : 0 < bounds.separation := bounds.family.positive

/-- Read the same cached maximum radius from the original source boxes. -/
@[expose] def radius : Fraction.Rational := bounds.2.2.val

/-- The radius is nonnegative even for an empty original sheet list. -/
theorem radius_nonnegative : 0 ≤ bounds.radius := bounds.2.2.property.2

/-- Each retained bounded box occurrence is the identical original inverse source at the transported sheet index. -/
theorem box_at (index : Fin bounds.boxes.val.length) :
    bounds.boxes.val.get index = sourceBox mesh coordinates (Fin.cast bounds.length index) := by
  let sheet := Fin.cast bounds.length index
  change bounds.boxes.val[index.val]'index.isLt = _
  have read := getElem_congr bounds.boxes.property (Eq.refl index.val) index.isLt
  exact read.trans (OfFn.Basic.getElem_ofFn _ sheet _)

/-- Every actual saved output sample is bounded by the same cached source-box radius at every stage. -/
theorem sample_radius (queries : Evaluations budget mesh coordinates target selected)
    (sheet : Fin degree.value) (stage : Nat) : normSq ((get queries sheet).geometric.sample stage) ≤ bounds.radius := by
  have inside := QueryAt.geometric_inside (get queries sheet) stage
  have member : sourceBox mesh coordinates sheet ∈ bounds.boxes.val :=
    bounds.boxes.property.symm ▸ OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩
  have normMember : (sourceBox mesh coordinates sheet).normSqBound ∈
      bounds.boxes.val.map Box.normSqBound := Map.mem_map.mpr ⟨_, member, rfl⟩
  exact (Box.normSq_le_normSqBound inside).trans
    ((Maximum.le_nonnegativeMaximum_of_mem normMember).trans_eq bounds.2.2.property.1.symm)

/-- A retained node vector with original sample readbacks inherits the same uniform radius. -/
theorem nodes_radius (queries : Evaluations budget mesh coordinates target selected) (stage : Nat)
    (nodes : Data.Vector Canonical degree.value)
    (node_eq : ∀ sheet : Fin degree.value, nodes.get sheet = (get queries sheet).geometric.sample stage)
    (sheet : Fin degree.value) : normSq (nodes.get sheet) ≤ bounds.radius :=
  (congrArg normSq (node_eq sheet)).trans_le (bounds.sample_radius queries sheet stage)

/-- Every stage's same saved node vector has the original source-box family's positive pairwise distance floor.

Only exact scalar node readbacks are transported. The original Family's
ordered occurrence proof and the finite-size cast preserve the original
sheet order and multiplicity without another node or gap computation.
-/
theorem nodes_separated (queries : Evaluations budget mesh coordinates target selected) (stage : Nat)
    (nodes : Data.Vector Canonical degree.value)
    (node_eq : ∀ sheet : Fin degree.value, nodes.get sheet = (get queries sheet).geometric.sample stage) :
    (List.ofFn fun sheet : Fin degree.value => nodes.get sheet).Pairwise
      (fun first last => bounds.separation ≤ normSq (first - last)) := by
  let points := fun index : Fin bounds.boxes.val.length => nodes.get (Fin.cast bounds.length index)
  have inside : ∀ index : Fin bounds.boxes.val.length, (bounds.boxes.val.get index).Contains (points index) := by
    intro index
    let sheet := Fin.cast bounds.length index
    have original := QueryAt.geometric_inside (get queries sheet) stage
    have saved : (sourceBox mesh coordinates sheet).Contains (nodes.get sheet) :=
      (node_eq sheet).symm ▸ original
    exact (bounds.box_at index).symm ▸ saved
  have separated := bounds.family.points_separated points inside
  have pointList : List.ofFn points = List.ofFn (fun sheet : Fin degree.value => nodes.get sheet) :=
    OfFn.Basic.ofFn_cast bounds.length (fun sheet => nodes.get sheet)
  exact (congrArg (fun values : List Canonical => values.Pairwise
    (fun first last => bounds.separation ≤ normSq (first - last))) pointList).mp separated

end Bounds

end Evaluations

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
