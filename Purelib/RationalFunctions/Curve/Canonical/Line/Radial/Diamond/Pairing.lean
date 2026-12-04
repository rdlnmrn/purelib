module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Partition
public import Purelib.Data.List.Bijection
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Coordinates2.Invertible

/-!
# Exhaustive original matrix-image cell pairing

Both original axis-partition banks retain their side and bounded cell
occurrences. Materialized quadrant and homography tables drive the same
original midpoint locators in each direction. Genuine inverse geometry
proves both occurrence maps inverse, giving an exhaustive bijection and
permutation of the actual original words without identifying their orders.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.OfFn.Nodup (nodup_ofFn_of_injective)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Retained quadrant tables keep every original side and bounded partition-cell parent. -/
abbrev QuadrantBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :=
  DependentVector (fun side : Quadrant => VectorData Quadrant (actual.get side).count)

/-- Retained homography tables keep the same original side and bounded partition-cell parents. -/
abbrev ParameterBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :=
  DependentVector (fun side : Quadrant => VectorData (Matrix2 Rational) (actual.get side).count)

/-- Every retained selected quadrant is the original midpoint selection at its same original bounded occurrence. -/
abbrev QuadrantReadback (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (selected : QuadrantBank vertices actual) :=
  ∀ source : Occurrence vertices actual,
    (selected.get source.1) source.2 = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (actual.get source.1) source.2)

/-- Every retained homography is the original radial matrix at its same selected quadrant and vertex occurrences. -/
abbrev ParameterReadback (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (selected : QuadrantBank vertices actual) (maps : ParameterBank vertices actual) :=
  ∀ source : Occurrence vertices actual,
    (maps.get source.1) source.2 = parameterMatrix ((selected.get source.1) source.2)
      (vertices source.1) (vertices (Quadrant.next source.1))

/-- Materialize the actual midpoint-selected quadrant once at each original bounded cell occurrence. -/
@[expose] def quadrants (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :
    QuadrantBank vertices actual :=
  DependentVector.ofFn fun side => vectorOfFn fun position =>
    quadrant (vertices side) (vertices (Quadrant.next side)) (cellAt (actual.get side) position)

/-- A retained quadrant entry reads the original cell's actual midpoint selection. -/
theorem quadrants_at (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (source : Occurrence vertices actual) :
    ((quadrants vertices actual).get source.1) source.2 =
      quadrant (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (actual.get source.1) source.2) := by
  dsimp only [quadrants]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Materialize the original radial homography once per actual supplied quadrant entry and original cell occurrence. -/
@[expose] def parameters (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (selected : QuadrantBank vertices actual) : ParameterBank vertices actual :=
  DependentVector.ofFn fun side => vectorOfFn fun position =>
    parameterMatrix ((selected.get side) position) (vertices side) (vertices (Quadrant.next side))

/-- A retained homography entry reads the same original supplied quadrant and adjacent vertex occurrences. -/
theorem parameters_at (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (selected : QuadrantBank vertices actual) (source : Occurrence vertices actual) :
    ((parameters vertices actual selected).get source.1) source.2 =
      parameterMatrix ((selected.get source.1) source.2) (vertices source.1) (vertices (Quadrant.next source.1)) := by
  dsimp only [parameters]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Enumerate the original sides followed by each same original partition's bounded cell occurrences. -/
@[expose] def occurrences (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :
    List (Occurrence vertices actual) :=
  (List.ofFn fun side : Quadrant => side).flatMap fun side =>
    List.ofFn fun position : Fin (actual.get side).count => ⟨side, position⟩

/-- Every actual original bounded occurrence belongs to its exhaustive original side/cell word. -/
theorem mem_occurrences (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (source : Occurrence vertices actual) : source ∈ occurrences vertices actual := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨source.1, mem_ofFn.mpr ⟨source.1, rfl⟩, ?_⟩
  exact mem_ofFn.mpr ⟨source.2, rfl⟩

/-- The exhaustive original side/cell word has no repeated nominal bounded occurrence. -/
theorem occurrences_nodup (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :
    (occurrences vertices actual).Nodup := by
  apply Nodup.flatMap
  · exact nodup_ofFn_of_injective (fun _ _ same => same)
  · intro side _
    apply nodup_ofFn_of_injective
    intro first last same
    apply Fin.ext
    exact congrArg (fun entry : Occurrence vertices actual => entry.2.val) same
  · intro first _ last _ different entry firstMember lastMember
    rcases mem_ofFn.mp firstMember with ⟨firstIndex, firstSame⟩
    rcases mem_ofFn.mp lastMember with ⟨lastIndex, lastSame⟩
    apply different
    exact (congrArg Sigma.fst firstSame).trans (congrArg Sigma.fst lastSame).symm

/-- Pair one original bounded occurrence using the supplied actual quadrant and homography cache entries.

Only lookup and the original geometric locator execute. The original
matrix, vertex readbacks and cache equations supply the erased geometric
certificates without recomputing partitions, quadrants or homographies.
-/
@[expose] def mapOccurrence (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (source : Occurrence vertices sources) : Occurrence preimages targets :=
  imageOccurrence matrix positive vertices preimages original sources targets source
    ((selected.get source.1) source.2) (selected_eq source) ((maps.get source.1) source.2) (maps_eq source)

/-- The same cached occurrence map reads its supplied original selected target side. -/
theorem mapOccurrence_side (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (source : Occurrence vertices sources) :
    (mapOccurrence matrix positive vertices preimages original sources targets selected maps
      selected_eq maps_eq source).1 = (selected.get source.1) source.2 := rfl

/-- The genuine inverse cache entry recovers the same original bounded occurrence after the actual forward map. -/
private theorem inverse_selected (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1)))
    (backTarget : Quadrant)
    (backTarget_eq : backTarget = quadrant
      (preimages (imageOccurrence map.matrix positive vertices preimages original sources targets source target
        target_eq parameter parameter_eq).1)
      (preimages (Quadrant.next (imageOccurrence map.matrix positive vertices preimages original sources targets
        source target target_eq parameter parameter_eq).1))
      (cellAt (targets.get (imageOccurrence map.matrix positive vertices preimages original sources targets
        source target target_eq parameter parameter_eq).1)
        (imageOccurrence map.matrix positive vertices preimages original sources targets source target
          target_eq parameter parameter_eq).2))
    (backParameter : Matrix2 Rational)
    (backParameter_eq : backParameter = parameterMatrix backTarget (preimages target)
      (preimages (Quadrant.next target))) :
    imageOccurrence inverse.matrix (inverse_oriented map inverse inverse_eq positive) preimages vertices inverseOriginal
      targets sources
      (imageOccurrence map.matrix positive vertices preimages original sources targets source target
        target_eq parameter parameter_eq) backTarget backTarget_eq backParameter backParameter_eq = source := by
  have aligned : backTarget = source.1 := backTarget_eq.trans
    (imageOccurrence_quadrant map inverse inverse_eq positive vertices preimages original inverseOriginal
      sources targets source target target_eq parameter parameter_eq)
  cases aligned
  exact imageOccurrence_inverse map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets source target target_eq parameter backParameter parameter_eq backParameter_eq

/-- Independent retained forward and inverse cache banks derive both actual occurrence maps' inverse law. -/
theorem mapOccurrence_inverse (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (source : Occurrence vertices sources) :
    mapOccurrence inverse.matrix (inverse_oriented map inverse inverse_eq positive) preimages vertices inverseOriginal
      targets sources backSelected backMaps backSelected_eq backMaps_eq
      (mapOccurrence map.matrix positive vertices preimages original sources targets selected maps
        selected_eq maps_eq source) = source := by
  let paired := mapOccurrence map.matrix positive vertices preimages original sources targets selected maps
    selected_eq maps_eq source
  exact inverse_selected map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets source
    ((selected.get source.1) source.2) (selected_eq source) ((maps.get source.1) source.2) (maps_eq source)
    ((backSelected.get paired.1) paired.2) (backSelected_eq paired)
    ((backMaps.get paired.1) paired.2) (backMaps_eq paired)

/-- Construct the exhaustive original occurrence bijection from both actual retained geometric cache banks.

Each membership proof uses the exhaustive original side/cell words. The
forward and inverse laws are derived from the original two-sided matrix
geometry, rather than supplied as matching or period assumptions.
-/
@[expose] def pairingOfTables (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps) :
    ListBijection (occurrences vertices sources) (occurrences preimages targets) :=
  let inversePositive := inverse_oriented map inverse inverse_eq positive
  let forward := mapOccurrence map.matrix positive vertices preimages original sources targets
    selected maps selected_eq maps_eq
  let backward := mapOccurrence inverse.matrix inversePositive preimages vertices inverseOriginal targets sources
    backSelected backMaps backSelected_eq backMaps_eq
  { forward := forward
    backward := backward
    forward_mem := fun _ _ => mem_occurrences preimages targets _
    backward_mem := fun _ _ => mem_occurrences vertices sources _
    backward_forward := fun source _ => mapOccurrence_inverse map inverse inverse_eq positive
      vertices preimages original inverseOriginal sources targets selected maps backSelected backMaps
      selected_eq maps_eq backSelected_eq backMaps_eq source
    forward_backward := fun target _ => mapOccurrence_inverse inverse map (by
      rewrite [inverse_eq, Matrix2.Invertible.inverse_inverse]
      rfl) inversePositive preimages vertices inverseOriginal original targets sources
        backSelected backMaps selected maps backSelected_eq backMaps_eq selected_eq maps_eq target }

/-- The exhaustive supplied-table bijection reads the same original forward cache map. -/
theorem pairingOfTables_forward (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (source : Occurrence vertices sources) :
    (pairingOfTables map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
      selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq).forward source =
        mapOccurrence map.matrix positive vertices preimages original sources targets selected maps
          selected_eq maps_eq source := rfl

/-- The exhaustive supplied-table bijection reads the same original inverse cache map. -/
theorem pairingOfTables_backward (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (target : Occurrence preimages targets) :
    (pairingOfTables map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
      selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq).backward target =
        mapOccurrence inverse.matrix (inverse_oriented map inverse inverse_eq positive)
          preimages vertices inverseOriginal targets sources backSelected backMaps
          backSelected_eq backMaps_eq target := rfl

/-- The genuine original occurrence bijection permutes the complete mapped source word onto the complete target word. -/
theorem pairingOfTables_perm (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps) :
    let actual := pairingOfTables map inverse inverse_eq positive vertices preimages original inverseOriginal
      sources targets selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq
    List.Perm ((occurrences vertices sources).map actual.forward) (occurrences preimages targets) :=
  (pairingOfTables map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
    selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq).map_forward_perm
      (occurrences_nodup vertices sources) (occurrences_nodup preimages targets)

/-- Compute both original quadrant and homography banks once, then adopt their exhaustive occurrence bijection. -/
@[expose] def pairing (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) :
    ListBijection (occurrences vertices sources) (occurrences preimages targets) :=
  let selected := quadrants vertices sources
  let maps := parameters vertices sources selected
  let backSelected := quadrants preimages targets
  let backMaps := parameters preimages targets backSelected
  pairingOfTables map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
    selected maps backSelected backMaps (quadrants_at vertices sources) (parameters_at vertices sources selected)
    (quadrants_at preimages targets) (parameters_at preimages targets backSelected)

/-- Mapping actual original occurrence fibers reads their same supplied row words in the original side order. -/
private theorem map_occurrence_rows {Output : Type} (vertices : VectorData Canonical 4)
    (actual : PartitionBank vertices) (entry : Occurrence vertices actual → Output)
    (rows : VectorData (List Output) 4)
    (rows_eq : ∀ side, rows side = List.ofFn (fun position => entry ⟨side, position⟩)) :
    ∀ sides : List Quadrant,
      (sides.flatMap (fun side => List.ofFn (fun position : Fin (actual.get side).count =>
        (⟨side, position⟩ : Occurrence vertices actual)))).map entry = sides.flatMap (fun side => rows side)
  | [] => rfl
  | side :: sides => by
      change ((List.ofFn (fun position : Fin (actual.get side).count =>
        (⟨side, position⟩ : Occurrence vertices actual))) ++ _).map entry = rows side ++ _
      rewrite [Map.map_append, OfFn.Basic.map_ofFn]
      exact congrArg₂ List.append (rows_eq side).symm (map_occurrence_rows vertices actual entry rows rows_eq sides)

/-- The complete original mapped occurrence word is its same supplied actual row-word concatenation. -/
theorem occurrences_map {Output : Type} (vertices : VectorData Canonical 4)
    (actual : PartitionBank vertices) (entry : Occurrence vertices actual → Output)
    (rows : VectorData (List Output) 4)
    (rows_eq : ∀ side, rows side = List.ofFn (fun position => entry ⟨side, position⟩)) :
    (occurrences vertices actual).map entry =
      (List.ofFn (fun side : Quadrant => side)).flatMap (fun side => rows side) :=
  map_occurrence_rows vertices actual entry rows rows_eq _

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
