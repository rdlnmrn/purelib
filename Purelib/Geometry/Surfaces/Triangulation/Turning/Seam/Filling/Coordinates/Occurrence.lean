module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

section NormalizedOccurrence

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

variable {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
  (segments : common.FrameSegments axes frames)
  {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
  (index : Fin (path.crossings.length + 1))

/-- The original frame-corner endpoints have strictly positive orientation. -/
private theorem occurrence_orientation :
    let original := common.frameSegmentAt segments (path.cornerAt index)
    0 < original.first.re * original.last.im - original.first.im * original.last.re := by
  let original := common.frameSegmentAt segments (path.cornerAt index)
  have retained := common.corner_frame_orientation (path.cornerAt index)
    (frames.get (path.cornerAt index).face)
  change 0 < (transform (frames.get (path.cornerAt index).face).map.matrix
    ((realization.bank.get (path.cornerAt index).face).triangle.edgeVectorAt (path.cornerAt index).position)).x *
      (transform (frames.get (path.cornerAt index).face).map.matrix
        ((realization.bank.get (path.cornerAt index).face).triangle.rightVectorAt (path.cornerAt index).position)).y -
    (transform (frames.get (path.cornerAt index).face).map.matrix
      ((realization.bank.get (path.cornerAt index).face).triangle.edgeVectorAt (path.cornerAt index).position)).y *
      (transform (frames.get (path.cornerAt index).face).map.matrix
        ((realization.bank.get (path.cornerAt index).face).triangle.rightVectorAt (path.cornerAt index).position)).x
    at retained
  rewrite [← original.first_original, ← original.last_original] at retained
  exact retained

/-- Independently scan the normalized chord of one retained original path occurrence.

The original frame segment supplies both endpoint samples and its whole
affine comparison. Its strict orientation constructs the new normalized
segment and scanner without supplying a winding or nonvanishing claim.
-/
def normalizedOccurrence :
    let original := common.frameSegmentAt segments (path.cornerAt index)
    Segment original.comparison.traversal.initial.direction original.comparison.traversal.turn :=
  let original := common.frameSegmentAt segments (path.cornerAt index)
  Segment.ofNoncollinearComparison original.comparison original.first original.last
    (fun time => congrArg Pair.re (original.value_eq time))
    (fun time => congrArg Pair.im (original.value_eq time))
    (original.comparison.start_eq.symm.trans original.interval_unit.1)
    (original.comparison.stop_eq.symm.trans original.interval_unit.2)
    (occurrence_orientation frames segments path index).ne'

/-- The normalized occurrence retains the original frame segment's raw winding reading. -/
theorem normalizedOccurrence_raw :
    (normalizedOccurrence frames segments path index).edge.doubledWinding =
      (common.frameSegmentAt segments (path.cornerAt index)).edge.doubledWinding := by
  exact Segment.ofNoncollinearComparison_raw _ _ _ _ _ _ _ _

/-- The normalized occurrence ends at the original frame scan's terminal ray. -/
theorem normalizedOccurrence_product :
    (normalizedOccurrence frames segments path index).product =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction := by
  exact Segment.ofNoncollinearComparison_product _ _ _ _ _ _ _ _

/-- The normalized occurrence's independently computed scan begins at the original initial ray. -/
theorem normalizedOccurrence_initial :
    (normalizedOccurrence frames segments path index).comparison.traversal.initial.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction :=
  Segment.initial_direction _

/-- The normalized occurrence's independent scan ends at the original terminal ray. -/
theorem normalizedOccurrence_terminal :
    (normalizedOccurrence frames segments path index).comparison.traversal.terminal.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction := by
  let actual := normalizedOccurrence frames segments path index
  have terminal := (Polygon.Turning.Chain.edge_terminal_direction actual.compared
    (Polygon.Turning.point_nonzero actual.product)).trans
      (Polygon.Turning.vertexDirection_point actual.product _)
  dsimp only [Segment.compared] at terminal
  exact (actual.comparison.cast_terminal_direction actual.edge_eq).symm.trans
    (terminal.trans (normalizedOccurrence_product frames segments path index))

/-- The independent normalized scan uses the whole original unit parameter interval. -/
theorem normalizedOccurrence_unit :
    (normalizedOccurrence frames segments path index).comparison.interval.lower = 0 ∧
      (normalizedOccurrence frames segments path index).comparison.interval.upper = 1 := by
  let actual := normalizedOccurrence frames segments path index
  have endpoints := Gaussian.Path.Segment.coordinate_parameters
    (Polygon.Turning.point
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction)
    (Polygon.Turning.point actual.product)
  exact ⟨actual.comparison.start_eq.trans ((congrArg (fun edge => edge.start) actual.edge_eq).trans endpoints.1),
    actual.comparison.stop_eq.trans ((congrArg (fun edge => edge.stop) actual.edge_eq).trans endpoints.2)⟩

/-- The stored source edge is affine between the independent scan's own endpoint directions. -/
theorem normalizedOccurrence_affine (time : Rational) :
    let actual := normalizedOccurrence frames segments path index
    Plane.Turn.Path.value actual.edge parameter time =
      (⟨actual.comparison.traversal.initial.direction.value.re + time *
          (actual.comparison.traversal.terminal.direction.value.re -
            actual.comparison.traversal.initial.direction.value.re),
        actual.comparison.traversal.initial.direction.value.im + time *
          (actual.comparison.traversal.terminal.direction.value.im -
            actual.comparison.traversal.initial.direction.value.im)⟩ : Pair Rational parameter) := by
  let actual := normalizedOccurrence frames segments path index
  dsimp only
  have whole := (congrArg (fun edge => Plane.Turn.Path.value edge parameter time) actual.edge_eq).trans
    (Comparison.segment_value _ _ time)
  rewrite [normalizedOccurrence_initial frames segments path index,
    normalizedOccurrence_terminal frames segments path index, ← normalizedOccurrence_product frames segments path index]
  exact whole

variable (backward : Transport.InversePrefixes bank (Word.ofPath path))

/-- The retained inverse-prefix transport supplies the multiplier for this same path occurrence. -/
def occurrenceFactor : Pair Rational parameter :=
  Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index)

/-- The original retained frame isometries exclude a zero occurrence multiplier. -/
theorem occurrenceFactor_nonzero : occurrenceFactor frames path index backward ≠ 0 :=
  Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward index)

/-- The multiplier is exactly the original inverse-prefix frame multiplier. -/
theorem occurrenceFactor_original : occurrenceFactor frames path index backward =
    Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index) := (rfl)

/-- Retain the computed multiplier together with its original inverse-prefix identity. -/
def occurrenceFactorCache :
    { value : Pair Rational parameter // value = occurrenceFactor frames path index backward } :=
  ⟨occurrenceFactor frames path index backward, rfl⟩

variable (source : Segment
  (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction
  (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.turn)
  (factor : { value : Pair Rational parameter // value = occurrenceFactor frames path index backward })

/-- The retained multiplier's original inverse-prefix certificate excludes zero. -/
theorem occurrenceFactorCache_nonzero : factor.val ≠ 0 := by
  rewrite [factor.property]
  exact occurrenceFactor_nonzero frames path index backward

/-- A retained normalized source scan uses the full unit interval. -/
private theorem occurrenceSource_unit : source.comparison.interval.lower = 0 ∧
    source.comparison.interval.upper = 1 := by
  have endpoints := Gaussian.Path.Segment.coordinate_parameters
    (Polygon.Turning.point
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction)
    (Polygon.Turning.point source.product)
  exact ⟨source.comparison.start_eq.trans ((congrArg (fun edge => edge.start) source.edge_eq).trans endpoints.1),
    source.comparison.stop_eq.trans ((congrArg (fun edge => edge.stop) source.edge_eq).trans endpoints.2)⟩

/-- A retained normalized segment is affine between its own scan's endpoint directions. -/
private theorem occurrenceSource_affine (time : Rational) :
    Plane.Turn.Path.value source.edge parameter time =
      (⟨source.comparison.traversal.initial.direction.value.re + time *
          (source.comparison.traversal.terminal.direction.value.re -
            source.comparison.traversal.initial.direction.value.re),
        source.comparison.traversal.initial.direction.value.im + time *
          (source.comparison.traversal.terminal.direction.value.im -
            source.comparison.traversal.initial.direction.value.im)⟩ : Pair Rational parameter) := by
  have terminal := (Polygon.Turning.Chain.edge_terminal_direction source.compared
    (Polygon.Turning.point_nonzero source.product)).trans (Polygon.Turning.vertexDirection_point source.product _)
  dsimp only [Segment.compared] at terminal
  have last := (source.comparison.cast_terminal_direction source.edge_eq).symm.trans terminal
  have whole := (congrArg (fun edge => Plane.Turn.Path.value edge parameter time) source.edge_eq).trans
    (Comparison.segment_value _ _ time)
  rewrite [Segment.initial_direction source, last]
  exact whole

/-- The source scan's two original normalized rays have positive cross product. -/
private theorem occurrenceSource_cross :
    0 < Direction.cross source.comparison.traversal.initial.direction
      source.comparison.traversal.terminal.direction := by
  let scan := source.comparison
  have turn := source.turn_eq.trans
    (common.frameSegmentAt_turn segments (path.cornerAt index))
  have imaginary := common.corner_im_pos (path.cornerAt index)
  rewrite [← turn] at imaginary
  change 0 < scan.traversal.turn.direction.value.im at imaginary
  have fromOne : 0 < Direction.cross (Direction.one : Direction parameter) scan.traversal.turn.direction := by
    change 0 < 1 * _ - 0 * _
    exact imaginary.trans_eq (by ring1)
  have product := congrArg Lifted.direction scan.traversal.initial_compose_turn
  change Direction.multiply common.positive scan.traversal.initial.direction scan.traversal.turn.direction =
    Direction.multiply common.positive scan.traversal.terminal.direction Direction.one at product
  rewrite [Direction.multiply_one] at product
  have actual := (Direction.cross_multiply_pos_iff common.positive scan.traversal.initial.direction
    Direction.one scan.traversal.turn.direction).mpr fromOne
  rewrite [Direction.multiply_one, product] at actual
  exact actual

/-- The reflected image starts at the original terminal ray acted on by the retained inverse prefix. -/
def occurrenceImageFirst : Canonical :=
  let scan := source.comparison
  let image := factor.val * scan.traversal.terminal.direction.value
  ⟨image.re, image.im⟩

/-- The reflected image ends at the original initial ray acted on by the same inverse prefix. -/
def occurrenceImageLast : Canonical :=
  let scan := source.comparison
  let image := factor.val * scan.traversal.initial.direction.value
  ⟨image.re, image.im⟩

/-- Positive source orientation and the nonzero multiplier exclude collinearity of the reflected image. -/
private theorem occurrenceImage_noncollinear :
    (occurrenceImageFirst frames segments path index backward source factor).re *
        (occurrenceImageLast frames segments path index backward source factor).im -
      (occurrenceImageFirst frames segments path index backward source factor).im *
        (occurrenceImageLast frames segments path index backward source factor).re ≠ 0 := by
  have norm := Pair.norm_pos common.positive (factor.val)
    (occurrenceFactorCache_nonzero frames path index backward factor)
  have product := Fraction.Field.mul_ne_zero_direct norm.ne'
    (occurrenceSource_cross frames segments path index source).ne'
  let q := factor.val
  let a := source.comparison.traversal.initial.direction.value
  let b := source.comparison.traversal.terminal.direction.value
  let p := q.norm * Direction.cross
    source.comparison.traversal.initial.direction
    source.comparison.traversal.terminal.direction
  have actual : (occurrenceImageFirst frames segments path index backward source factor).re *
        (occurrenceImageLast frames segments path index backward source factor).im -
      (occurrenceImageFirst frames segments path index backward source factor).im *
        (occurrenceImageLast frames segments path index backward source factor).re = -p := by
    change (q.re * b.re - parameter * q.im * b.im) * (q.re * a.im + q.im * a.re) -
      (q.re * b.im + q.im * b.re) * (q.re * a.re - parameter * q.im * a.im) =
      -((q.re * q.re + parameter * q.im * q.im) * (a.re * b.im - a.im * b.re))
    ring1
  intro zero
  apply product
  have negative : -p = 0 := actual.symm.trans zero
  calc
    p = -(-p) := by ring1
    _ = -(0 : Rational) := congrArg (fun value : Rational => -value) negative
    _ = 0 := by decide

/-- The actual reflected inverse-prefix image is the affine edge between its two computed endpoints. -/
def occurrenceImageEdge := Gaussian.Path.Segment.segment coordinatePolynomial
  (occurrenceImageFirst frames segments path index backward source factor)
  (occurrenceImageLast frames segments path index backward source factor)

/-- Independently scan the actual reflected image over the full unit interval. -/
def occurrenceImageComparison : Comparison
    (occurrenceImageEdge frames segments path index backward source factor) parameter :=
  Comparison.ofSegment common.positive
    (occurrenceImageFirst frames segments path index backward source factor)
    (occurrenceImageLast frames segments path index backward source factor)
    (occurrenceImage_noncollinear frames segments path index backward source factor)

/-- The independent image scan retains the original full unit interval. -/
theorem occurrenceImage_unit :
    (occurrenceImageComparison frames segments path index backward source factor).interval.lower = 0 ∧
      (occurrenceImageComparison frames segments path index backward source factor).interval.upper = 1 := by
  have unit := Comparison.ofSegment_interval common.positive
    (occurrenceImageFirst frames segments path index backward source factor)
    (occurrenceImageLast frames segments path index backward source factor)
    (occurrenceImage_noncollinear frames segments path index backward source factor)
  exact ⟨congrArg (fun interval => interval.lower) unit, congrArg (fun interval => interval.upper) unit⟩

/-- At every parameter, the actual image edge is the retained multiplier applied to the reflected source edge. -/
theorem occurrenceImage_whole (time : Rational) :
    Plane.Turn.Path.value (occurrenceImageEdge frames segments path index backward source factor) parameter time =
      factor.val *
        Plane.Turn.Path.value source.edge parameter (1 - time) := by
  have affine := occurrenceSource_affine frames segments path index source (1 - time)
  have image := Comparison.segment_value (parameter := parameter)
    (occurrenceImageFirst frames segments path index backward source factor)
    (occurrenceImageLast frames segments path index backward source factor) time
  change Plane.Turn.Path.value (occurrenceImageEdge frames segments path index backward source factor)
    parameter time = _
  exact image.trans (by
    rewrite [affine]
    let q := factor.val
    let a := source.comparison.traversal.initial.direction.value
    let b := source.comparison.traversal.terminal.direction.value
    apply Pair.ext
    · change q.re * b.re - parameter * q.im * b.im + time *
        ((q.re * a.re - parameter * q.im * a.im) - (q.re * b.re - parameter * q.im * b.im)) =
        q.re * (a.re + (1 - time) * (b.re - a.re)) -
          parameter * q.im * (a.im + (1 - time) * (b.im - a.im))
      ring1
    · change q.re * b.im + q.im * b.re + time *
        ((q.re * a.im + q.im * a.re) - (q.re * b.im + q.im * b.re)) =
        q.re * (a.im + (1 - time) * (b.im - a.im)) + q.im * (a.re + (1 - time) * (b.re - a.re))
      ring1)

/-- The independent image scan reads the two original frame rays in reflected order through the same multiplier. -/
theorem occurrenceImage_readings (sourceOriginal : source = normalizedOccurrence frames segments path index) :
    let image := occurrenceImageComparison frames segments path index backward source factor
    let original := common.frameSegmentAt segments (path.cornerAt index)
    image.traversal.initial.direction = Direction.multiply common.positive
        (Direction.ofPair (factor.val)
          (occurrenceFactorCache_nonzero frames path index backward factor))
        original.comparison.traversal.terminal.direction ∧
      image.traversal.terminal.direction = Direction.multiply common.positive
        (Direction.ofPair (factor.val)
          (occurrenceFactorCache_nonzero frames path index backward factor))
        original.comparison.traversal.initial.direction := by
  have firstReading : source.comparison.traversal.initial.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction := by
    cases sourceOriginal
    exact normalizedOccurrence_initial frames segments path index
  have lastReading : source.comparison.traversal.terminal.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction := by
    cases sourceOriginal
    exact normalizedOccurrence_terminal frames segments path index
  let scan := source.comparison
  let image := occurrenceImageComparison frames segments path index backward source factor
  have actual := Comparison.reflected_multiply_readings scan image
    (by rewrite [(occurrenceImage_unit frames segments path index backward source factor).1,
      (occurrenceImage_unit frames segments path index backward source factor).2]; decide) 1
    (by rewrite [(occurrenceImage_unit frames segments path index backward source factor).1,
      (occurrenceSource_unit frames segments path index source).2]; decide)
    (by rewrite [(occurrenceImage_unit frames segments path index backward source factor).2,
      (occurrenceSource_unit frames segments path index source).1]; decide)
    (factor.val) (occurrenceFactorCache_nonzero frames path index backward factor)
    (fun time _ => occurrenceImage_whole frames segments path index backward source factor time)
  exact ⟨actual.1.trans (congrArg (Direction.multiply common.positive _)
      lastReading),
    actual.2.1.trans (congrArg (Direction.multiply common.positive _)
      firstReading)⟩

/-- Normalize a supplied scan of the actual reflected image without replacing that scan.

The retained comparison is the input owner. Its endpoint directions and
the exact image determinant construct the segment and its own normalized
comparison; no proposed product or winding is supplied.
-/
def occurrenceImageSegment
    (image : Comparison
      (occurrenceImageEdge frames segments path index backward source factor) parameter) :
    Segment image.traversal.initial.direction image.traversal.turn :=
  Segment.ofNoncollinearComparison image (occurrenceImageFirst frames segments path index backward source factor)
    (occurrenceImageLast frames segments path index backward source factor)
    (fun time => Gaussian.Path.Segment.coordinate_real _ _ time)
    (fun time => Gaussian.Path.Segment.coordinate_imaginary _ _ time) rfl rfl
    (occurrenceImage_noncollinear frames segments path index backward source factor)

/-- The constructed segment ends at the same supplied image scan's terminal direction. -/
theorem occurrenceImageSegment_product
    (image : Comparison
      (occurrenceImageEdge frames segments path index backward source factor) parameter) :
    (occurrenceImageSegment frames segments path index backward source factor image).product =
      image.traversal.terminal.direction := by
  exact Segment.ofNoncollinearComparison_product _ _ _ _ _ _ _ _

/-- Consecutive independently scanned reflected occurrences meet at their original crossing.

The finite vectors retain each original normalized source, inverse-prefix
factor and independent reflected scan. The whole-image law supplies the shared
reversed-image theorem without assuming adjacency or closure.
-/
theorem normalizedOccurrenceImage_adjacent
    (forward : Transport.Prefixes bank (Word.ofPath path))
    (backward : Transport.InversePrefixes bank (Word.ofPath path))
    (position : Fin path.crossings.length) :
    let image := fun i => occurrenceImageComparison frames segments path i backward
      (normalizedOccurrence frames segments path i) (occurrenceFactorCache frames path i backward)
    (image position.castSucc).traversal.terminal.direction =
      (image position.succ).traversal.initial.direction := by
  let sources := DependentVector.ofFn fun i => normalizedOccurrence frames segments path i
  let factors := DependentVector.ofFn fun i => occurrenceFactorCache frames path i backward
  let factorValues := vectorOfFn fun i => (factors.get i).val
  let sourceEdges := vectorOfFn fun i => (sources.get i).edge
  let sourceScans := DependentVector.ofFn fun i => (sources.get i).comparison.cast
    (vectorOfFn_apply (fun j => (sources.get j).edge) i).symm
  let imageEdges := vectorOfFn fun i => occurrenceImageEdge frames segments path i backward
    (sources.get i) (factors.get i)
  let imageScans := DependentVector.ofFn fun i =>
    (occurrenceImageComparison frames segments path i backward (sources.get i) (factors.get i)).cast
      (vectorOfFn_apply (fun j => occurrenceImageEdge frames segments path j backward
        (sources.get j) (factors.get j)) i).symm
  have factorOriginal (i : Fin (path.crossings.length + 1)) : factorValues i =
      Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward i) := by
    dsimp only [factorValues]
    rw [vectorOfFn_apply]
    exact (factors.get i).property.trans (occurrenceFactor_original frames path i backward)
  have sourceUnit (i : Fin (path.crossings.length + 1)) :
      (sourceScans.get i).interval.lower = 0 ∧ (sourceScans.get i).interval.upper = 1 := by
    dsimp only [sourceScans]
    rw [DependentVector.ofFn_get, Comparison.cast_interval]
    dsimp only [sources]
    rw [DependentVector.ofFn_get]
    exact normalizedOccurrence_unit frames segments path i
  have sourceReadings (i : Fin (path.crossings.length + 1)) :
      (sourceScans.get i).traversal.initial.direction =
        (common.frameSegmentAt segments (path.cornerAt i)).comparison.traversal.initial.direction ∧
      (sourceScans.get i).traversal.terminal.direction =
        (common.frameSegmentAt segments (path.cornerAt i)).comparison.traversal.terminal.direction := by
    dsimp only [sourceScans]
    rw [DependentVector.ofFn_get, Comparison.cast_initial_direction, Comparison.cast_terminal_direction]
    dsimp only [sources]
    rw [DependentVector.ofFn_get]
    exact ⟨normalizedOccurrence_initial frames segments path i, normalizedOccurrence_terminal frames segments path i⟩
  have imageUnit (i : Fin (path.crossings.length + 1)) :
      (imageScans.get i).interval.lower = 0 ∧ (imageScans.get i).interval.upper = 1 := by
    dsimp only [imageScans]
    rw [DependentVector.ofFn_get, Comparison.cast_interval]
    exact occurrenceImage_unit frames segments path i backward (sources.get i) (factors.get i)
  have whole (i : Fin (path.crossings.length + 1)) (time : Rational) :
      Plane.Turn.Path.value (imageEdges i) parameter time =
        factorValues i * Plane.Turn.Path.value (sourceEdges i) parameter (1 - time) := by
    dsimp only [imageEdges, factorValues, sourceEdges]
    rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    exact occurrenceImage_whole frames segments path i backward (sources.get i) (factors.get i) time
  have imageTerminal (i : Fin (path.crossings.length + 1)) :
      (imageScans.get i).traversal.terminal.direction =
        (occurrenceImageComparison frames segments path i backward
          (normalizedOccurrence frames segments path i)
          (occurrenceFactorCache frames path i backward)).traversal.terminal.direction := by
    dsimp only [imageScans]
    rw [DependentVector.ofFn_get, Comparison.cast_terminal_direction]
    dsimp only [sources, factors]
    rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  have imageInitial (i : Fin (path.crossings.length + 1)) :
      (imageScans.get i).traversal.initial.direction =
        (occurrenceImageComparison frames segments path i backward
          (normalizedOccurrence frames segments path i)
          (occurrenceFactorCache frames path i backward)).traversal.initial.direction := by
    dsimp only [imageScans]
    rw [DependentVector.ofFn_get, Comparison.cast_initial_direction]
    dsimp only [sources, factors]
    rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  have adjacent := reversed_image_adjacent bank frames segments path forward backward factorValues factorOriginal
    sourceEdges sourceScans sourceUnit sourceReadings imageEdges imageScans imageUnit whole position
  exact (imageTerminal position.castSucc).symm.trans (adjacent.trans (imageInitial position.succ))

end NormalizedOccurrence

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
