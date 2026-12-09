module

import Purelib.Curves.Superelliptic.Branches.Polygon.Winding
public import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Topology.Chain.PathBoundary

/-!
# Powered parameter comparison on the original retained hole polygons

The same sampling plan pays its cached power multiplier against the
original polynomial boundary clearance. Chords and cyclic connectors
therefore construct synchronized finite homotopies between the actual
affine polynomial loop and the powered parameter loop. Their endpoint
corrections telescope on the same complete retained polygon words.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
  (coordinatePositivePower coordinatePositivePower_eval)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Polynomial.Winding.Polygon.Comparison
  (SegmentHomotopyFormula ChainHomotopyFormula ClosedHomotopyFormula)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

namespace ParameterPoint

/-- A retained paired point constructs its own stationary power-to-curve homotopy at the same original sample stage. -/
theorem homotopy (sampling : ParameterSampling overlaps requested)
    (point : ParameterPoint overlaps sampling.stage) (index : Fin cycle.edges.length) :
    SegmentHomotopyFormula curve.polynomial (coordinatePositivePower (sheets - 1))
      (point.affine index) (point.affine index) (point.get index) (point.get index) := by
  have residual := (point.curve_residual index).trans_lt
    (sampling.residual_paid (cycle.source index).position (Nat.le_refl _))
  have small : Gaussian.Norm.Basic.normSq (point.get index - point.get index) < 4 * sampling.accuracy := by
    rewrite [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact Fraction.Order.Arithmetic.mul_pos_direct (by decide) sampling.accuracy_positive
  have error := sampling.power_error (point.inside index) (point.inside index) small residual
  have lower := (overlaps.parameters.clearance.lower _
    (boundary.point_onBoundary (cycle.source index).position point.endpoint.inside)).trans_eq
      (Gaussian.Norm.Basic.normSq_eq_canonical _).symm
  rewrite [← point.affine_eq index] at lower
  apply SegmentHomotopyFormula.of_normDominance _ _ _ _ _ _ (overlaps.parameters.clearance.bound / 2)
    (Fraction.Order.Field.div_pos_direct overlaps.parameters.clearance.positive (by decide))
  intro time _unit
  rewrite [Affine.Segment.line_self, Affine.Segment.line_self]
  have count : sheets - 1 + 1 = sheets :=
    (Nat.add_comm _ _).trans (Nat.Subtraction.add_sub_of_le neighborhoods.sheetsPositive)
  have evaluated := coordinatePositivePower_eval (sheets - 1) (point.get index)
  rewrite [count] at evaluated
  have small := (congrArg (fun value =>
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval (point.affine index) - value)) evaluated).trans_lt
      ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt error)
  have half : overlaps.parameters.clearance.bound / 2 =
      overlaps.parameters.clearance.bound - overlaps.parameters.clearance.bound / 2 := by
    calc
      _ = (overlaps.parameters.clearance.bound / 2) * 2 - overlaps.parameters.clearance.bound / 2 := by ring1
      _ = _ := congrArg (fun value : Fraction.Rational => value - overlaps.parameters.clearance.bound / 2)
        (Fraction.Field.div_mul_cancel_of_ne overlaps.parameters.clearance.bound 2 (by decide))
  exact half.trans_le (Fraction.Order.Arithmetic.sub_le_sub_direct lower small.le)

end ParameterPoint

namespace ParameterPath

namespace Segment

variable {path : ParameterPath overlaps requested}

/-- Every original segment's curve residual is bounded in the same retained clipped sampling accuracy.

An original chord uses its retained affine interpolation and the same
signed inverse bank at that parameter. A cyclic connector uses the same
cached outgoing endpoint bank. Both cases consume the original sampling
plan's retained power multiplier and common residual stage.
-/
theorem power_error_bound (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (segment.affinePoint time) - segment.point time ^ sheets) <
        2 * (path.sampling.lipschitz * (4 * path.sampling.accuracy) + path.sampling.accuracy) := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none =>
      have residual := (path.sources.parameter_residual (overlaps.next index) path.sampling.stage).trans_lt
        (path.sampling.residual_paid (cycle.source (overlaps.next index)).position (Nat.le_refl _))
      have error := path.sampling.power_error_bound
        (Box.contains_line (path.last.inside index) (path.first.inside (overlaps.next index)) unit)
        (path.sources.cap_inside (overlaps.next index) path.sampling.stage)
        (path.seam_error_bound index unit (Nat.le_refl _)) residual
      change Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval (Affine.line (path.last.affine index)
          (path.first.affine (overlaps.next index) - path.last.affine index) time) -
          (Affine.line (path.last.get index)
            (path.first.get (overlaps.next index) - path.last.get index) time) ^ sheets) < _
      rewrite [path.seam_base index, Affine.Segment.line_self, path.first.affine_eq, path.first_time]
      exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt error
  | some position =>
      let chord := path.chords[position.val]'position.isLt
      have member := List.getElem_mem position.isLt
      let inside := path.parameter_inside chord member unit
      let readings := overlaps.atParameter (chord.parameter time) inside
      have residual := (readings.parameter_residual index path.sampling.stage).trans_lt
        (path.sampling.residual_paid (cycle.source index).position (Nat.le_refl _))
      have error := path.sampling.power_error_bound (chord.inside index unit)
        (readings.cap_inside index path.sampling.stage)
        (path.error_bound chord member index readings (path.parameter_between chord member unit) unit
          (Nat.le_refl _)) residual
      change Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval (Affine.line (chord.1.affine index)
          (chord.2.affine index - chord.1.affine index) time) - chord.point index time ^ sheets) < _
      rewrite [chord.affine_point_eq]
      exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt error

/-- Every original powered parameter segment stays within half its original polynomial boundary clearance. -/
theorem power_error (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (segment.affinePoint time) - segment.point time ^ sheets) <
        overlaps.parameters.clearance.bound / 2 :=
  (segment.power_error_bound unit).trans_le path.sampling.power_error_paid

/-- Every retained original segment constructs its own synchronized power-to-curve homotopy.

The same affine boundary clearance dominates the internally paid powered
parameter discrepancy throughout the complete unit segment. Both channel
endpoints remain the original cached observations of that segment.
-/
theorem homotopy (segment : Segment path) :
    SegmentHomotopyFormula curve.polynomial (coordinatePositivePower (sheets - 1))
      segment.affineEdge.1 segment.affineEdge.2 segment.parameterEdge.1 segment.parameterEdge.2 := by
  apply SegmentHomotopyFormula.of_normDominance _ _ _ _ _ _ (overlaps.parameters.clearance.bound / 2)
    (Fraction.Order.Field.div_pos_direct overlaps.parameters.clearance.positive (by decide))
  intro time unit
  change overlaps.parameters.clearance.bound / 2 ≤
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval (segment.affinePoint time)) -
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval (segment.affinePoint time) -
        (coordinatePositivePower (sheets - 1)).eval (segment.point time))
  have count : sheets - 1 + 1 = sheets :=
    (Nat.add_comm _ _).trans (Nat.Subtraction.add_sub_of_le neighborhoods.sheetsPositive)
  have evaluated := coordinatePositivePower_eval (sheets - 1) (segment.point time)
  rewrite [count] at evaluated
  have error := (congrArg (fun value =>
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval (segment.affinePoint time) - value)) evaluated).trans_lt
      (segment.power_error unit)
  have half : overlaps.parameters.clearance.bound / 2 =
      overlaps.parameters.clearance.bound - overlaps.parameters.clearance.bound / 2 := by
    calc
      _ = (overlaps.parameters.clearance.bound / 2) * 2 - overlaps.parameters.clearance.bound / 2 := by ring1
      _ = _ := congrArg (fun value : Fraction.Rational => value - overlaps.parameters.clearance.bound / 2)
        (Fraction.Field.div_mul_cancel_of_ne overlaps.parameters.clearance.bound 2 (by decide))
  exact half.trans_le (Fraction.Order.Arithmetic.sub_le_sub_direct (segment.affine_clearance unit) error.le)

end Segment

namespace Polygon

variable {path : ParameterPath overlaps requested}

/-- Every complete joined segment pays the same retained power-error budget as its original incoming chord.

The actual affine edge is unchanged by joining. Its original program at
the interpolated parameter supplies the curve residual, while convexity
absorbs the retained seam target in the existing positional error budget.
-/
theorem joinedReadings_power_error_bound (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time) -
        Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time ^ sheets) <
      2 * (path.sampling.lipschitz * (4 * path.sampling.accuracy) + path.sampling.accuracy) := by
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := path.chords[position.val]'position.isLt
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  let inside := path.parameter_inside chord included unit
  let readings := overlaps.atParameter (chord.parameter time) inside
  have residual := (readings.parameter_residual entry.1.1 path.sampling.stage).trans_lt
    (path.sampling.residual_paid (cycle.source entry.1.1).position (Nat.le_refl _))
  have parameterMember : (entry.2.1.1, entry.2.2.1) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map_of_mem member
  have error := path.sampling.power_error_bound (polygon.joined_parameter_inside parameterMember unit)
    (readings.cap_inside entry.1.1 path.sampling.stage)
    (polygon.joinedReadings_error_bound member positionEq unit readings (Nat.le_refl _)) residual
  have actual := polygon.joinedReadings_affine member
  unfold Segment.affineEdge at actual
  rewrite [Segment.read, positionEq] at actual
  have affine : Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time =
      (boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter time) :=
    (congrArg (fun edge : Canonical × Canonical => Affine.line edge.1 (edge.2 - edge.1) time) actual).trans
      (chord.affine_point_eq entry.1.1 time)
  rewrite [affine]
  exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt error

/-- The original cached affine and powered parameter polygons construct their complete synchronized finite homotopy.

Both target lists read the same retained segment spine and original paired
point observations. Each segment supplies its internally paid comparison,
and the same retained first point supplies the stationary final return.
-/
theorem homotopy (polygon : Polygon path) :
    ClosedHomotopyFormula curve.polynomial (coordinatePositivePower (sheets - 1))
      (path.first.affine polygon.firstIndex) polygon.affineVertices
      (path.first.get polygon.firstIndex) polygon.parameterVertices := by
  let reading := fun point : ParameterPoint overlaps path.sampling.stage =>
    fun index => (point.affine index, point.get index)
  let word : List ((Canonical × Canonical) × (Canonical × Canonical)) :=
    polygon.segments.map fun segment => segment.read reading
  let anchor : Canonical × Canonical := reading path.first polygon.firstIndex
  have terminal : PathEndpoints Prod.fst Prod.snd [(anchor, anchor)] anchor anchor := .cons (.nil anchor)
  have closed := (polygon.read_closed reading).append terminal
  have formulas : ∀ edge ∈ word ++ [(anchor, anchor)],
      SegmentHomotopyFormula curve.polynomial (coordinatePositivePower (sheets - 1))
        edge.1.1 edge.2.1 edge.1.2 edge.2.2 := by
    intro edge member
    rcases List.Membership.mem_append.mp member with original | terminal
    · rcases List.Map.mem_map.mp original with ⟨segment, _included, same⟩
      cases same
      rewrite [segment.read_channels]
      exact segment.homotopy
    · have same := List.Membership.mem_singleton.mp terminal
      cases same
      exact path.first.homotopy path.sampling polygon.firstIndex
  have compared := ChainHomotopyFormula.ofPath _ _ closed Prod.fst Prod.snd formulas
  have affineCache := polygon.affineVertices_eq.trans (congrArg (List.map Prod.snd) polygon.affineEdges_eq)
  have parameterCache := polygon.parameterVertices_eq.trans (congrArg (List.map Prod.snd) polygon.parameterEdges_eq)
  rewrite [List.Map.map_map] at affineCache parameterCache
  have affineWord : word.map (fun edge => edge.2.1) = polygon.affineVertices := by
    change (polygon.segments.map fun segment => segment.read reading).map (fun edge => edge.2.1) = _
    rewrite [List.Map.map_map]
    exact (List.Map.map_congr_left (fun segment _member =>
      congrArg (fun edge => edge.2.1) segment.read_channels)).trans affineCache.symm
  have parameterWord : word.map (fun edge => edge.2.2) = polygon.parameterVertices := by
    change (polygon.segments.map fun segment => segment.read reading).map (fun edge => edge.2.2) = _
    rewrite [List.Map.map_map]
    exact (List.Map.map_congr_left (fun segment _member =>
      congrArg (fun edge => edge.2.2) segment.read_channels)).trans parameterCache.symm
  change ChainHomotopyFormula _ _ _ ((word ++ [(anchor, anchor)]).map fun edge => edge.2.1)
    _ ((word ++ [(anchor, anchor)]).map fun edge => edge.2.2) at compared
  rewrite [List.Map.map_append, List.Map.map_append, affineWord, parameterWord] at compared
  exact compared

/-- The same powered parameter polygon has the original affine polygon's complete raw polynomial winding. -/
theorem power_winding_eq_affine (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw (coordinatePositivePower (sheets - 1))
      (path.first.get polygon.firstIndex) polygon.parameterVertices =
        Winding.Polygon.Basic.closedRaw curve.polynomial
          (path.first.affine polygon.firstIndex) polygon.affineVertices :=
  Winding.Polygon.Comparison.closedRaw_eq_of_homotopy _ _ _ _ _ _ polygon.homotopy

/-- Every same retained inward parameter polygon has raw coordinate winding minus four.

The powered parameter comparison and original affine winding give the
same nonzero sheet factor on both sides. Constructive integer cancellation
therefore determines the original parameter loop's own winding.
-/
theorem parameter_winding (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.parameterVertices = -4 := by
  have count : sheets - 1 + 1 = sheets :=
    (Nat.add_comm _ _).trans (Nat.Subtraction.add_sub_of_le neighborhoods.sheetsPositive)
  have powered := polygon.power_winding (sheets - 1)
  rewrite [count] at powered
  have value := polygon.power_winding_eq_affine.trans (polygon.affine_winding)
  have same := powered.symm.trans (value.trans (Int.Arithmetic.mul_comm _ _))
  have nonzero : (sheets : Int) ≠ 0 := by
    intro zero
    have natural := congrArg Int.toNat zero
    exact (Nat.ne_of_gt neighborhoods.sheetsPositive) natural
  exact Int.Arithmetic.eq_of_mul_eq_mul_left nonzero same

/-- The original polygon's internally computed normalization retains integer winding minus one. -/
theorem normalized_winding (polygon : Polygon path) : polygon.normalize.winding = -1 := by
  have same : 4 * polygon.normalize.winding = 4 * (-1 : Int) :=
    polygon.normalize.raw_eq.symm.trans (polygon.parameter_winding)
  exact Int.Arithmetic.eq_of_mul_eq_mul_left (by decide) same

/-- Every retained joined inward parameter polygon has raw coordinate winding minus four.

The local connector contractions preserve the original parameter word's
winding. Its original uniform sheet comparison therefore determines the
joined geometric word without another monodromy or winding certificate.
-/
theorem joined_parameter_winding (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.joinedParameterVertices = -4 :=
  polygon.joined_parameter_winding_eq.trans (polygon.parameter_winding)

/-- The joined parameter polygon's own finite phase computes normalized inward winding minus one. -/
theorem joined_normalized_winding (polygon : Polygon path) :
    polygon.joinedNormalize.winding = -1 := by
  have same : 4 * polygon.joinedNormalize.winding = 4 * (-1 : Int) :=
    polygon.joinedNormalize.raw_eq.symm.trans (polygon.joined_parameter_winding)
  exact Int.Arithmetic.eq_of_mul_eq_mul_left (by decide) same

end Polygon

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
