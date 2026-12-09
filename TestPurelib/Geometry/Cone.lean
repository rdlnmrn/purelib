module
import Purelib.Polynomial.Winding.Polygon.Reversal

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic

import TestPurelib.Topology.Surface.Cone
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Winding
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Link.Path
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# An intrinsic rational cone with a negative center defect

Eight original right-isosceles face charts meet around a closed center link.
Their original radial seam occurrences agree on quadrance one. This intrinsic
metric disk has center angle two full turns and defect minus one full turn;
it is not supplied as a planar embedding.
-/

namespace TestPurelib.Geometry.Cone

open TestPurelib.Topology
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression Balance Seam)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration BoundaryComponents Incidence)
open Purelib.Topology.Surface.Triangulation.EdgeSplit (liftFirstPath oldLink liftFirstPath_closed_crossings)
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)

/-- Every actual original local chart retains the Euclidean Gram form. -/
private def form : Gram Rational := Gram.ofCoefficients 1 0 1

/-- One original local face has center, outgoing radial endpoint and incoming radial endpoint in cyclic order. -/
private def points : VectorData (Point Rational) 3 := .cons ⟨0, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ .nil))

/-- Retain eight separate original local chart inputs at their unchanged original face indices. -/
private def inputs : VectorData FaceData 8 := vectorOfFn fun _ => ⟨form, points⟩

/-- Each actual original face input has the same strictly positive metric. -/
private theorem positive (index : Fin 8) : (inputs index).form.Positive := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  constructor <;> decide

/-- Each actual original local chart has positive oriented area one. -/
private theorem oriented (index : Fin 8) : 0 < (inputs index).area := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  decide

/-- Admission concerns the same original face procedure and its actual metric and coordinate conditions. -/
private theorem admitted (index : Fin 8) : (Face.prepare Surface.Cone.owner index (inputs index)).Accepted := by
  rewrite [Face.prepare_of_conditions (positive index) (oriented index)]
  exact True.intro

/-- Materialize all original face outcomes once, retaining their original local chart indices. -/
private def bank : FaceBank Surface.Cone.owner inputs := FaceBank.ofConditions Surface.Cone.owner inputs admitted

/-- The original radial and boundary edge positions have quadrances one, two, one in each local chart. -/
private theorem quadrances (index : Fin 8) (position : Fin 3) :
    (bank.get index).quadrances position = if position.val = 1 then 2 else 1 := by
  have reading := (bank.get index).quadrance_eq position
  exact reading.trans (by
    have positions := (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
    rcases positions with first | second | third <;> cases ‹position = _›
    · change (inputs index).form.quadrance (bank.get index).triangle.first.left = _
      rewrite [(bank.get index).triangle.first.left_eq]
      unfold inputs
      rewrite [vectorOfFn_apply]
      decide
    · change (inputs index).form.quadrance (bank.get index).triangle.second.left = _
      rewrite [(bank.get index).triangle.second.left_eq]
      unfold inputs
      rewrite [vectorOfFn_apply]
      decide
    · change (inputs index).form.quadrance (bank.get index).triangle.third.left = _
      rewrite [(bank.get index).triangle.third.left_eq]
      unfold inputs
      rewrite [vectorOfFn_apply]
      decide)

/-- Every actual original radial seam retains two quadrance-one occurrences in its checked original cell. -/
private theorem radial_positions : ∀ cell : Fin Surface.Cone.owner.internalEdges.length,
    (Surface.Cone.surface.incidence.corner (.interior cell false)).position.val ≠ 1 ∧
      (Surface.Cone.surface.incidence.corner (.interior cell true)).position.val ≠ 1 := by decide

/-- The checked original radial pairs consume those exact completed local face caches. -/
private theorem matched (cell : Fin Surface.Cone.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Cone.surface bank cell := by
  unfold Realization.MatchedEdge Realization.edgeQuadrance
  rewrite [quadrances, quadrances, ite_eq_right (radial_positions cell).1, ite_eq_right (radial_positions cell).2]
  rfl

/-- Adopt the same original intrinsic local face bank and all its actual retained radial seam equalities. -/
private def realization : Realization Surface.Cone.surface inputs := Realization.ofBank bank matched

/-- The original complete metric preparation returns the same retained constructed cone realization. -/
private theorem original_preparation : Realization.prepare Surface.Cone.surface inputs = .realization realization :=
  Realization.prepare_of_conditions admitted matched

/-- Each original local face retains its actual Gram determinant one. -/
private theorem parameter (index : Fin 8) : (inputs index).form.determinant = 1 := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  decide

/-- Retain all original unit-factor maps in one once-materialized common Gaussian bank. -/
private def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) parameter

/-- The actual canonical quarter turn has zero complete winding. -/
private def quarter : Lifted 1 := Lifted.positiveTurn (by decide) (Direction.ofPair ⟨0, 1⟩ (by decide))

/-- The actual canonical eighth turn uses the original rational diagonal ray. -/
private def eighth : Lifted 1 := Lifted.positiveTurn (by decide) (Direction.ofPair ⟨1, 1⟩ (by decide))

/-- Each original retained corner direction reads the normalized actual local right-isosceles pair. -/
private theorem source_pair (index : Fin 8) (position : Fin 3) :
    ((realization.face index).directions position).value =
      if position.val = 0 then ⟨0, 1⟩ else ⟨1 / 2, 1 / 2⟩ := by
  rewrite [(realization.face index).direction_eq position]
  change Direction.normalizedPair ((realization.face index).triangle.turnAt position) = _
  have positions := (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with first | second | third <;> cases ‹position = _›
  · change Direction.normalizedPair (realization.face index).triangle.first.turn = ⟨0, 1⟩
    rewrite [(realization.face index).triangle.first.turn_readback]
    apply Pair.ext <;> unfold inputs <;> rewrite [vectorOfFn_apply] <;> decide
  · change Direction.normalizedPair (realization.face index).triangle.second.turn = ⟨1 / 2, 1 / 2⟩
    rewrite [(realization.face index).triangle.second.turn_readback]
    apply Pair.ext <;> unfold inputs <;> rewrite [vectorOfFn_apply] <;> decide
  · change Direction.normalizedPair (realization.face index).triangle.third.turn = ⟨1 / 2, 1 / 2⟩
    rewrite [(realization.face index).triangle.third.turn_readback]
    apply Pair.ext <;> unfold inputs <;> rewrite [vectorOfFn_apply] <;> decide

/-- Every actual original center corner evaluates to its canonical quarter turn through the same retained unit map. -/
private theorem center_corner (index : Fin 8) : common.corner ⟨index, 0⟩ = quarter := by
  apply common.corner_eq_of_pair _ quarter _ rfl
  change (common.maps.get index).apply ((realization.face index).directions.get 0).value = _
  rewrite [source_pair index 0]
  apply Pair.ext
  · rfl
  · change (common.maps.get index).factor * 1 = 1
    have factor : (common.maps.get index).factor = 1 :=
      CommonParameter.ofConstant_factor (realization := realization) (by decide) parameter index
    rewrite [factor, Fraction.one_mul]
    rfl

/-- Every actual original rim corner evaluates to its canonical eighth turn from the same retained chart cache. -/
private theorem rim_corner (index : Fin 8) (position : Fin 3) (nonzero : position.val ≠ 0) :
    common.corner ⟨index, position⟩ = eighth := by
  apply common.corner_eq_of_pair _ eighth _ rfl
  change (common.maps.get index).apply ((realization.face index).directions.get position).value = _
  rewrite [source_pair index position, ite_eq_right nonzero]
  apply Pair.ext
  · rfl
  · change (common.maps.get index).factor * (1 / 2) = 1 / 2
    have factor : (common.maps.get index).factor = 1 :=
      CommonParameter.ofConstant_factor (realization := realization) (by decide) parameter index
    rewrite [factor, Fraction.one_mul]
    rfl

/-- Every retained original corner uses its actual center or rim position to select the same geometric reading. -/
private theorem corner_turn (index : Fin 8) (position : Fin 3) : common.corner ⟨index, position⟩ =
    if position.val = 0 then quarter else eighth := by
  by_cases zero : position.val = 0
  · have same : position = 0 := Fin.ext zero
    cases same
    exact center_corner index
  · rewrite [ite_eq_right zero]
    exact rim_corner index position zero

/-- The independent original vertex, boundary, seam and face banks have Euler value one. -/
private theorem original_counts : Surface.Cone.owner.boundary.length = 8 ∧
    Surface.Cone.owner.internalEdges.length = 8 ∧ Surface.Cone.owner.eulerCharacteristic = 1 := by
  constructor
  · decide
  · constructor <;> decide

/-- The original center retains its exhaustive closed link of eight separate original face occurrences. -/
private theorem center_link : (Surface.Cone.orders 0).closed = true ∧
    (Surface.Cone.orders 0).corners.map (fun occurrence => occurrence.code.val) = [0, 21, 18, 15, 12, 9, 6, 3] := by
  constructor <;> decide

/-- The two actual canonical eighth turns compose to the same quarter-turn lift. -/
private theorem two_eighths : Lifted.compose eighth eighth = quarter := by
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- The two actual canonical quarters compose to the same half turn without a complete crossing. -/
private theorem two_quarters : Lifted.compose quarter quarter = Lifted.halfTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- Four actual quarter turns compose to one full turn through two retained half turns. -/
private theorem four_quarters : Lifted.naturalMultiple quarter 4 = Lifted.fullTurn common.positive := by
  have two : Lifted.naturalMultiple quarter 2 = Lifted.halfTurn common.positive := by
    change Lifted.compose (Lifted.naturalMultiple quarter 1) quarter = _
    rewrite [Lifted.naturalMultiple_one]
    exact two_quarters
  have split := Lifted.naturalMultiple_add quarter 2 2
  rewrite [two, Lifted.halfTurn_compose] at split
  exact split

/-- Eight actual quarter turns compose to two full turns by composing their retained four-corner sums. -/
private theorem eight_quarters : Lifted.naturalMultiple quarter 8 =
    Lifted.compose (Lifted.fullTurn common.positive) (Lifted.fullTurn common.positive) := by
  have split := Lifted.naturalMultiple_add quarter 4 4
  rewrite [four_quarters] at split
  exact split

/-- The actual original center sectors sum to two full turns, retaining winding two. -/
private theorem center_sum : Lifted.sum common.positive common.corner (Surface.Cone.orders 0).corners =
    Lifted.compose (Lifted.fullTurn common.positive) (Lifted.fullTurn common.positive) := by
  change Lifted.compose (common.corner ⟨0, 0⟩)
    (Lifted.compose (common.corner ⟨7, 0⟩) (Lifted.compose (common.corner ⟨6, 0⟩)
      (Lifted.compose (common.corner ⟨5, 0⟩) (Lifted.compose (common.corner ⟨4, 0⟩)
        (Lifted.compose (common.corner ⟨3, 0⟩) (Lifted.compose (common.corner ⟨2, 0⟩)
          (Lifted.compose (common.corner ⟨1, 0⟩) (Lifted.zero common.positive)))))))) = _
  rewrite [center_corner, center_corner, center_corner, center_corner,
    center_corner, center_corner, center_corner, center_corner]
  change Lifted.sum quarter.positive (fun _ : Unit => quarter) [(), (), (), (), (), (), (), ()] = _
  exact (Lifted.sum_constant quarter [(), (), (), (), (), (), (), ()]).trans eight_quarters

/-- The actual high-valence center has defect minus one full turn, rather than a zero projected rotation. -/
private theorem center_defect : (Expression.vertexContribution (realization := realization.bank)
  (orders := Surface.Cone.orders) 0).evaluate common =
    (Lifted.fullTurn common.positive).inverse := by
  change (Expression.interiorDefect 0).evaluate common = _
  rewrite [Expression.evaluate_interiorDefect, center_sum]
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- The original center defect has signed complete winding minus one. -/
private theorem center_negative_winding :
    ((Expression.vertexContribution (realization := realization.bank)
      (orders := Surface.Cone.orders) 0).evaluate common).winding = -1 :=
  (congrArg Lifted.winding center_defect).trans (by decide)

/-- Every original boundary vertex subtracts its two actual eighth-turn sectors from one half turn. -/
private theorem boundary_vertex (vertex : Fin 9) (nonzero : vertex.val ≠ 0) :
    (Expression.vertexContribution (realization := realization.bank)
      (orders := Surface.Cone.orders) vertex).evaluate common = quarter := by
  have cases := (by decide : ∀ selected : Fin 9, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨
    selected = 4 ∨ selected = 5 ∨ selected = 6 ∨ selected = 7 ∨ selected = 8) vertex
  rcases cases with zero | one | two | three | four | five | six | seven | eight
  · cases zero
    exact False.elim (nonzero rfl)
  all_goals
    cases ‹vertex = _›
    change (Expression.boundaryTurning _).evaluate common = _
    rewrite [Expression.evaluate_boundaryTurning]
    change Lifted.compose (Lifted.halfTurn common.positive)
      (Lifted.compose (common.corner ⟨_, _⟩)
        (Lifted.compose (common.corner ⟨_, _⟩) (Lifted.zero common.positive))).inverse = _
    rewrite [corner_turn, corner_turn]
    change Lifted.compose (Lifted.halfTurn common.positive)
      (Lifted.compose eighth (Lifted.compose eighth (Lifted.zero common.positive))).inverse = _
    rewrite [Lifted.compose_zero, two_eighths]
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide

/-- The actual original outer boundary contributes two full turns including its signed winding. -/
private theorem boundary_sum : Lifted.sum common.positive
    (fun vertex => (Expression.vertexContribution (realization := realization.bank)
      (orders := Surface.Cone.orders) vertex).evaluate common)
      Surface.Cone.surface.boundaryVertices =
    Lifted.compose (Lifted.fullTurn common.positive) (Lifted.fullTurn common.positive) := by
  change Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
    (orders := Surface.Cone.orders) 1).evaluate common)
    (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
      (orders := Surface.Cone.orders) 2).evaluate common)
      (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
        (orders := Surface.Cone.orders) 3).evaluate common)
        (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
          (orders := Surface.Cone.orders) 4).evaluate common)
          (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
            (orders := Surface.Cone.orders) 5).evaluate common)
            (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
              (orders := Surface.Cone.orders) 6).evaluate common)
              (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
                (orders := Surface.Cone.orders) 7).evaluate common)
                (Lifted.compose ((Expression.vertexContribution (realization := realization.bank)
                  (orders := Surface.Cone.orders) 8).evaluate common)
                  (Lifted.zero common.positive)))))))) = _
  rewrite [boundary_vertex 1 (by decide), boundary_vertex 2 (by decide), boundary_vertex 3 (by decide),
    boundary_vertex 4 (by decide), boundary_vertex 5 (by decide), boundary_vertex 6 (by decide),
    boundary_vertex 7 (by decide), boundary_vertex 8 (by decide)]
  change Lifted.sum quarter.positive (fun _ : Unit => quarter) [(), (), (), (), (), (), (), ()] = _
  exact (Lifted.sum_constant quarter [(), (), (), (), (), (), (), ()]).trans eight_quarters

/-- The original actual outer boundary is one exhaustively enumerated eight-cell component. -/
private theorem boundary_cycle :
    Surface.Cone.boundaryComponents.decomposition.components.map
      (fun component => component.nodes.map Fin.val) = [[0, 1, 2, 3, 4, 5, 6, 7]] := by decide

/-- The actual original center defect and boundary contributions have a derived geometric balance. -/
private def geometric_balance : Balance realization.bank (Expression.totalContribution (realization := realization.bank)
  (orders := Surface.Cone.orders))
    (Expression.fullTurns Surface.Cone.owner.eulerCharacteristic) :=
  Balance.gaussBonnet (CornerEnumeration.ofManifold Surface.Cone.surface)

/-- The complete original intrinsic cone contribution evaluates to the independently counted one full turn. -/
private theorem total_fullTurn : (Expression.totalContribution (realization := realization.bank)
  (orders := Surface.Cone.orders)).evaluate common =
    Lifted.fullTurn common.positive := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Surface.Cone.surface)
  rewrite [original_counts.2.2] at original
  exact original.trans (Lifted.naturalMultiple_one _)

/-- The actual total retains winding one after its negative center and twice-full boundary contributions. -/
private theorem total_winding :
    ((Expression.totalContribution (realization := realization.bank)
      (orders := Surface.Cone.orders)).evaluate common).winding = 1 :=
  congrArg Lifted.winding total_fullTurn

/-- Retain the actual original center's closed corner path and its eight original cell crossings. -/
private def centerPath := (Surface.Cone.surface.links 0).closedPath center_link.1

/-- Construct independent coordinate comparisons for those same eight original center sectors. -/
private def sewn := common.cornerPath centerPath

/-- The actual retained corner-path scanner counts two complete positive windings. -/
private theorem sewn_winding : sewn.chain.crossings = 2 := by
  have actual := common.vertexPath_winding (Surface.Cone.surface.links 0) center_link.1
  rewrite [center_sum] at actual
  exact actual

/-- The original coordinate program retains raw winding eight despite its coincident endpoint rays. -/
private theorem sewn_raw : Basic.chainRaw coordinatePolynomial ⟨1, 0⟩ sewn.points = 8 := by
  have actual := common.vertexPath_raw (Surface.Cone.surface.links 0) center_link.1
  rewrite [center_sum] at actual
  exact actual

/-- Cache the same original intrinsic cone's actual seam maps and original complete path transport. -/
private def seamBank := Seam.Bank.ofCommon common

/-- The retained transport belongs to that actual original eight-cell center word. -/
private def centerTransport := Seam.Transport.ofPath seamBank centerPath

/-- The actual matrix endpoint projects to the included initial ray while the original scanner retains winding two. -/
private theorem projected_endpoint : common.ray (Surface.Cone.surface.links 0).first
    (transform centerTransport.map.matrix
      ((realization.face (Surface.Cone.surface.links 0).first.face).triangle.edgeVectorAt
        (Surface.Cone.surface.links 0).first.position))
    (transform_nonzero centerTransport.map _
      ((realization.face (Surface.Cone.surface.links 0).first.face).triangle.edgeVectorAt_nonzero
        (Surface.Cone.surface.links 0).first.position)) = Direction.one := by
  have endpoint := Seam.Transport.cornerPath_endpoint seamBank centerPath centerTransport
  have terminal := sewn.chain_terminal.trans (common.cornerPath_terminal centerPath)
  have sum := common.closedPath_sum (Surface.Cone.surface.links 0) center_link.1
  have actual := endpoint.symm.trans (terminal.trans (congrArg Lifted.direction sum))
  rewrite [center_sum] at actual
  exact actual

/-- Construct the same original first-face period at the actual terminal ray of the retained center path. -/
private def reference := common.facePeriod (Surface.Cone.surface.links 0).first.face sewn.terminal

/-- The same two original scanner counts retain one negative complete cut crossing. -/
private theorem defect_crossings : reference.chain.crossings + sewn.chain.reverse.crossings = -1 := by
  have actual := common.defect_crossings (0 : Fin 9) center_link.1
  rewrite [center_sum] at actual
  exact actual

/-- The original period and cached reversed center path retain the actual negative full-turn defect. -/
private theorem signed_defect : Lifted.compose reference.chain.turn sewn.chain.reverse.turn =
    (Lifted.fullTurn common.positive).inverse :=
  (common.defect_turn (0 : Fin 9) center_link.1).trans center_defect

/-- The actual joined original polygon has raw winding minus four, preserving the signed negative defect. -/
private theorem defect_raw : Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) = -4 := by
  have actual := common.defect_raw (0 : Fin 9) center_link.1
  change Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) =
      4 - Basic.chainRaw coordinatePolynomial ⟨1, 0⟩ sewn.points at actual
  rewrite [sewn_raw] at actual
  exact actual

/-- The original closed center star retains its actual negative-defect scanner and transport caches. -/
private def centerFilling : Seam.Filling seamBank (Seam.Word.ofPath (common := common) centerPath).reverse :=
  .star 0 center_link.1 centerPath rfl centerTransport sewn sewn.chain.reverse rfl reference

/-- The actual center star retains its same original positive orientation despite negative geometric defect. -/
example : centerFilling.occurrences = [(0, false)] := rfl

/-- The independently scanned original center star gives the actual filling one negative full turn. -/
example : centerFilling.turn = (Lifted.fullTurn common.positive).inverse := signed_defect

/-- The actual original filling lift retains negative winding one beside its projected identity phase. -/
example : centerFilling.turn.winding = -1 := (congrArg Lifted.winding signed_defect).trans (by decide)

/-- The same actual original joined star coordinate word is closed at its retained source ray. -/
private theorem center_auxiliary_closed : Polygon.Chain.terminal (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) = Polygon.Turning.point sewn.terminal := by
  have terminal := Seam.Filling.star_terminal sewn sewn.chain.reverse reference
  have source : sewn.terminal = Direction.one := by
    have endpoint := common.cornerPath_terminal centerPath
    have sum := common.closedPath_sum (Surface.Cone.surface.links 0) center_link.1
    exact endpoint.trans ((congrArg Lifted.direction sum).trans (congrArg Lifted.direction center_sum))
  exact terminal.trans (congrArg Polygon.Turning.point source.symm)

/-- Joining the same original center star twice retains two distinct signed occurrences at that vertex. -/
private def doubledFilling := centerFilling.append centerFilling

/-- The actual joined filling retains its same original vertex twice in attachment order. -/
example : doubledFilling.occurrences = [(0, false), (0, false)] := rfl

/-- The actual joined star coordinate path has independently computed raw winding minus eight. -/
example : Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    ((reference.points ++ sewn.chain.reverse.targets) ++ (reference.points ++ sewn.chain.reverse.targets)) = -8 := by
  have appended := Basic.chainRaw_append coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) (reference.points ++ sewn.chain.reverse.targets)
  rewrite [center_auxiliary_closed, defect_raw] at appended
  exact appended

/-- Every original cell has the actual boundary coefficient of both retained center stars. -/
example (index : Fin Surface.Cone.owner.internalEdges.length) :
    ((Seam.Word.ofPath (common := common) centerPath).reverse.append
      (Seam.Word.ofPath (common := common) centerPath).reverse).coefficient index =
      doubledFilling.enclosedCoefficient index := doubledFilling.boundary_coefficient index

/-- The independent based center-star scanner gives raw winding minus four at every supplied original coordinate ray. -/
example (base : Direction (1 : Rational)) :
    let corners := common.cornerPathFrom centerPath base
    let backward := corners.chain.reverse
    let period := common.facePeriod (Surface.Cone.surface.links 0).first.face corners.terminal
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal)
      (period.points ++ backward.targets) = -4 := by
  intro corners backward period
  have original := common.closedPath_sum (Surface.Cone.surface.links 0) center_link.1
  have phase : (Lifted.sum common.positive common.corner centerPath.targets).direction = Direction.one :=
    (congrArg Lifted.direction (original.trans center_sum)).trans (by decide)
  have closed : corners.terminal = base := corners.terminal_eq.trans
    ((congrArg (Direction.multiply common.positive base) phase).trans (Direction.multiply_one common.positive base))
  have signed := Seam.Filling.starFrom_turn 0 center_link.1 centerPath rfl corners backward rfl period
  have defect : (Expression.interiorDefect (realization := realization.bank)
    (orders := Surface.Cone.orders) 0).evaluate common =
      (Lifted.fullTurn common.positive).inverse := center_defect
  have branch := Seam.Filling.starFrom_branch corners backward period rfl
  rewrite [signed, defect, closed] at branch
  have counts := congrArg Lifted.winding branch
  change 0 + -1 + Direction.carry common.positive base Direction.one =
    0 + (1 - corners.chain.crossings) + Direction.carry common.positive base Direction.one at counts
  have count : 1 - corners.chain.crossings = -1 := by omega0
  have raw := Seam.Filling.starFrom_raw_crossings corners backward period
  have phase := congrArg (fun direction => Polygon.Turning.vertexQuarterPhase coordinatePolynomial
    (Polygon.Turning.point direction)) closed
  have readings := congrArg₂ (fun terminalPhase cutCount : Int =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point base) -
      terminalPhase + 4 * cutCount) phase count
  exact raw.trans (readings.trans (by ring1))

/-- The original center corner realization returns to its included initial direction after two full turns. -/
private theorem center_terminal : sewn.terminal = Direction.one :=
  (common.cornerPath_terminal centerPath).trans
    ((congrArg Lifted.direction (common.closedPath_sum (Surface.Cone.surface.links 0) center_link.1)).trans
      (congrArg Lifted.direction center_sum))

/-- Retain the actual period and reversed center-star caches in one joined coordinate refinement. -/
private def centerRefinement :=
  (Seam.Filling.starFrom_refinement sewn sewn.chain.reverse reference rfl).cast center_terminal rfl

/-- The refinement's actual scanner keeps the original center star's raw reading at its retained source. -/
private theorem centerRefinement_raw : Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational))) centerRefinement.points = -4 := by
  have source := congrArg (fun direction => Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point direction) (reference.points ++ sewn.chain.reverse.targets)) center_terminal
  have points := centerRefinement.points_eq
  exact (congrArg (Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational)))) points).trans
      (source.symm.trans defect_raw)

/-- The joined refinement preserves both original negative center-star coordinate occurrences. -/
private def doubledRefinement := centerRefinement.append centerRefinement

/-- The actual joined refinement scanner computes minus eight without using the desired filling displacement. -/
private theorem doubledRefinement_raw : Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational))) doubledRefinement.points = -8 := by
  have raw := Basic.chainRaw_append coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational)))
    centerRefinement.points centerRefinement.points
  rewrite [centerRefinement.terminal_eq, centerRefinement_raw] at raw
  exact (congrArg (Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational))))
      (Refinement.points_append centerRefinement centerRefinement)).trans raw

/-- Reversing the actual joined center-star boundary negates its independently computed raw scanner. -/
example : Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational)))
      doubledRefinement.reverse.points = 8 := by
  have raw := Reversal.chainRaw_reverse coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational))) doubledRefinement.points
  rewrite [doubledRefinement.terminal_eq, doubledRefinement_raw] at raw
  exact (congrArg (Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational))))
      (Refinement.points_reverse doubledRefinement)).trans raw

/-- An actual joined center-star coordinate boundary and its literal reversal have independently scanned raw zero. -/
example : Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point (Direction.one : Direction (1 : Rational)))
      (doubledRefinement.append doubledRefinement.reverse).points = 0 := doubledRefinement.retrace_raw

/-- The empty coordinate realization retains its original nonzero normalized ray and independently scanned raw zero. -/
example (base : Direction (1 : Rational)) : Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point base) (Refinement.empty (positive := common.positive) base).points = 0 := rfl

/-- Cache the independent original arc scanners from the same retained intrinsic cone seam bank. -/
private def angularBank := Seam.Bank.Arcs.ofBank seamBank

/-- Every original cone crossing orientation retains its exact independent forward or reversed scanner displacement. -/
example (cell : Fin Surface.Cone.owner.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (angularBank.coordinates cell reversed vector nonzero).2.turn = angularBank.displacement cell reversed :=
  angularBank.coordinates_turn cell reversed vector nonzero

/-- Every actual original cone word and its literal coordinate return have independently scanned raw zero. -/
private theorem word_retrace_raw {first last : Fin 8} (word : Seam.Word common first last)
    (retained : Seam.Transport seamBank word) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let coordinate := retained.coordinates angularBank vector nonzero
    Basic.chainRaw coordinatePolynomial
      (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cone.owner) first) vector nonzero))
      (coordinate.2.append coordinate.2.reverse).points = 0 := by
  let coordinate := retained.coordinates angularBank vector nonzero
  exact coordinate.2.retrace_raw

/-- Independently rescanning the same cone word's opposite orientation reads the inverse original arc displacement. -/
example {first last : Fin 8} (word : Seam.Word common first last)
    (retained : Seam.Transport seamBank word) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ((retained.reverse seamBank).coordinates angularBank vector nonzero).2.turn =
      (word.displacement angularBank).inverse :=
  ((retained.reverse seamBank).coordinates_turn angularBank vector nonzero).trans
    (word.displacement_reverse angularBank)

/-- Prepare the same original doubled cone filling once before producing any supplied-ray coordinate entries. -/
private def doubledBoundary := Seam.Filling.realize angularBank doubledFilling

/-- Prepare the actual reversed doubled original cone boundary with its once-materialized inverse product. -/
private def reversedBoundary := Seam.Filling.realize angularBank doubledFilling.reverse

/-- The actual repeated cone-star boundary scans the signed defects of both retained original vertex occurrences. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (doubledBoundary.build vector nonzero).2.turn =
      Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)) doubledFilling.occurrences :=
  doubledBoundary.build_defects vector nonzero

/-- Every supplied cone source ray realizes the true reversal of the same complete original doubled filling. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (reversedBoundary.build vector nonzero).2.turn = doubledFilling.turn.inverse :=
  reversedBoundary.build_turn vector nonzero

/-- The same original doubled cone cache and actual boundary coordinate word retain raw endpoint phases and cuts. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let coordinate := doubledBoundary.build vector nonzero
    Basic.chainRaw coordinatePolynomial
      (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cone.owner) 0) vector nonzero))
      coordinate.2.points =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cone.owner) 0)
          (transform doubledBoundary.transport.map.matrix vector)
          (transform_nonzero doubledBoundary.transport.map vector nonzero))) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cone.owner) 0) vector nonzero)) +
      4 * coordinate.2.crossings := (doubledBoundary.build vector nonzero).2.raw_eq

/-- Prepare the actual empty original boundary without inventing any coordinate-segment exclusion evidence. -/
private def emptyBoundary := Seam.Filling.realize angularBank (Seam.Filling.empty (bank := seamBank) (0 : Fin 8))

/-- Prepare the same original center route and its actual reversal once as a retrace filling. -/
private def retraceBoundary := Seam.Filling.realize angularBank (Seam.Filling.retrace centerTransport)

/-- The empty original boundary scans zero at every actual nonzero supplied source vector. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (emptyBoundary.build vector nonzero).2.turn = Lifted.zero common.positive := emptyBoundary.build_turn vector nonzero

/-- The original route's actual retrace boundary independently scans zero at every supplied source ray. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (retraceBoundary.build vector nonzero).2.turn = Lifted.zero common.positive :=
  retraceBoundary.build_turn vector nonzero

/-- Retain the original actual successor crossing from each displayed center corner to its preceding face. -/
private def centerStep (source target : Fin 8)
    (stepped : Surface.Cone.surface.incidence.successor ⟨source, 0⟩ = some ⟨target, 0⟩) :=
  Incidence.Crossing.ofSuccessor Surface.Cone.surface.incidence stepped

/-- Retain the actual seven-cell positive center-star tail from original face one back to face zero. -/
private def centerTail : Seam.Word common (1 : Fin 8) 0 :=
  ((Seam.Word.ofCrossing (common := common) (centerStep 2 1 (by decide))).reverse).append
    (((Seam.Word.ofCrossing (common := common) (centerStep 3 2 (by decide))).reverse).append
      (((Seam.Word.ofCrossing (common := common) (centerStep 4 3 (by decide))).reverse).append
        (((Seam.Word.ofCrossing (common := common) (centerStep 5 4 (by decide))).reverse).append
          (((Seam.Word.ofCrossing (common := common) (centerStep 6 5 (by decide))).reverse).append
            (((Seam.Word.ofCrossing (common := common) (centerStep 7 6 (by decide))).reverse).append
              (Seam.Word.ofCrossing (common := common) (centerStep 0 7 (by decide))).reverse)))))

/-- The same original cone star starts with its retained reversed closing cell and exact seven-cell tail. -/
private def centerHead : Seam.Word common (0 : Fin 8) 1 :=
  (Seam.Word.ofCrossing (common := common) (centerStep 1 0 (by decide))).reverse

/-- Retain the actual ordered full center-star word from the same original successor occurrences. -/
private def centerWord := centerHead.append centerTail

/-- Ordered original occurrence readbacks identify the complete original star with that same actual cell word. -/
private theorem centerWord_eq : (Seam.Word.ofPath (common := common) centerPath).reverse = centerWord := by
  apply Seam.Word.ext_crossings
  decide

/-- Rotate the actual original center star to original face one by cancelling its supplied tail's exact retrace. -/
private def rotatedCenterFilling :=
  let original : Seam.Filling seamBank centerWord :=
    .boundary centerFilling (Seam.Word.Homotopy.of_eq centerWord_eq)
  let retained := Seam.Transport.ofWord seamBank centerTail
  Seam.Filling.rotate centerHead retained original

/-- Actual nontrivial center-star rotation preserves the same original positively signed enclosed vertex occurrence. -/
example : rotatedCenterFilling.occurrences = [(0, false)] := rfl

/-- Prepare the actual rotated negative cone star once, including its original finite retrace relation. -/
private def rotatedCenterBoundary := Seam.Filling.realize angularBank rotatedCenterFilling

/-- Every actual source ray in original face one independently scans the rotated center star's negative full turn. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (rotatedCenterBoundary.build vector nonzero).2.turn = (Lifted.fullTurn common.positive).inverse :=
  (rotatedCenterBoundary.build_turn vector nonzero).trans signed_defect

/-- Every selected cone boundary cell refines the actual center star through its original and radial cells. -/
example (selected : Fin Surface.Cone.owner.boundary.length) :
    (liftFirstPath Surface.Cone.surface.incidence selected
      centerPath).crossings =
      ((oldLink Surface.Cone.surface.incidence selected 0
        (Surface.Cone.orders 0) (Surface.Cone.surface.links 0)).closedPath center_link.1).crossings :=
  liftFirstPath_closed_crossings
    Surface.Cone.surface.incidence selected 0 (Surface.Cone.orders 0) (Surface.Cone.surface.links 0) center_link.1

/-- Cut the actual original center star at its same original first source occurrence. -/
private def centerCut := centerPath.cutAtSource (⟨0, 0⟩ : Corner Surface.Cone.owner) (by
  dsimp only [centerPath]
  rewrite [(Surface.Cone.surface.links 0).closedPath_sources center_link.1]
  decide)

/-- The retained center cut reconstructs the same original endpoint-indexed seam word in its exact crossing order. -/
example : Seam.Word.ofPath (common := common) centerPath =
    (Seam.Word.ofPath centerCut.before).append
      ((Seam.Word.ofCrossing centerCut.crossing).append (Seam.Word.ofPath centerCut.after)) :=
  (congrArg (Seam.Word.ofPath (common := common)) centerCut.original_eq).trans
    (Seam.Word.ofPath_append centerCut.before (.cons centerCut.crossing centerCut.after))

namespace SegmentExchange

/-- Retain the original positive center cell at its actual head-and-tail word, with the same closing empty segment. -/
private def cell : Seam.Filling seamBank (centerWord.append (.nil 0)) :=
  .boundary centerFilling (Seam.Word.Homotopy.of_eq
    (centerWord_eq.trans (Seam.Word.append_nil centerWord).symm))

/-- Retain the actual empty entering route before replacing the same original center boundary segment. -/
private def enter := Seam.Transport.ofWord seamBank (Seam.Word.nil (common := common) (0 : Fin 8))

/-- Replace the actual center boundary by its empty segment using the same retained original center cell. -/
private def filled := Seam.Filling.replace enter centerWord (.nil 0) (.nil 0) cell cell

/-- The exact empty boundary retains the negative attached cell and original positive enclosed occurrence. -/
example : filled.occurrences = [(0, true), (0, false)] := rfl

/-- Retain the independently scanned actual segment-exchange boundary before reading a supplied original ray. -/
private def boundary := Seam.Filling.realize angularBank filled

/-- The actual exchanged empty boundary independently scans zero while retaining both signed enclosed cells. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (boundary.build vector nonzero).2.turn = Lifted.zero common.positive :=
  (boundary.build_turn vector nonzero).trans (Lifted.inverse_compose cell.turn)

end SegmentExchange


end TestPurelib.Geometry.Cone
