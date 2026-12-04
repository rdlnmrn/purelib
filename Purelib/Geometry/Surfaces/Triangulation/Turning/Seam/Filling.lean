module
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Winding
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word.Homotopy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Topology.Surface.Triangulation.Corners

/-!
# Finite original vertex-star filling chains

A filling certifies an actual endpoint-indexed original seam word. Its finite
star cells come from exhaustive original closed vertex links; retraces,
concatenation, reversal and based whiskering retain their actual original words.
Each star retains supplied transport and independently compared coordinate
path caches. Boundary incidence, projected transport and signed lift remain
separate readings. A filling is never inferred from equal endpoints or maps.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Data.List
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace Filling

/-- The original compared coordinate realization of the same retained corner path. -/
abbrev CornerCache {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :=
  Polygon.Turning.Realization common.positive common.corner Direction.one path.targets

/-- The original period realization traverses the same first face twice at the retained corner cache's terminal ray. -/
abbrev PeriodCache {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) :=
  Polygon.Turning.Realization common.positive common.corner corners.terminal
    [⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩,
      ⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩]

/-- The retained reversal belongs to the original compared corner chain, with all original winding observations. -/
abbrev ReverseCache {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) :=
  Polygon.Turning.Chain.Reversal coordinatePolynomial parameter common.positive
    (Polygon.Turning.point (Direction.one : Direction parameter)) corners.points

end Filling

set_option genInjectivity false in
/-- A finite signed original star filling certifies its exact actual closed seam boundary word.

Word and Transport already own endpoint incidence and metric execution.
This certificate additionally retains the original closed-link star cells,
their signed occurrence decomposition and supplied independent winding caches.
Each primitive uses the same nonempty, exhaustive and unique original corner
cycle and every actual successor cell, including its retained closing step.
These dual vertex-star cells may occur repeatedly with their original signs.
Its constructors witness actual star attachment or exact word retracing; no
boundary matrix or desired defect sum is an admission premise.
-/
inductive Filling (bank : Bank common) : {base : Fin faceCount} → Word common base base → Type
  /-- The empty original word fills with no original vertex occurrence. -/
  | empty (base : Fin faceCount) : Filling bank (.nil base)
  /-- The same retained original path followed by its actual reversal has a retrace filling. -/
  | retrace {first last : Fin faceCount} {route : Word common first last}
      (retained : Transport bank route) : Filling bank (route.append route.reverse)
  /-- The inverse closed original star word bounds its positively oriented original vertex occurrence. -/
  | star (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
      (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
      (path_eq : path = (surface.links vertex).closedPath closed)
      (retained : Transport bank (Word.ofPath path))
      (corners : Filling.CornerCache (common := common) path)
      (backward : Filling.ReverseCache corners) (original_eq : backward.original = corners.chain)
      (period : Filling.PeriodCache corners) : Filling bank (Word.ofPath path).reverse
  /-- Attach two actual fillings based at the same original face in their retained boundary order. -/
  | append {base : Fin faceCount} {left right : Word common base base}
      (first : Filling bank left) (last : Filling bank right) : Filling bank (left.append right)
  /-- Reverse the same actual boundary and every original star orientation. -/
  | reverse {base : Fin faceCount} {word : Word common base base}
      (original : Filling bank word) : Filling bank word.reverse
  /-- Whisker the same star filling by a supplied original transport followed by its actual reversal. -/
  | whisker {first last : Fin faceCount} {route : Word common first last} {word : Word common last last}
      (retained : Transport bank route) (original : Filling bank word) :
      Filling bank (route.append (word.append route.reverse))

  /-- Change the exact actual boundary through a retained finite original route/reverse retrace homotopy. -/
  | boundary {base : Fin faceCount} {left right : Word common base base}
      (original : Filling bank left) (relation : Word.Homotopy left right) : Filling bank right

constructive_injectivity Filling

namespace Filling

variable {bank : Bank common}

/-- Read the actual bounded original enclosed vertex occurrences and their retained signs in filling order. -/
@[expose] def occurrences : {base : Fin faceCount} → {word : Word common base base} → Filling bank word →
    List (Fin vertexCount × Bool)
  | _, _, .empty _ => []
  | _, _, .retrace _ => []
  | _, _, .star vertex _ _ _ _ _ _ _ _ => [(vertex, false)]
  | _, _, .append first last => first.occurrences ++ last.occurrences
  | _, _, .reverse original => original.occurrences.reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
  | _, _, .whisker _ original => original.occurrences
  | _, _, .boundary original _ => original.occurrences

/-- Every signed enclosed occurrence retains its original exhaustive closed vertex link. -/
theorem occurrences_closed {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word)
    (occurrence : Fin vertexCount × Bool) (member : occurrence ∈ filling.occurrences) :
    (orders occurrence.1).closed = true := by
  induction filling generalizing occurrence with
  | empty base => nomatch member
  | retrace retained => nomatch member
  | star vertex closed path path_eq retained corners backward original_eq period =>
    cases member with
    | head => exact closed
    | tail _ impossible => nomatch impossible
  | append first last first_eq last_eq =>
    rcases Membership.mem_append.mp member with firstMember | lastMember
    · exact first_eq occurrence firstMember
    · exact last_eq occurrence lastMember
  | reverse original retained =>
    rcases Map.mem_map.mp member with ⟨source, sourceMember, same⟩
    cases same
    exact retained source ((Reverse.mem_reverse _).mp sourceMember)
  | whisker retained original original_eq => exact original_eq occurrence member
  | boundary original relation retained => exact retained occurrence member

/-- Construct boundary transport using the same supplied original star and whiskering caches. -/
@[expose] def transport : {base : Fin faceCount} → {word : Word common base base} →
    Filling bank word → Transport bank word
  | _, _, .empty base => Transport.empty bank base
  | _, _, .retrace retained => retained.append bank (retained.reverse bank)
  | _, _, .star _ _ _ _ retained _ _ _ _ => retained.reverse bank
  | _, _, .append first last => first.transport.append bank last.transport
  | _, _, .reverse original => original.transport.reverse bank
  | _, _, .whisker retained original => retained.append bank (original.transport.append bank (retained.reverse bank))
  | _, _, .boundary original relation => Transport.along relation original.transport

/-- Actual whiskering retains the exact original inverse, loop and forward cache multiplication order. -/
theorem transport_whisker_matrix {first last : Fin faceCount} {route : Word common first last}
    {word : Word common last last} (retained : Transport bank route) (filling : Filling bank word) :
    (Filling.whisker retained filling).transport.map.matrix =
      Matrix2.mul (Matrix2.mul retained.map.inverse.matrix filling.transport.map.matrix) retained.map.matrix := rfl

/-- Read the independently compared original star displacement caches with their actual signed filling operations.

This reads supplied star scanner caches. A whole newly based boundary scanner
requires its own actual coordinate realization and geometric correspondence;
this structural displacement alone does not supply that scanner.
-/
@[expose] def turn : {base : Fin faceCount} → {word : Word common base base} → Filling bank word → Lifted parameter
  | _, _, .empty _ => Lifted.zero common.positive
  | _, _, .retrace _ => Lifted.zero common.positive
  | _, _, .star _ _ _ _ _ _ backward _ period => Lifted.compose period.chain.turn backward.turn
  | _, _, .append first last => Lifted.compose first.turn last.turn
  | _, _, .reverse original => original.turn.inverse
  | _, _, .whisker _ original => original.turn
  | _, _, .boundary original _ => original.turn

/-- Read the actual signed boundary coefficient of every enclosed original star cell. -/
@[expose] def enclosedCoefficient (index : Fin owner.internalEdges.length) :
    {base : Fin faceCount} → {word : Word common base base} → Filling bank word → Int
  | _, _, .empty _ => 0
  | _, _, .retrace _ => 0
  | _, _, .star _ _ path _ _ _ _ _ _ => (Word.ofPath (common := common) path).reverse.coefficient index
  | _, _, .append first last => first.enclosedCoefficient index + last.enclosedCoefficient index
  | _, _, .reverse original => -original.enclosedCoefficient index
  | _, _, .whisker _ original => original.enclosedCoefficient index
  | _, _, .boundary original _ => original.enclosedCoefficient index

/-- Every original cell has the same signed coefficient in the actual filling boundary and its enclosed star chain. -/
theorem boundary_coefficient (index : Fin owner.internalEdges.length) {base : Fin faceCount}
    {word : Word common base base} (filling : Filling bank word) :
    word.coefficient index = filling.enclosedCoefficient index := by
  induction filling with
  | empty base => rfl
  | retrace retained =>
    rewrite [Word.coefficient_append, Word.coefficient_reverse]
    change _ = 0
    ring1
  | star vertex closed path path_eq retained corners backward original_eq period => rfl
  | append first last first_eq last_eq =>
    rewrite [Word.coefficient_append, first_eq, last_eq]
    rfl
  | reverse original retained =>
    rewrite [Word.coefficient_reverse, retained]
    rfl
  | whisker retained original original_eq =>
    rewrite [Word.coefficient_append, Word.coefficient_append, Word.coefficient_reverse, original_eq]
    change _ = original.enclosedCoefficient index
    ring1
  | boundary original relation retained => exact (relation.coefficient_eq index).symm.trans retained

/-- Rotate an actual filled word by its supplied original suffix transport and remove its exact closing retrace. -/
@[expose] def rotate {first middle : Fin faceCount} (left : Word common first middle)
    {right : Word common middle first} (retained : Transport bank right)
    (original : Filling bank (left.append right)) : Filling bank (right.append left) :=
  .boundary (.whisker retained original) (Word.Homotopy.conjugate_rotation right left)

/-- Cyclic boundary rotation retains the same signed original enclosed vertex occurrences. -/
theorem rotate_occurrences {first middle : Fin faceCount} (left : Word common first middle)
    {right : Word common middle first} (retained : Transport bank right)
    (original : Filling bank (left.append right)) :
    (rotate left retained original).occurrences = original.occurrences :=
  rfl

/-- The actual rotated boundary retains its same original independently scanned signed displacement. -/
theorem rotate_turn {first middle : Fin faceCount} (left : Word common first middle)
    {right : Word common middle first} (retained : Transport bank right)
    (original : Filling bank (left.append right)) : (rotate left retained original).turn = original.turn := rfl

/-- Rotate a filled nonempty original word past its actual first cell, retaining the supplied original tail cache. -/
@[expose] def rotateHead (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face
      (sourceCorner (surface := surface) cell reversed).face)
    (retained : Transport bank tail) (original : Filling bank (.cons cell reversed tail)) :
    Filling bank (tail.append (.cons cell reversed (.nil _))) :=
  rotate (.cons cell reversed (.nil _)) retained original

/-- Moving the first actual crossing to the end preserves the same original star occurrences. -/
theorem rotateHead_occurrences (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face
      (sourceCorner (surface := surface) cell reversed).face)
    (retained : Transport bank tail) (original : Filling bank (.cons cell reversed tail)) :
    (rotateHead cell reversed tail retained original).occurrences = original.occurrences := rfl

/-- Replace one actual boundary segment by gluing the reversed same-endpoint cell along its retained entering route. -/
@[expose] def replace {base first last : Fin faceCount} {enter : Word common base first}
    (retained : Transport bank enter) (old new : Word common first last) (leave : Word common last base)
    (cell : Filling bank (old.append new.reverse)) (original : Filling bank (enter.append (old.append leave))) :
    Filling bank (enter.append (new.append leave)) :=
  .boundary ((Filling.whisker retained cell.reverse).append original) (Word.Homotopy.exchange enter old new leave)

/-- Segment replacement retains the reversed signed cell occurrences before the same original filling occurrences. -/
theorem replace_occurrences {base first last : Fin faceCount} {enter : Word common base first}
    (retained : Transport bank enter) (old new : Word common first last) (leave : Word common last base)
    (cell : Filling bank (old.append new.reverse)) (original : Filling bank (enter.append (old.append leave))) :
    (replace retained old new leave cell original).occurrences =
      cell.occurrences.reverse.map (fun occurrence => (occurrence.1, !occurrence.2)) ++ original.occurrences := rfl

/-- Segment replacement composes the actual inverse cell displacement with the same retained original displacement. -/
theorem replace_turn {base first last : Fin faceCount} {enter : Word common base first}
    (retained : Transport bank enter) (old new : Word common first last) (leave : Word common last base)
    (cell : Filling bank (old.append new.reverse)) (original : Filling bank (enter.append (old.append leave))) :
    (replace retained old new leave cell original).turn = Lifted.compose cell.turn.inverse original.turn := rfl

/-- Construct the actual original star filling while computing its original path and winding caches once. -/
@[expose] def ofVertex (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    Filling bank (Word.ofPath ((surface.links vertex).closedPath closed)).reverse :=
  let path := (surface.links vertex).closedPath closed
  let retained := Transport.ofPath bank path
  let corners := common.cornerPath path
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  .star vertex closed path rfl retained corners backward rfl period

/-- The actual original star constructor retains that same bounded original vertex with positive sign. -/
theorem ofVertex_occurrences (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    (ofVertex bank vertex closed).occurrences = [(vertex, false)] := rfl

/-- The original star constructor adopts the supplied original path transport's actual inverse map. -/
theorem ofVertex_map (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    (ofVertex bank vertex closed).transport.map =
      (Transport.ofPath bank ((surface.links vertex).closedPath closed)).map.inverse := rfl

/-- Every supplied original period cache computes the same complete turn from its two original face traversals. -/
private theorem period_turn {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (period : PeriodCache corners) :
    period.chain.turn = Lifted.fullTurn common.positive :=
  period.chain_turn.trans ((common.facePeriod first.face corners.terminal).chain_turn.symm.trans
    (common.facePeriod_turn first.face corners.terminal))

/-- Every supplied original period cache returns to its same actual starting ray. -/
private theorem period_closed {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (period : PeriodCache corners) :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) period.points =
      Polygon.Turning.point corners.terminal := by
  have terminal := period.terminal_eq
  have reading := congrArg Lifted.direction (period.chain_turn.symm.trans (period_turn corners period))
  have projected := terminal.trans (congrArg (Direction.multiply common.positive corners.terminal) reading)
  exact period.terminal_point.trans
    (congrArg Polygon.Turning.point (projected.trans (Direction.multiply_one common.positive corners.terminal)))

/-- Every actual supplied original period scanner computes raw winding four with its retained normalization. -/
theorem period_raw {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (period : PeriodCache corners) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal) period.points = 4 := by
  have raw := period.chain.raw_eq_four_mul_of_closed (period_closed corners period)
  rewrite [period_turn corners period] at raw
  exact raw

/-- The actual period scanner retains exactly one cut crossing at its same cached source ray. -/
theorem period_crossings {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (period : PeriodCache corners) : period.chain.crossings = 1 := by
  have values := congrArg (Polygon.Turning.vertexValue coordinatePolynomial parameter) (period_closed corners period)
  have reading := congrArg Lifted.winding (period.chain.turn_of_closed values)
  change period.chain.turn.winding = period.chain.crossings at reading
  exact reading.symm.trans (congrArg Lifted.winding (period_turn corners period))

/-- The actual supplied original corner scanner retains the winding of its same exhaustive original closed link. -/
theorem star_corner_crossings (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed) (corners : CornerCache (common := common) path) :
    corners.chain.crossings = (Lifted.sum common.positive common.corner (orders vertex).corners).winding := by
  cases path_eq
  exact corners.crossings_eq.trans (congrArg Lifted.winding (common.closedPath_sum (surface.links vertex) closed))

/-- The retained actual period and reversed corner path have their same original geometric joining point. -/
theorem star_join {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (backward : ReverseCache corners)
    (period : PeriodCache corners) :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) period.points = backward.source :=
  (period_closed corners period).trans (corners.terminal_point.symm.trans backward.source_eq.symm)

/-- The actual period and cached reversed corner path return to the original initial coordinate point. -/
theorem star_terminal {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (backward : ReverseCache corners) (period : PeriodCache corners) :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) (period.points ++ backward.targets) =
      Polygon.Turning.point (Direction.one : Direction parameter) := by
  rewrite [Polygon.Chain.terminal_append, star_join corners backward period, backward.targets_eq]
  exact (congrArg (fun source => Polygon.Chain.terminal source
    (Polygon.Chain.reversedTargets (Polygon.Turning.point (Direction.one : Direction parameter)) corners.points))
    backward.source_eq).trans
    (Polygon.Chain.terminal_reversedTargets
      (Polygon.Turning.point (Direction.one : Direction parameter)) corners.points)

/-- The independently scanned joined original star path has raw reading four minus its original corner path. -/
theorem star_raw {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    (corners : CornerCache (common := common) path) (backward : ReverseCache corners)
    (period : PeriodCache corners) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal) (period.points ++ backward.targets) =
      4 - Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (Direction.one : Direction parameter))
        corners.points := by
  have raw := Basic.chainRaw_append coordinatePolynomial (Polygon.Turning.point corners.terminal)
    period.points backward.targets
  have tailAtJoin := congrArg (fun source => Basic.chainRaw coordinatePolynomial source backward.targets)
    (star_join corners backward period)
  have totals := congrArg₂ (fun first last : Int => first + last) (period_raw corners period)
    (tailAtJoin.trans backward.raw_eq)
  exact raw.trans (totals.trans (by ring1))

/-- The actual star scanners retain one minus the original corner-sum winding with its endpoint phases. -/
theorem star_crossings (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed) (corners : CornerCache (common := common) path)
    (backward : ReverseCache corners) (original_eq : backward.original = corners.chain) (period : PeriodCache corners) :
    period.chain.crossings + backward.crossings =
      1 - (Lifted.sum common.positive common.corner (orders vertex).corners).winding := by
  have cornerCount := star_corner_crossings vertex closed path path_eq corners
  have reversed := backward.crossings_eq.trans
    ((congrArg (fun chain => -chain.crossings) original_eq).trans (congrArg (fun count : Int => -count) cornerCount))
  exact (congrArg₂ (fun first last : Int => first + last) (period_crossings corners period) reversed).trans (by ring1)

/-- The supplied original star caches derive the actual signed interior defect rather than assume it. -/
theorem star_turn (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed) (retained : Transport bank (Word.ofPath path))
    (corners : CornerCache (common := common) path) (backward : ReverseCache corners)
    (original_eq : backward.original = corners.chain) (period : PeriodCache corners) :
    (Filling.star vertex closed path path_eq retained corners backward original_eq period).turn =
      (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  have corner_turn : corners.chain.turn = Lifted.sum common.positive common.corner (orders vertex).corners := by
    cases path_eq
    exact corners.chain_turn.trans (common.closedPath_sum (surface.links vertex) closed)
  have reversed := backward.turn_eq.trans ((congrArg (fun chain => chain.turn.inverse) original_eq).trans
    (congrArg Lifted.inverse corner_turn))
  exact (congrArg₂ Lifted.compose (period_turn corners period) reversed).trans
    (Expression.evaluate_interiorDefect common vertex).symm

/-- The constructed original star reads its same actual independently compared signed defect. -/
theorem ofVertex_turn (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    (ofVertex bank vertex closed).turn = (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  dsimp only [ofVertex]
  exact star_turn _ _ _ _ _ _ _ _ _

/-- Read the same signed evaluated defect of a bounded original enclosed vertex occurrence. -/
@[expose] def vertexTurn (occurrence : Fin vertexCount × Bool) : Lifted parameter :=
  if occurrence.2 then ((Expression.interiorDefect (orders := orders) occurrence.1).evaluate common).inverse
  else (Expression.interiorDefect (orders := orders) occurrence.1).evaluate common

/-- Reversing the same original enclosed vertex occurrence reads its exact inverse signed defect. -/
private theorem vertexTurn_flip (occurrence : Fin vertexCount × Bool) :
    vertexTurn (common := common) (occurrence.1, !occurrence.2) =
      (vertexTurn (common := common) occurrence).inverse := by
  rcases occurrence with ⟨vertex, reversed⟩
  cases reversed
  · rfl
  · exact (Lifted.inverse_inverse _).symm

/-- The retained star scanner displacements total the signed defects of the same original enclosed occurrences. -/
theorem turn_eq {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word) :
    filling.turn = Lifted.sum common.positive (vertexTurn (common := common)) filling.occurrences := by
  induction filling with
  | empty base => rfl
  | retrace retained => rfl
  | star vertex closed path path_eq retained corners backward original_eq period =>
    exact (star_turn vertex closed path path_eq retained corners backward original_eq period).trans
      (Lifted.sum_singleton common.positive (vertexTurn (common := common)) (vertex, false)).symm
  | append first last first_eq last_eq =>
    exact (congrArg₂ Lifted.compose first_eq last_eq).trans
      (Lifted.sum_append common.positive (vertexTurn (common := common)) first.occurrences last.occurrences).symm
  | reverse original retained =>
    have changed := Lifted.sum_congr common.positive original.occurrences.reverse
      (fun occurrence => vertexTurn (common := common) (occurrence.1, !occurrence.2))
      (fun occurrence => (vertexTurn (common := common) occurrence).inverse)
      (fun occurrence _ => vertexTurn_flip occurrence)
    exact (congrArg Lifted.inverse retained).trans
      ((Lifted.inverse_sum common.positive (vertexTurn (common := common)) original.occurrences).trans
        ((Lifted.sum_reverse common.positive (fun occurrence =>
          (vertexTurn (common := common) occurrence).inverse) original.occurrences).symm.trans
          (changed.symm.trans (Lifted.sum_map common.positive (vertexTurn (common := common))
            (fun occurrence => (occurrence.1, !occurrence.2)) original.occurrences.reverse).symm)))
  | whisker retained original original_eq => exact original_eq
  | boundary original relation retained => exact retained

/-- An actual invertible original map with a proved common ray action has the inverse common ray action. -/
private theorem inverse_ray_action (map : Matrix2.Invertible Rational) (corner : Corner owner)
    (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      common.ray corner (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply common.positive phase (common.ray corner vector nonzero))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray corner (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero) =
      Direction.multiply common.positive phase.conjugate (common.ray corner vector nonzero) := by
  have forward := action (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero)
  have recovered := common.ray_congr (first := corner) (last := corner) rfl
    (Point.Vector.transform_after_inverse map vector)
    (transform_nonzero map (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero)) nonzero
  have equation := forward.symm.trans recovered
  have cancel : Direction.multiply common.positive phase
      (Direction.multiply common.positive phase.conjugate (common.ray corner vector nonzero)) =
      common.ray corner vector nonzero :=
    (Direction.multiply_assoc common.positive _ _ _).symm.trans
      ((congrArg (fun direction => Direction.multiply common.positive direction (common.ray corner vector nonzero))
        (Direction.multiply_conjugate common.positive phase)).trans
        (Direction.one_multiply common.positive _))
  exact Direction.multiply_left_cancel common.positive phase _ _ (equation.trans cancel.symm)

/-- The same actual ray action holds relative to every retained nonzero reference vector in its original chart. -/
private theorem relative_ray_action (map : Matrix2.Invertible Rational) (corner : Corner owner)
    (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      common.ray corner (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply common.positive phase (common.ray corner vector nonzero))
    (reference vector : Point Rational) (referenceNonzero : reference ≠ ⟨0, 0⟩) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.direction corner reference (transform map.matrix vector) referenceNonzero
        (transform_nonzero map vector nonzero) =
      Direction.multiply common.positive phase (common.direction corner reference vector referenceNonzero nonzero) := by
  let axis := (realization.face corner.face).triangle.edgeVectorAt corner.position
  have axisNonzero := (realization.face corner.face).triangle.edgeVectorAt_nonzero corner.position
  have moved := common.direction_compose corner reference axis (transform map.matrix vector)
    referenceNonzero axisNonzero (transform_nonzero map vector nonzero)
  have original := common.direction_compose corner reference axis vector referenceNonzero axisNonzero nonzero
  have changed := congrArg (Direction.multiply common.positive
    (common.direction corner reference axis referenceNonzero axisNonzero)) (action vector nonzero)
  have exchange := (Direction.multiply_assoc common.positive _ _ _).symm.trans
    ((congrArg (fun direction => Direction.multiply common.positive direction (common.ray corner vector nonzero))
      (Direction.multiply_comm common.positive (common.direction corner reference axis referenceNonzero axisNonzero)
        phase)).trans (Direction.multiply_assoc common.positive _ _ _))
  exact moved.symm.trans (changed.trans (exchange.trans
    (congrArg (Direction.multiply common.positive phase) original)))

/-- Changing the original reference corner inside the same actual chart preserves the proved closed-map ray action. -/
private theorem reference_ray_action (map : Matrix2.Invertible Rational) (first last : Corner owner)
    (face_eq : first.face = last.face) (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      common.ray first (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply common.positive phase (common.ray first vector nonzero))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray last (transform map.matrix vector) (transform_nonzero map vector nonzero) =
      Direction.multiply common.positive phase (common.ray last vector nonzero) := by
  let axis := (realization.face last.face).triangle.edgeVectorAt last.position
  have axisNonzero := (realization.face last.face).triangle.edgeVectorAt_nonzero last.position
  have source := common.direction_same_face last first face_eq.symm axis (transform map.matrix vector)
    axisNonzero (transform_nonzero map vector nonzero)
  have target := common.direction_same_face first last face_eq axis vector axisNonzero nonzero
  exact source.trans ((relative_ray_action map first phase action axis vector axisNonzero nonzero).trans
    (congrArg (Direction.multiply common.positive phase) target))

/-- The actual supplied star boundary transport acts by its same independently derived signed defect at every ray. -/
theorem star_ray (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed) (retained : Transport bank (Word.ofPath path))
    (corners : CornerCache (common := common) path) (backward : ReverseCache corners)
    (original_eq : backward.original = corners.chain) (period : PeriodCache corners)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let filling := Filling.star vertex closed path path_eq retained corners backward original_eq period
    common.ray (surface.links vertex).first (transform filling.transport.map.matrix vector)
        (transform_nonzero filling.transport.map vector nonzero) =
      Direction.multiply common.positive filling.turn.direction
        (common.ray (surface.links vertex).first vector nonzero) := by
  have forward : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      common.ray (surface.links vertex).first (transform retained.map.matrix vector)
          (transform_nonzero retained.map vector nonzero) =
        Direction.multiply common.positive (Lifted.sum common.positive common.corner (orders vertex).corners).direction
          (common.ray (surface.links vertex).first vector nonzero) := by
    intro vector nonzero
    have reading := Transport.ray_path bank path retained vector nonzero
    have sum_eq : Lifted.sum common.positive common.corner path.targets =
        Lifted.sum common.positive common.corner (orders vertex).corners := by
      cases path_eq
      exact common.closedPath_sum (surface.links vertex) closed
    rewrite [sum_eq] at reading
    exact reading
  have inverse := inverse_ray_action retained.map (surface.links vertex).first
    (Lifted.sum common.positive common.corner (orders vertex).corners).direction forward vector nonzero
  have phase : (Filling.star vertex closed path path_eq retained corners backward original_eq period).turn.direction =
      (Lifted.sum common.positive common.corner (orders vertex).corners).direction.conjugate := by
    rewrite [star_turn, Expression.evaluate_interiorDefect]
    exact Direction.one_multiply common.positive _
  exact inverse.trans (congrArg (fun direction => Direction.multiply common.positive direction
    (common.ray (surface.links vertex).first vector nonzero)) phase.symm)

/-- The actual filling transport acts by its derived phase at every original reference corner of the same base chart. -/
@[expose] def RayAction {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word) : Prop :=
  ∀ (corner : Corner owner), corner.face = base → ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
    common.ray corner (transform filling.transport.map.matrix vector)
        (transform_nonzero filling.transport.map vector nonzero) =
      Direction.multiply common.positive filling.turn.direction (common.ray corner vector nonzero)

/-- Actual whiskering by the same supplied original isometry preserves a proved closed-loop phase action. -/
private theorem whisker_action {first last : Fin faceCount} {route : Word common first last}
    {word : Word common last last} (retained : Transport bank route) (filling : Filling bank word)
    (action : filling.RayAction) : (Filling.whisker retained filling).RayAction := by
  intro corner face_eq vector nonzero
  cases corner with
  | mk face position =>
    cases face_eq
    let source : Corner owner := ⟨face, position⟩
    let target : Corner owner := ⟨last, 0⟩
    let axis := (realization.face face).triangle.edgeVectorAt position
    have axisNonzero := (realization.face face).triangle.edgeVectorAt_nonzero position
    let before := transform retained.map.matrix vector
    have beforeNonzero := transform_nonzero retained.map vector nonzero
    let after := transform filling.transport.map.matrix before
    have afterNonzero := transform_nonzero filling.transport.map before beforeNonzero
    let result := transform retained.map.inverse.matrix after
    have resultNonzero := transform_nonzero retained.map.inverse after afterNonzero
    have moved := common.direction_isometry source target retained.map retained.isometry retained.parameterMap_eq
      axis result axisNonzero resultNonzero
    have aligned := common.direction_congr target rfl (Point.Vector.transform_after_inverse retained.map after)
      (transform_nonzero retained.map axis axisNonzero) (transform_nonzero retained.map result resultNonzero)
      (transform_nonzero retained.map axis axisNonzero) afterNonzero
    have readback := aligned.symm.trans moved
    have targetAction := relative_ray_action filling.transport.map target filling.turn.direction
      (action target rfl) (transform retained.map.matrix axis) before
      (transform_nonzero retained.map axis axisNonzero) beforeNonzero
    have initial := common.direction_isometry source target retained.map retained.isometry retained.parameterMap_eq
      axis vector axisNonzero nonzero
    have compared := readback.symm.trans (targetAction.trans
      (congrArg (Direction.multiply common.positive filling.turn.direction) initial))
    have moved : transform (Filling.whisker retained filling).transport.map.matrix vector = result :=
      (congrArg (fun matrix : Matrix2 Rational => transform matrix vector)
        (transport_whisker_matrix retained filling)).trans
        ((Point.Vector.transform_mul (Matrix2.mul retained.map.inverse.matrix filling.transport.map.matrix)
          retained.map.matrix vector).trans
          (Point.Vector.transform_mul retained.map.inverse.matrix filling.transport.map.matrix before))
    exact (common.ray_congr (first := source) (last := source) rfl moved
      (transform_nonzero (Filling.whisker retained filling).transport.map vector nonzero) resultNonzero).trans compared

/-- Every actual finite star filling has its derived phase action on the same original boundary transport. -/
theorem ray_action {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word) :
    filling.RayAction := by
  induction filling with
  | empty base =>
    intro corner face_eq vector nonzero
    exact (common.ray_congr (first := corner) (last := corner) rfl (Point.Vector.transform_identity vector)
      (transform_nonzero (Transport.empty bank base).map vector nonzero) nonzero).trans
      (Direction.one_multiply common.positive _).symm
  | retrace retained =>
    intro corner face_eq vector nonzero
    have moved := (Point.Vector.transform_mul retained.map.inverse.matrix retained.map.matrix vector).trans
      (Point.Vector.transform_inverse_after retained.map vector)
    exact (common.ray_congr (first := corner) (last := corner) rfl moved
      (transform_nonzero (Filling.retrace retained).transport.map vector nonzero) nonzero).trans
      (Direction.one_multiply common.positive _).symm
  | star vertex closed path path_eq retained corners backward original_eq period =>
    intro corner face_eq vector nonzero
    exact reference_ray_action
      (Filling.star vertex closed path path_eq retained corners backward original_eq period).transport.map
      (surface.links vertex).first corner face_eq.symm
      (Filling.star vertex closed path path_eq retained corners backward original_eq period).turn.direction
      (fun vector nonzero =>
        star_ray vertex closed path path_eq retained corners backward original_eq period vector nonzero)
      vector nonzero
  | append first last firstAction lastAction =>
    intro corner face_eq vector nonzero
    let intermediate := transform first.transport.map.matrix vector
    have intermediateNonzero := transform_nonzero first.transport.map vector nonzero
    have moved := lastAction corner face_eq intermediate intermediateNonzero
    have initial := firstAction corner face_eq vector nonzero
    have expanded := Point.Vector.transform_mul last.transport.map.matrix first.transport.map.matrix vector
    have compared := (common.ray_congr (first := corner) (last := corner) rfl expanded
      (transform_nonzero (Filling.append first last).transport.map vector nonzero)
      (transform_nonzero last.transport.map intermediate intermediateNonzero)).trans
      (moved.trans (congrArg (Direction.multiply common.positive last.turn.direction) initial))
    exact compared.trans ((Direction.multiply_assoc common.positive _ _ _).symm.trans
      (congrArg (fun direction => Direction.multiply common.positive direction (common.ray corner vector nonzero))
        (Direction.multiply_comm common.positive last.turn.direction first.turn.direction)))
  | reverse original action =>
    intro corner face_eq vector nonzero
    exact inverse_ray_action original.transport.map corner original.turn.direction
      (action corner face_eq) vector nonzero
  | whisker retained original action => exact whisker_action retained original action
  | boundary original relation action => exact action

/-- A supplied boundary transport reads the derived filling phase with its same original matrix cache. -/
theorem ray_transport {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word)
    (retained : Transport bank word) (corner : Corner owner) (face_eq : corner.face = base)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray corner (transform retained.map.matrix vector) (transform_nonzero retained.map vector nonzero) =
      Direction.multiply common.positive filling.turn.direction (common.ray corner vector nonzero) := by
  have maps := retained.map_eq.trans filling.transport.map_eq.symm
  have moved := congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) maps
  exact (common.ray_congr (first := corner) (last := corner) rfl moved
    (transform_nonzero retained.map vector nonzero) (transform_nonzero filling.transport.map vector nonzero)).trans
    (filling.ray_action corner face_eq vector nonzero)

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index =>
    Gram.Isometry (inputs index).form (chartInputs index).form (matrices index)}
  {shifts : VectorData (Point Rational) faceCount}

/-- Change only a literal boundary-word index of the same original filling. -/
private def cast {bank : Bank common} {base : Fin faceCount} {before after : Word common base base}
    (same : before = after) (original : Filling bank before) : Filling bank after := by
  cases same
  exact original

/-- Rechart one genuine original star using its same independently retained corner and period scans. -/
private def rechartStar (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed)
    (retained : Transport sourceBank (Word.ofPath path)) (corners : CornerCache (common := common) path)
    (backward : ReverseCache corners) (original_eq : backward.original = corners.chain) (period : PeriodCache corners) :
    Filling targetBank (Word.ofPath (common := common.rechart comparison) path).reverse :=
  let targetCommon := common.rechart comparison
  let cornersAfter : CornerCache (common := targetCommon) path := corners.castTurns targetCommon.corner
    (fun corner _member => (common.rechart_corner comparison corner).symm)
  let points := corners.castTurns_points targetCommon.corner
    (fun corner _member => (common.rechart_corner comparison corner).symm)
  let terminal := corners.castTurns_terminal targetCommon.corner
    (fun corner _member => (common.rechart_corner comparison corner).symm)
  let backwardAfter : ReverseCache cornersAfter := backward.castVertices points.symm
  have originalAfter : backwardAfter.original = cornersAfter.chain :=
    eq_of_heq ((backward.castVertices_original points.symm).trans
      ((heq_of_eq original_eq).trans (corners.castTurns_chain targetCommon.corner
        (fun corner _member => (common.rechart_corner comparison corner).symm)).symm))
  let periodAfter : PeriodCache cornersAfter :=
    (period.castTurns targetCommon.corner
      (fun corner _member => (common.rechart_corner comparison corner).symm)).castBase terminal.symm
  let transported := (retained.rechart comparison sourceBank targetBank).castWord
    (Word.rechart_ofPath comparison path)
  .star vertex closed path path_eq transported cornersAfter backwardAfter originalAfter periodAfter

/-- Transport a genuine original filling through its retained per-face chart isometries.

Every original star keeps its closed link, signed vertex occurrence and actual
corner, reverse and period comparison caches. The whole transport uses the
original cached matrix, and finite retrace relations follow their actual tree.
No winding, defect sum or boundary balance is supplied as an admission.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison)) :
    {base : Fin faceCount} → {word : Word common base base} → Filling sourceBank word →
      Filling targetBank (word.rechart comparison)
  | _, _, .empty base => cast (Word.rechart_nil comparison base).symm (.empty base)
  | _, _, .retrace retained =>
      cast ((Word.rechart_append comparison _ _).trans
        (congrArg (Word.append _) (Word.rechart_reverse comparison _))).symm
          (.retrace (retained.rechart comparison sourceBank targetBank))
  | _, _, .star vertex closed path path_eq retained corners backward original_eq period =>
      cast ((Word.rechart_reverse comparison _).trans
        (congrArg Word.reverse (Word.rechart_ofPath comparison path))).symm
          (rechartStar comparison sourceBank targetBank vertex closed path path_eq retained
            corners backward original_eq period)
  | _, _, .append before after =>
      cast (Word.rechart_append comparison _ _).symm
        (.append (rechart comparison sourceBank targetBank before) (rechart comparison sourceBank targetBank after))
  | _, _, .reverse original =>
      cast (Word.rechart_reverse comparison _).symm (.reverse (rechart comparison sourceBank targetBank original))
  | _, _, .whisker retained original =>
      cast (Word.rechart_conjugate comparison _ _).symm
        (.whisker (retained.rechart comparison sourceBank targetBank)
          (rechart comparison sourceBank targetBank original))
  | _, _, .boundary original relation =>
      .boundary (rechart comparison sourceBank targetBank original) (relation.rechart comparison)

/-- Boundary index transport keeps the same retained ordered vertex occurrences. -/
private theorem cast_occurrences {bank : Bank common} {base : Fin faceCount}
    {before after : Word common base base} (same : before = after) (original : Filling bank before) :
    (cast same original).occurrences = original.occurrences := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Boundary index transport keeps the same complete signed filling reading. -/
private theorem cast_turn {bank : Bank common} {base : Fin faceCount}
    {before after : Word common base base} (same : before = after) (original : Filling bank before) :
    (cast same original).turn = original.turn := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Recharting an actual original star retains its same signed vertex occurrence. -/
private theorem rechartStar_occurrences
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed)
    (retained : Transport sourceBank (Word.ofPath path)) (corners : CornerCache (common := common) path)
    (backward : ReverseCache corners) (original_eq : backward.original = corners.chain) (period : PeriodCache corners) :
    (rechartStar comparison sourceBank targetBank vertex closed path path_eq retained
      corners backward original_eq period).occurrences = [(vertex, false)] :=
  Eq.trans (by rfl) (Eq.refl _)

/-- Recharting an actual original star keeps its period and full reversed-corner lift. -/
private theorem rechartStar_turn (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed)
    (retained : Transport sourceBank (Word.ofPath path)) (corners : CornerCache (common := common) path)
    (backward : ReverseCache corners) (original_eq : backward.original = corners.chain) (period : PeriodCache corners) :
    (rechartStar comparison sourceBank targetBank vertex closed path path_eq retained
      corners backward original_eq period).turn = Lifted.compose period.chain.turn backward.turn := by
  let targetCommon := common.rechart comparison
  let sameCorner := fun corner (_member : corner ∈ path.targets) =>
    (common.rechart_corner comparison corner).symm
  let points := corners.castTurns_points targetCommon.corner sameCorner
  let terminal := corners.castTurns_terminal targetCommon.corner sameCorner
  have periodReading := (period.castTurns targetCommon.corner
    (fun corner _member => (common.rechart_corner comparison corner).symm)).castBase_turn terminal.symm
  have periodTurns := period.castTurns_turn targetCommon.corner
    (fun corner _member => (common.rechart_corner comparison corner).symm)
  exact congrArg₂ Lifted.compose (periodReading.trans periodTurns) (backward.castVertices_turn points.symm)

/-- Genuine chart reexpression preserves the same original ordered signed enclosed vertices. -/
theorem rechart_occurrences (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} (original : Filling sourceBank word) :
    (original.rechart comparison sourceBank targetBank).occurrences = original.occurrences := by
  induction original with
  | empty base => exact (cast_occurrences _ _).trans (Eq.refl _)
  | retrace retained => exact (cast_occurrences _ _).trans (Eq.refl _)
  | star vertex closed path path_eq retained corners backward original_eq period =>
      exact (cast_occurrences _ _).trans
        (rechartStar_occurrences comparison sourceBank targetBank vertex closed path path_eq retained
          corners backward original_eq period)
  | append before after before_eq after_eq =>
      exact (cast_occurrences _ _).trans (congrArg₂ (fun left right => left ++ right) before_eq after_eq)
  | reverse original retained =>
      exact (cast_occurrences _ _).trans
        (congrArg (fun values : List (Fin vertexCount × Bool) =>
          values.reverse.map (fun occurrence : Fin vertexCount × Bool => (occurrence.1, !occurrence.2))) retained)
  | whisker retained original original_eq => exact (cast_occurrences _ _).trans original_eq
  | boundary original relation retained => exact retained

/-- Genuine chart reexpression preserves each original complete signed filling displacement.

The equality is derived from the original star comparison caches, actual
period/reversal readings and finite signed filling operations. Matrices or
endpoint directions alone supply no such whole-lift assertion.
-/
theorem rechart_turn (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} (original : Filling sourceBank word) :
    (original.rechart comparison sourceBank targetBank).turn = original.turn := by
  induction original with
  | empty base => exact (cast_turn _ _).trans (Eq.refl _)
  | retrace retained => exact (cast_turn _ _).trans (Eq.refl _)
  | star vertex closed path path_eq retained corners backward original_eq period =>
      exact (cast_turn _ _).trans
        (rechartStar_turn comparison sourceBank targetBank vertex closed path path_eq retained
          corners backward original_eq period)
  | append before after before_eq after_eq =>
      exact (cast_turn _ _).trans (congrArg₂ Lifted.compose before_eq after_eq)
  | reverse original retained => exact (cast_turn _ _).trans (congrArg Lifted.inverse retained)
  | whisker retained original original_eq => exact (cast_turn _ _).trans original_eq
  | boundary original relation retained => exact retained

end Filling

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence)
open Purelib.Topology.Chain
open Purelib.Geometry.Rational
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} (bank : Bank common)
  {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
  (segments : common.FrameSegments axes frames)
  {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
  (forward : Transport.Prefixes bank (Word.ofPath path))
  (backward : Transport.InversePrefixes bank (Word.ofPath path))
  (factors : VectorData (Pair Rational parameter) (path.crossings.length + 1))
  (factorOriginal : ∀ index, factors index =
    Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index))
  (sourceEdges : VectorData PolynomialEdge (path.crossings.length + 1))
  (sources : DependentVector fun index => Comparison (sourceEdges index) parameter)
  (sourceUnit : ∀ index, (sources.get index).interval.lower = 0 ∧ (sources.get index).interval.upper = 1)
  (sourceReadings : ∀ index,
    (sources.get index).traversal.initial.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction ∧
    (sources.get index).traversal.terminal.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction)
  (imageEdges : VectorData PolynomialEdge (path.crossings.length + 1))
  (images : DependentVector fun index => Comparison (imageEdges index) parameter)
  (imageUnit : ∀ index, (images.get index).interval.lower = 0 ∧ (images.get index).interval.upper = 1)
  (whole : ∀ index time, value (imageEdges index) parameter time =
    factors index * value (sourceEdges index) parameter (1 - time))

include factorOriginal in
/-- Each actual cached inverse-prefix multiplier is nonzero by its retained frames and original isometry. -/
private theorem reversed_factor_nonzero (index : Fin (path.crossings.length + 1)) : factors index ≠ 0 := by
  rewrite [factorOriginal index]
  exact Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward index)

include factorOriginal sourceUnit sourceReadings imageUnit whole in
/-- Whole reflected-image geometry reads the SAME original frame-segment endpoints through actual inverse prefixes.

Both original comparisons remain operands. The supplied polynomial law is
whole-time image provenance, while the original independent sample lengths,
cuts and crossings stay in the two retained scanners. No meeting, total
turn, canonical-table equality or geometric closing is assumed.
-/
theorem reversed_image_endpoints (index : Fin (path.crossings.length + 1)) :
    (images.get index).traversal.initial.direction = Direction.multiply common.positive
      (Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index))
        (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward index)))
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction ∧
    (images.get index).traversal.terminal.direction = Direction.multiply common.positive
      (Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index))
        (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward index)))
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction := by
  have actual := Comparison.reflected_multiply_readings (sources.get index) (images.get index)
    (by rewrite [(imageUnit index).1, (imageUnit index).2]; decide) 1
    (by rewrite [(imageUnit index).1, (sourceUnit index).2]; decide)
    (by rewrite [(imageUnit index).2, (sourceUnit index).1]; decide)
    (factors index) (reversed_factor_nonzero bank frames path backward factors factorOriginal index)
    (fun time _ => whole index time)
  have phase : Direction.ofPair (factors index)
      (reversed_factor_nonzero bank frames path backward factors factorOriginal index) =
      Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index))
        (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward index)) :=
    Direction.ext (congrArg Direction.normalizedPair (factorOriginal index))
  exact ⟨actual.1.trans (congrArg₂ (Direction.multiply common.positive) phase (sourceReadings index).2),
    actual.2.1.trans (congrArg₂ (Direction.multiply common.positive) phase (sourceReadings index).1)⟩

include forward factorOriginal sourceUnit sourceReadings imageUnit whole in
/-- Consecutive reflected image scans meet at the original path crossing.

The source and image scans retain their independently supplied edges and the
actual inverse-prefix factors. The original crossing geometry supplies their
meeting; the path need not close.
-/
theorem reversed_image_adjacent (index : Fin path.crossings.length) :
    (images.get index.castSucc).traversal.terminal.direction =
      (images.get index.succ).traversal.initial.direction := by
  have current := reversed_image_endpoints bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole index.castSucc
  have next := reversed_image_endpoints bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole index.succ
  exact current.2.trans
    ((Transport.path_frame_endpoint_step bank frames path forward backward segments index).trans next.1.symm)

variable
  (actualSegments : DependentVector fun index => Segment (images.get index).traversal.initial.direction
    (images.get index).traversal.turn)
  (products : ∀ index, (actualSegments.get index).product = (images.get index).traversal.terminal.direction)

include forward factorOriginal sourceUnit sourceReadings imageUnit whole products in
/-- Actual whole-image geometry and original crossing caches derive the original-order reversed endpoint path.

The same retained affine segment products are adopted. Incidence acts from
the current source-initial ray to the next target-terminal ray, so reversing
each corner in original occurrence order gives genuine adjacent meeting.
The final direction remains open and is not identified with the first.
-/
theorem reversed_path_endpoints : PathBoundary.PathEndpoints
    (fun index => (images.get index).traversal.initial.direction)
    (fun index => (actualSegments.get index).product) (List.ofFn fun index => index)
    (images.get 0).traversal.initial.direction
    (actualSegments.get (Fin.last path.crossings.length)).product := by
  apply Purelib.Topology.Chain.PathBoundary.pathEndpoints_ofFn
  intro index
  exact (products index.castSucc).trans (reversed_image_adjacent bank frames segments path forward backward
    factors factorOriginal sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole index)

/-- The exact original image word, base and independently scanned turns of one reversed corner-link realization. -/
@[expose] def ReversedPath := CoordinateRealization common.positive
  (fun index => (images.get index).traversal.turn) (images.get 0).traversal.initial.direction
  (List.ofFn fun index : Fin (path.crossings.length + 1) => index)

/-- The actual original segment-assembly value used by the reversed link constructor. -/
def reversedPathOfImages : ReversedPath (common := common) path imageEdges images :=
  CoordinateRealization.ofSegments common.positive (fun index => (images.get index).traversal.turn)
    (fun index => (images.get index).traversal.initial.direction) (fun index => actualSegments.get index)
    (List.ofFn fun index => index)
    (reversed_path_endpoints bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)

/-- Internal complete original factory equation with its implementation kept private. -/
private theorem reversedPathOfImages_original_eq :
    reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products =
    CoordinateRealization.ofSegments common.positive
      (fun index => (images.get index).traversal.turn)
      (fun index => (images.get index).traversal.initial.direction) (fun index => actualSegments.get index)
      (List.ofFn fun index => index)
      (reversed_path_endpoints bank frames segments path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products) := rfl

/-- The missing-path factory assembles the SAME retained segments with derived original crossing meeting. -/
theorem reversedPathOfImages_original :
    reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products =
    CoordinateRealization.ofSegments common.positive
      (fun index => (images.get index).traversal.turn)
      (fun index => (images.get index).traversal.initial.direction) (fun index => actualSegments.get index)
      (List.ofFn fun index => index)
      (reversed_path_endpoints bank frames segments path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products) :=
  reversedPathOfImages_original_eq bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit
    sourceReadings imageEdges images imageUnit whole actualSegments products

/-- Exact optional original realization caches retain the SAME supplied segment factory, not merely its turn word. -/
@[expose] def ReversedPathCache := {saved : ReversedPath (common := common) path imageEdges images //
  saved = reversedPathOfImages bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products}

/-- Adopt an original realization before assembling only the missing path from actual retained image segments.

The Some branch returns its complete supplied value. None invokes the
existing segment realization once using derived endpoint meeting; it does
not rebuild any source, image, scan, inverse transport, frame or segment.
-/
def reversedPath (cached : Option (ReversedPathCache bank frames segments path forward backward factors
    factorOriginal sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole
      actualSegments products)) : ReversedPath (common := common) path imageEdges images :=
  match cached with
  | some saved => saved.val
  | none => reversedPathOfImages bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products

/-- Internal complete original Some/None factory equation of actual reversed-link assembly. -/
private theorem reversedPath_eq
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached =
    match cached with
    | some saved => saved.val
    | none => reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products := rfl

/-- The full public factory preserves original whole-cache adoption before missing path assembly. -/
theorem reversedPath_original
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached =
    match cached with
    | some saved => saved.val
    | none => CoordinateRealization.ofSegments common.positive
      (fun index => (images.get index).traversal.turn)
      (fun index => (images.get index).traversal.initial.direction) (fun index => actualSegments.get index)
      (List.ofFn fun index => index)
      (reversed_path_endpoints bank frames segments path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products) :=
  reversedPath_eq bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
    sourceReadings imageEdges images imageUnit whole actualSegments products cached

/-- Whole-cache adoption preserves the actual supplied realization and all its retained original segment heads. -/
theorem reversedPath_some
    (saved : ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products) :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products (some saved) = saved.val := by
  rewrite [reversedPath_original]
  rfl

/-- Internal complete original factory equation with its implementation kept private. -/
private theorem reversedPath_none_eq :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products none =
    reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products := rfl

/-- An absent whole realization computes only the actual retained-segment path factory. -/
theorem reversedPath_none :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products none =
    reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products :=
  reversedPath_none_eq bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit
    sourceReadings imageEdges images imageUnit whole actualSegments products

/-- Every supplied or newly assembled cache retains the complete SAME original segment-assembly value. -/
theorem reversedPath_factory
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached =
    reversedPathOfImages bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products := by
  cases cached with
  | none =>
      exact reversedPath_none bank frames segments path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products
  | some saved =>
      exact (reversedPath_some bank frames segments path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products
        saved).trans
        saved.property

/-- The assembled actual reversed link retains its original final image direction as an open endpoint. -/
theorem reversedPath_terminal
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).terminal =
      (images.get (Fin.last path.crossings.length)).traversal.terminal.direction := by
  have retained := congrArg CoordinateRealization.terminal
    (reversedPath_factory bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products cached)
  have factory := congrArg CoordinateRealization.terminal
    (reversedPathOfImages_original bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)
  exact retained.trans (factory.trans ((CoordinateRealization.ofSegments_terminal common.positive
    (fun index => (images.get index).traversal.turn)
    (fun index => (images.get index).traversal.initial.direction) (fun index => actualSegments.get index)
    (List.ofFn fun index => index)
    (reversed_path_endpoints bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)).trans
    (products (Fin.last path.crossings.length))))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence VertexLink)
open Purelib.Topology.Chain
open Purelib.Geometry.Rational
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} (bank : Bank common)
  {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
  (segments : common.FrameSegments axes frames)

section Path

variable
  {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
  (forward : Transport.Prefixes bank (Word.ofPath path))
  (backward : Transport.InversePrefixes bank (Word.ofPath path))
  (factors : VectorData (Pair Rational parameter) (path.crossings.length + 1))
  (factorOriginal : ∀ index, factors index =
    Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward index))
  (sourceEdges : VectorData PolynomialEdge (path.crossings.length + 1))
  (sources : DependentVector fun index => Comparison (sourceEdges index) parameter)
  (sourceUnit : ∀ index, (sources.get index).interval.lower = 0 ∧ (sources.get index).interval.upper = 1)
  (sourceReadings : ∀ index,
    (sources.get index).traversal.initial.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction ∧
    (sources.get index).traversal.terminal.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction)
  (imageEdges : VectorData PolynomialEdge (path.crossings.length + 1))
  (images : DependentVector fun index => Comparison (imageEdges index) parameter)
  (imageUnit : ∀ index, (images.get index).interval.lower = 0 ∧ (images.get index).interval.upper = 1)
  (whole : ∀ index time, value (imageEdges index) parameter time =
    factors index * value (sourceEdges index) parameter (1 - time))

include factorOriginal sourceUnit sourceReadings imageUnit whole in
/-- The reversed path starts at the original first corner's retained terminal sample and genuine empty-prefix phase.

The phase is derived from the actual original empty inverse map. No unit
phase is assigned to a nonempty transport, and no endpoint closing claim
or cross-parameter multiplicative identification is made.
-/
theorem reversed_path_initial_sample : (images.get 0).traversal.initial.direction =
    (common.frameSegmentAt segments first).comparison.traversal.terminal.direction := by
  have actual := reversed_image_endpoints bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole 0
  have unit := Transport.pathInverse_zero_multiplier bank frames path backward
  have phase : Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward 0))
      (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverse bank path backward 0)) = Direction.one :=
    Direction.ext ((congrArg Direction.normalizedPair unit).trans
      (congrArg Direction.value (Direction.ofPair_value (Direction.one : Direction parameter))))
  have corner := congrArg (fun corner =>
    (common.frameSegmentAt segments corner).comparison.traversal.terminal.direction) path.cornerAt_zero
  exact actual.1.trans ((congrArg₂ (Direction.multiply common.positive) phase corner).trans
    (Direction.one_multiply common.positive _))

variable
  (actualSegments : DependentVector fun index => Segment (images.get index).traversal.initial.direction
    (images.get index).traversal.turn)
  (products : ∀ index, (actualSegments.get index).product = (images.get index).traversal.terminal.direction)

include forward factorOriginal sourceUnit sourceReadings imageUnit whole products in

/-- The actual materialized terminal is the last original sample acted on by the SAME retained whole inverse prefix.

The final source corner is read through its original endpoint index. Its
independent source sample, original frame and complete inverse cache remain
operands; no equal endpoints, holonomy or winding conclusion is supplied.
-/
theorem reversedPath_last_sample
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).terminal =
    Direction.multiply common.positive
      (Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverseWhole bank path backward))
        (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverseWhole bank path backward)))
      (common.frameSegmentAt segments last).comparison.traversal.initial.direction := by
  have terminal := reversedPath_terminal bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products cached
  have actual := reversed_image_endpoints bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole (Fin.last path.crossings.length)
  have same := Transport.pathInverseWhole_multiplier bank frames path backward
  have phase : Direction.ofPair
      (Transport.frameMultiplier bank frames
        (Transport.pathInverse bank path backward (Fin.last path.crossings.length)))
      (Transport.frameMultiplier_nonzero bank frames
        (Transport.pathInverse bank path backward (Fin.last path.crossings.length))) =
      Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverseWhole bank path backward))
        (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverseWhole bank path backward)) :=
    Direction.ext (congrArg Direction.normalizedPair same.symm)
  have corner := congrArg (fun corner =>
    (common.frameSegmentAt segments corner).comparison.traversal.initial.direction) path.cornerAt_last
  exact terminal.trans (actual.2.trans (congrArg₂ (Direction.multiply common.positive) phase corner))

/-- A genuine last-to-first closing crossing derives the open corner cut's actual terminal holonomy action.

The materialized path contains each original corner of the cut once. Its
separately retained holonomy appends the actual closing crossing, whose
frame/sample law keeps both positive endpoint lengths. Neither geometric
closure nor unit holonomy is assumed; the inverse transport phase remains.
-/
theorem reversedPath_closing_terminal
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products))
    (closing : Incidence.Crossing surface.incidence last first) (current : Transport bank (Word.ofPath path))
    (holonomy : Transport bank ((Word.ofPath path).append (Word.ofCrossing closing)))
    (inverse : Transport bank ((Word.ofPath path).append (Word.ofCrossing closing)).reverse) :
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).terminal =
      Direction.multiply common.positive
        (Direction.ofPair (Transport.frameMultiplier bank frames inverse)
          (Transport.frameMultiplier_nonzero bank frames inverse)) (images.get 0).traversal.initial.direction := by
  have terminal := reversedPath_last_sample bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products cached
  have closingGeometry := Transport.frameMultiplier_endpoint_step bank frames closing (Word.ofPath path) current
    holonomy (Transport.pathInverseWhole bank path backward) inverse segments
  have initial := reversed_path_initial_sample bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole
  exact terminal.trans (closingGeometry.trans (congrArg (Direction.multiply common.positive
    (Direction.ofPair (Transport.frameMultiplier bank frames inverse)
      (Transport.frameMultiplier_nonzero bank frames inverse))) initial.symm))

/-- Repeating the original first corner retains its inverse corner phase in the terminal reading.

For a closed corner path, the n+1 occurrence materialization includes the
first corner at both ends. Its final sample is therefore the first initial
ray rather than the first terminal ray. Even identity holonomy does not
erase this extra inverse first-corner direction; whole signed winding still
comes from the original independently scanned realization.
-/
theorem reversedPath_repeated_corner_terminal
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products))
    (repeated : last = first) :
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).terminal =
      Direction.multiply common.positive
        (Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverseWhole bank path backward))
          (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverseWhole bank path backward)))
        (Direction.multiply common.positive (images.get 0).traversal.initial.direction
          (common.frameSegmentAt segments first).comparison.traversal.turn.direction.conjugate) := by
  let original := (common.frameSegmentAt segments first).comparison.traversal
  have product := congrArg Lifted.direction original.initial_compose_turn
  change Direction.multiply common.positive original.initial.direction original.turn.direction =
    Direction.multiply common.positive original.terminal.direction Direction.one at product
  rewrite [Direction.multiply_one] at product
  have inverseCorner : original.initial.direction = Direction.multiply common.positive original.terminal.direction
      original.turn.direction.conjugate := by
    calc
      original.initial.direction = Direction.multiply common.positive original.initial.direction Direction.one :=
        (Direction.multiply_one common.positive _).symm
      _ = Direction.multiply common.positive original.initial.direction
          (Direction.multiply common.positive original.turn.direction original.turn.direction.conjugate) :=
        congrArg (Direction.multiply common.positive original.initial.direction)
          (Direction.multiply_conjugate common.positive original.turn.direction).symm
      _ = Direction.multiply common.positive
          (Direction.multiply common.positive original.initial.direction original.turn.direction)
          original.turn.direction.conjugate := (Direction.multiply_assoc common.positive _ _ _).symm
      _ = Direction.multiply common.positive original.terminal.direction original.turn.direction.conjugate :=
        congrArg (fun direction => Direction.multiply common.positive direction
          original.turn.direction.conjugate) product
  have terminal := reversedPath_last_sample bank frames segments path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products cached
  have corner := congrArg (fun corner =>
    (common.frameSegmentAt segments corner).comparison.traversal.initial.direction) repeated
  have initial := reversed_path_initial_sample bank frames segments path backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole
  exact terminal.trans (congrArg (Direction.multiply common.positive
    (Direction.ofPair (Transport.frameMultiplier bank frames (Transport.pathInverseWhole bank path backward))
      (Transport.frameMultiplier_nonzero bank frames (Transport.pathInverseWhole bank path backward))))
    (corner.trans (inverseCorner.trans
      (congrArg (fun direction => Direction.multiply common.positive direction original.turn.direction.conjugate)
        initial.symm))))

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn.Path (Sample)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

include frames segments sourceUnit sourceReadings in
/-- A whole normalized affine source curve derives its original frame-corner lift.

The two endpoint readings identify only the original rays. The actual whole
coefficient law supplies positive sector order, so the retained scanner's
full lift follows without a winding or corner-turn premise.
-/
private theorem affine_source_turn (index : Fin (path.crossings.length + 1))
    (affine : ∀ time, value (sourceEdges index) parameter time =
      (⟨(sources.get index).traversal.initial.direction.value.re + time *
        ((sources.get index).traversal.terminal.direction.value.re -
          (sources.get index).traversal.initial.direction.value.re),
        (sources.get index).traversal.initial.direction.value.im + time *
        ((sources.get index).traversal.terminal.direction.value.im -
          (sources.get index).traversal.initial.direction.value.im)⟩ : Pair Rational parameter)) :
    (sources.get index).traversal.turn = common.corner (path.cornerAt index) := by
  let original := common.frameSegmentAt segments (path.cornerAt index)
  have oriented : 0 < original.first.re * original.last.im - original.first.im * original.last.re := by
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
  have first : value original.edge parameter original.comparison.interval.lower =
      (⟨original.first.re, original.first.im⟩ : Pair Rational parameter) := by
    rewrite [original.interval_unit.1, original.value_eq]
    apply Pair.ext <;> ring1
  have last : value original.edge parameter original.comparison.interval.upper =
      (⟨original.last.re, original.last.im⟩ : Pair Rational parameter) := by
    rewrite [original.interval_unit.2, original.value_eq]
    apply Pair.ext <;> ring1
  have determinant := Sample.cross_source_eq original.comparison.traversal.initial
    original.comparison.traversal.terminal
  rewrite [first, last] at determinant
  have cross : 0 < Direction.cross original.comparison.traversal.initial.direction
      original.comparison.traversal.terminal.direction :=
    Arithmetic.pos_of_mul_pos_right_direct (oriented.trans_eq determinant)
      (Arithmetic.mul_pos_direct original.comparison.traversal.initial.positive
        original.comparison.traversal.terminal.positive).le
  have normalized : 0 < (sources.get index).traversal.initial.direction.value.re *
      (sources.get index).traversal.terminal.direction.value.im -
      (sources.get index).traversal.initial.direction.value.im *
        (sources.get index).traversal.terminal.direction.value.re := by
    change 0 < Direction.cross (sources.get index).traversal.initial.direction
      (sources.get index).traversal.terminal.direction
    rewrite [(sourceReadings index).1, (sourceReadings index).2]
    exact cross
  have source := Comparison.turn_of_affine (sourceEdges index)
    ⟨(sources.get index).traversal.initial.direction.value.re,
      (sources.get index).traversal.initial.direction.value.im⟩
    ⟨(sources.get index).traversal.terminal.direction.value.re,
      (sources.get index).traversal.terminal.direction.value.im⟩
    (fun time => congrArg Pair.re (affine time)) (fun time => congrArg Pair.im (affine time))
    ((sources.get index).start_eq.symm.trans (sourceUnit index).1)
    ((sources.get index).stop_eq.symm.trans (sourceUnit index).2) (sources.get index) normalized
  have retained := Comparison.turn_of_affine original.edge original.first original.last
    (fun time => congrArg Pair.re (original.value_eq time))
    (fun time => congrArg Pair.im (original.value_eq time))
    (original.comparison.start_eq.symm.trans original.interval_unit.1)
    (original.comparison.stop_eq.symm.trans original.interval_unit.2) original.comparison oriented
  have endpoints := congrArg₂ (fun first last : Direction parameter =>
    Lifted.positiveTurn common.positive (Direction.multiply common.positive first.conjugate last))
    (sourceReadings index).1 (sourceReadings index).2
  exact source.trans (endpoints.trans (retained.symm.trans (common.frameSegmentAt_turn segments _)))

/-- Whole reflected source geometry determines every actual image lift and its original ordered corner word.

The source polynomial is genuinely affine between its retained normalized
endpoint rays. Its original frame geometry derives the full source corner
lift before the retained multiplier/reflection law is applied. The actual
assembled or adopted realization keeps every supplied scan and segment;
its terminal inverse-holonomy obstruction is not replaced by a closure.
-/
theorem reversedPath_turn
    (affine : ∀ index time, value (sourceEdges index) parameter time =
      (⟨(sources.get index).traversal.initial.direction.value.re + time *
        ((sources.get index).traversal.terminal.direction.value.re -
          (sources.get index).traversal.initial.direction.value.re),
        (sources.get index).traversal.initial.direction.value.im + time *
        ((sources.get index).traversal.terminal.direction.value.im -
          (sources.get index).traversal.initial.direction.value.im)⟩ : Pair Rational parameter))
    (cached : Option (ReversedPathCache bank frames segments path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    (∀ index, (images.get index).traversal.turn = (common.corner (path.cornerAt index)).inverse) ∧
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).chain.turn =
      (Lifted.sum common.positive common.corner
        ((List.ofFn fun index : Fin (path.crossings.length + 1) => index).map path.cornerAt)).inverse := by
  have each (index : Fin (path.crossings.length + 1)) :
      (images.get index).traversal.turn = (common.corner (path.cornerAt index)).inverse := by
    have reflected := Comparison.reflected_multiply_readings (sources.get index) (images.get index)
      (by rewrite [(imageUnit index).1, (imageUnit index).2]; decide) 1
      (by rewrite [(imageUnit index).1, (sourceUnit index).2]; decide)
      (by rewrite [(imageUnit index).2, (sourceUnit index).1]; decide)
      (factors index) (reversed_factor_nonzero bank frames path backward factors factorOriginal index)
      (fun time _ => whole index time)
    have source := affine_source_turn frames segments path sourceEdges sources sourceUnit sourceReadings index
      (affine index)
    exact reflected.2.2.1.trans (congrArg Lifted.inverse source)
  refine ⟨each, ?_⟩
  let items := List.ofFn fun index : Fin (path.crossings.length + 1) => index
  have retained := CoordinateRealization.chain_turn
    (reversedPath bank frames segments path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached)
  have scans := Lifted.sum_congr common.positive items (fun index => (images.get index).traversal.turn)
    (fun index => (common.corner (path.cornerAt index)).inverse) (fun index _ => each index)
  have inverse := Lifted.inverse_sum common.positive (fun index => common.corner (path.cornerAt index)) items
  have mapped := Lifted.sum_map common.positive common.corner path.cornerAt items
  exact retained.trans (scans.trans (inverse.symm.trans (congrArg Lifted.inverse mapped.symm)))

open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (quarterPhase)

include forward factorOriginal sourceUnit sourceReadings imageUnit whole in
/-- The same reflected image word retains both open endpoint phases and its original factor-four raw normalization.

Genuine inverse-prefix endpoint geometry derives chronological incidence.
The original polynomial scans supply their own crossings and endpoint cut
phases. No closure, winding, metric charge or vanishing holonomy is inferred.
-/
theorem reversedPath_raw :
    let items := List.ofFn fun index : Fin (path.crossings.length + 1) => index
    (items.map (fun index => (imageEdges index).doubledWinding)).foldl Int.add 0 =
      quarterPhase (imageEdges (Fin.last path.crossings.length))
          (imageEdges (Fin.last path.crossings.length)).stop -
        quarterPhase (imageEdges 0) (imageEdges 0).start +
          4 * (items.map (fun index => (images.get index).traversal.crossings)).foldl Int.add 0 := by
  have meeting := PathBoundary.pathEndpoints_ofFn
    (fun index => (images.get index).traversal.initial.direction)
    (fun index => (images.get index).traversal.terminal.direction) (fun index => index) (by
      intro index
      have current := reversed_image_endpoints bank frames segments path backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole index.castSucc
      have next := reversed_image_endpoints bank frames segments path backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole index.succ
      exact current.2.trans
        ((Transport.path_frame_endpoint_step bank frames path forward backward segments index).trans next.1.symm))
  have raw := Comparison.sum_raw_of_path (fun index => images.get index)
    (List.ofFn fun index : Fin (path.crossings.length + 1) => index) meeting
  have first := (congrArg (quarterPhase (imageEdges 0)) (images.get 0).start_eq).symm.trans
    (images.get 0).traversal.initial.quarterPhase_readback
  have last := (congrArg (quarterPhase (imageEdges (Fin.last path.crossings.length)))
    (images.get (Fin.last path.crossings.length)).stop_eq).symm.trans
      (images.get (Fin.last path.crossings.length)).traversal.terminal.quarterPhase_readback
  exact raw.trans (congrArg₂ (fun stop start : Int => stop - start +
    4 * ((List.ofFn fun index : Fin (path.crossings.length + 1) => index).map
      (fun index => (images.get index).traversal.crossings)).foldl Int.add 0) last.symm first.symm)

end Path

section Link

variable
  {vertex : Fin vertexCount} {order : LinkOrder owner}
  (link : VertexLink surface.incidence vertex order) (closed : order.closed = true)
  (forward : Transport.Prefixes bank (Word.ofPath link.path))
  (backward : Transport.InversePrefixes bank (Word.ofPath link.path))
  (factors : VectorData (Pair Rational parameter) (link.path.crossings.length + 1))
  (factorOriginal : ∀ index, factors index =
    Transport.frameMultiplier bank frames (Transport.pathInverse bank link.path backward index))
  (sourceEdges : VectorData PolynomialEdge (link.path.crossings.length + 1))
  (sources : DependentVector fun index => Comparison (sourceEdges index) parameter)
  (sourceUnit : ∀ index, (sources.get index).interval.lower = 0 ∧ (sources.get index).interval.upper = 1)
  (sourceReadings : ∀ index,
    (sources.get index).traversal.initial.direction =
      (common.frameSegmentAt segments (link.path.cornerAt index)).comparison.traversal.initial.direction ∧
    (sources.get index).traversal.terminal.direction =
      (common.frameSegmentAt segments (link.path.cornerAt index)).comparison.traversal.terminal.direction)
  (imageEdges : VectorData PolynomialEdge (link.path.crossings.length + 1))
  (images : DependentVector fun index => Comparison (imageEdges index) parameter)
  (imageUnit : ∀ index, (images.get index).interval.lower = 0 ∧ (images.get index).interval.upper = 1)
  (whole : ∀ index time, value (imageEdges index) parameter time =
    factors index * value (sourceEdges index) parameter (1 - time))

variable
  (actualSegments : DependentVector fun index => Segment (images.get index).traversal.initial.direction
    (images.get index).traversal.turn)
  (products : ∀ index, (actualSegments.get index).product = (images.get index).traversal.terminal.direction)

include forward factorOriginal sourceUnit sourceReadings imageUnit whole products in

/-- The n-corner original vertex-link cut ends at the SAME original inverse holonomy acting on its initial ray.

The corner realization uses link.path and each original corner once. The
separately retained link.closedPath transport supplies its actual closing
crossing; both its forward and inverse caches are adopted without another
map computation. The inverse holonomy obstruction remains, with no closure,
assigned winding, Euler, source or residual-zero conclusion.
-/
theorem reversedPath_link_terminal
    (cached : Option (ReversedPathCache bank frames segments link.path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products))
    (current : Transport bank (Word.ofPath link.path))
    (holonomy : Transport bank (Word.ofPath (link.closedPath closed)))
    (inverse : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    (reversedPath bank frames segments link.path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).terminal =
      Direction.multiply common.positive
        (Direction.ofPair (Transport.frameMultiplier bank frames inverse)
          (Transport.frameMultiplier_nonzero bank frames inverse)) (images.get 0).traversal.initial.direction := by
  have terminal := reversedPath_closing_terminal bank frames segments link.path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products cached
    (Incidence.Crossing.ofSuccessor surface.incidence (link.successor_last_of_closed closed)) current
    (Transport.closedLinkAtCut bank link closed holonomy) (Transport.closedLinkInverseAtCut bank link closed inverse)
  have same := Transport.closedLinkInverseAtCut_multiplier bank link closed frames inverse
  have phase : Direction.ofPair
      (Transport.frameMultiplier bank frames (Transport.closedLinkInverseAtCut bank link closed inverse))
      (Transport.frameMultiplier_nonzero bank frames (Transport.closedLinkInverseAtCut bank link closed inverse)) =
      Direction.ofPair (Transport.frameMultiplier bank frames inverse)
        (Transport.frameMultiplier_nonzero bank frames inverse) :=
    Direction.ext (congrArg Direction.normalizedPair same)
  exact terminal.trans (congrArg (fun phase => Direction.multiply common.positive phase
    (images.get 0).traversal.initial.direction) phase)

/-- The actual inverse-prefix image realization reads every same original link corner with inverse sign.

The original bounded path getters enumerate the retained link in its true
order, including its first corner. This law is valid for open and closed
links; no endpoint closure or winding hypothesis is used.
-/
theorem reversedPath_vertex_turn
    (affine : ∀ index time, value (sourceEdges index) parameter time =
      (⟨(sources.get index).traversal.initial.direction.value.re + time *
        ((sources.get index).traversal.terminal.direction.value.re -
          (sources.get index).traversal.initial.direction.value.re),
        (sources.get index).traversal.initial.direction.value.im + time *
        ((sources.get index).traversal.terminal.direction.value.im -
          (sources.get index).traversal.initial.direction.value.im)⟩ : Pair Rational parameter))
    (cached : Option (ReversedPathCache bank frames segments link.path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    (reversedPath bank frames segments link.path forward backward factors factorOriginal sourceEdges sources sourceUnit
      sourceReadings imageEdges images imageUnit whole actualSegments products cached).chain.turn =
      (Lifted.sum common.positive common.corner order.corners).inverse := by
  have retained := (reversedPath_turn bank frames segments link.path forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products
    affine cached).2
  have mapped := Purelib.Data.List.OfFn.Basic.map_ofFn
    (function := fun index : Fin (link.path.crossings.length + 1) => index)
    (transform := link.path.cornerAt)
  have original := mapped.trans link.path_cornerAt_list
  exact retained.trans (congrArg (fun corners => (Lifted.sum common.positive common.corner corners).inverse) original)

/-- The original half/full link normalization of the actual image word is the same metric vertex contribution.

The exact original LinkOrder equation fixes its geometric unit convention.
The whole source and reflected-image laws derive the retained scan word's
full lift; the original metric contribution is identified before any Euler
count or source-period interpretation.
-/
theorem reversedPath_vertexContribution (orderOriginal : order = orders vertex)
    (affine : ∀ index time, value (sourceEdges index) parameter time =
      (⟨(sources.get index).traversal.initial.direction.value.re + time *
        ((sources.get index).traversal.terminal.direction.value.re -
          (sources.get index).traversal.initial.direction.value.re),
        (sources.get index).traversal.initial.direction.value.im + time *
        ((sources.get index).traversal.terminal.direction.value.im -
          (sources.get index).traversal.initial.direction.value.im)⟩ : Pair Rational parameter))
    (cached : Option (ReversedPathCache bank frames segments link.path forward backward factors factorOriginal
      sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products)) :
    Lifted.compose (Lifted.multiple (Lifted.halfTurn common.positive)
      (Expression.unitWeight (orders := orders) vertex))
      (reversedPath bank frames segments link.path forward backward factors factorOriginal
        sourceEdges sources sourceUnit sourceReadings imageEdges images
        imageUnit whole actualSegments products cached).chain.turn =
      (Expression.vertexContribution (realization := realization.bank) (orders := orders) vertex).evaluate common := by
  have retained := reversedPath_vertex_turn bank frames segments link forward backward factors factorOriginal
    sourceEdges sources sourceUnit sourceReadings imageEdges images imageUnit whole actualSegments products
    affine cached
  have order := congrArg (fun original : LinkOrder owner =>
    (Lifted.sum common.positive common.corner original.corners).inverse) orderOriginal
  exact (congrArg (Lifted.compose (Lifted.multiple (Lifted.halfTurn common.positive)
    (Expression.unitWeight (orders := orders) vertex))) (retained.trans order)).trans
      (Expression.evaluate_vertexContribution common vertex).symm

end Link

section VertexSum

open Purelib.Topology.Surface.Triangulation (CornerEnumeration)

/-- Actual inverse-prefix scan words of the original vertex links derive the independently counted metric charge.

Every supplied source, image, prefix, segment and optional whole-path cache
keeps the original vertex and occurrence indices. Whole normalized-affine
source coefficients and reflected-image geometry first identify each actual
metric vertex contribution. The existing original metric balance then uses
the genuine corner permutation and independent Euler count. No charge,
closure, source, curvature or period relation is an admission premise.
-/
theorem reversed_vertex_sum
    (forward : ∀ vertex, Transport.Prefixes bank (Word.ofPath (surface.links vertex).path))
    (backward : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path))
    (factors : ∀ vertex, VectorData (Pair Rational parameter) ((surface.links vertex).path.crossings.length + 1))
    (factorOriginal : ∀ vertex index, factors vertex index = Transport.frameMultiplier bank frames
      (Transport.pathInverse bank (surface.links vertex).path (backward vertex) index))
    (sourceEdges : ∀ vertex, VectorData PolynomialEdge ((surface.links vertex).path.crossings.length + 1))
    (sources : ∀ vertex, DependentVector fun index => Comparison (sourceEdges vertex index) parameter)
    (sourceUnit : ∀ vertex index,
      ((sources vertex).get index).interval.lower = 0 ∧ ((sources vertex).get index).interval.upper = 1)
    (sourceReadings : ∀ vertex index,
      let original := common.frameSegmentAt segments ((surface.links vertex).path.cornerAt index)
      ((sources vertex).get index).traversal.initial.direction = original.comparison.traversal.initial.direction ∧
      ((sources vertex).get index).traversal.terminal.direction = original.comparison.traversal.terminal.direction)
    (imageEdges : ∀ vertex, VectorData PolynomialEdge ((surface.links vertex).path.crossings.length + 1))
    (images : ∀ vertex, DependentVector fun index => Comparison (imageEdges vertex index) parameter)
    (imageUnit : ∀ vertex index,
      ((images vertex).get index).interval.lower = 0 ∧ ((images vertex).get index).interval.upper = 1)
    (whole : ∀ vertex index time, value (imageEdges vertex index) parameter time =
      factors vertex index * value (sourceEdges vertex index) parameter (1 - time))
    (actualSegments : ∀ vertex, DependentVector fun index => Segment
      ((images vertex).get index).traversal.initial.direction ((images vertex).get index).traversal.turn)
    (products : ∀ vertex index, ((actualSegments vertex).get index).product =
      ((images vertex).get index).traversal.terminal.direction)
    (affine : ∀ vertex index time, value (sourceEdges vertex index) parameter time =
      (⟨((sources vertex).get index).traversal.initial.direction.value.re + time *
        (((sources vertex).get index).traversal.terminal.direction.value.re -
          ((sources vertex).get index).traversal.initial.direction.value.re),
        ((sources vertex).get index).traversal.initial.direction.value.im + time *
        (((sources vertex).get index).traversal.terminal.direction.value.im -
          ((sources vertex).get index).traversal.initial.direction.value.im)⟩ : Pair Rational parameter))
    (cached : ∀ vertex, Option (ReversedPathCache bank frames segments (surface.links vertex).path
      (forward vertex) (backward vertex) (factors vertex) (factorOriginal vertex)
      (sourceEdges vertex) (sources vertex) (sourceUnit vertex) (sourceReadings vertex)
      (imageEdges vertex) (images vertex) (imageUnit vertex) (whole vertex)
      (actualSegments vertex) (products vertex)))
    (enumeration : CornerEnumeration surface) :
    let actual := fun vertex => reversedPath bank frames segments (surface.links vertex).path
      (forward vertex) (backward vertex) (factors vertex) (factorOriginal vertex)
      (sourceEdges vertex) (sources vertex) (sourceUnit vertex) (sourceReadings vertex)
      (imageEdges vertex) (images vertex) (imageUnit vertex) (whole vertex)
      (actualSegments vertex) (products vertex) (cached vertex)
    let charge := Lifted.sum common.positive (fun vertex =>
      Lifted.compose (Lifted.multiple (Lifted.halfTurn common.positive)
        (Expression.unitWeight (orders := orders) vertex)) (actual vertex).chain.turn)
      (List.ofFn fun vertex : Fin vertexCount => vertex)
    charge = (Expression.totalContribution (realization := realization.bank) (orders := orders)).evaluate common ∧
      charge = Lifted.integerTurns common.positive owner.eulerCharacteristic := by
  dsimp only
  let vertices := List.ofFn fun vertex : Fin vertexCount => vertex
  have each (vertex : Fin vertexCount) := reversedPath_vertexContribution bank frames segments (surface.links vertex)
    (forward vertex) (backward vertex) (factors vertex) (factorOriginal vertex)
    (sourceEdges vertex) (sources vertex) (sourceUnit vertex) (sourceReadings vertex)
    (imageEdges vertex) (images vertex) (imageUnit vertex) (whole vertex)
    (actualSegments vertex) (products vertex) rfl (affine vertex) (cached vertex)
  have ordered := Lifted.sum_congr common.positive vertices _
    (fun vertex =>
      (Expression.vertexContribution (realization := realization.bank) (orders := orders) vertex).evaluate common)
    (fun vertex _ => each vertex)
  have metric := (Expression.evaluate_sum common (vertices.map
    (Expression.vertexContribution (realization := realization.bank) (orders := orders)))).trans
      (Lifted.sum_map common.positive (Expression.evaluate common)
        (Expression.vertexContribution (realization := realization.bank) (orders := orders)) vertices)
  have normalized := ordered.trans metric.symm
  exact ⟨normalized, normalized.trans ((common.gaussBonnet enumeration).trans
    (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic))⟩

end VertexSum

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
